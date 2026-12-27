import {ports,follow} from './term.js'

// Shared expressions can have distinct arguments at different absolute paths.
export function occurrences(z,query,base='value',exact=''){
 const q=query.trim().toLowerCase()
 if(!q)throw Error('Enter part of a Lean constant name')
 const counts=z.kind.reduce((a,k,i)=>{
  let n=Number(k===4&&(exact?z.payloads[i].name===exact:z.payloads[i].name.toLowerCase().includes(q)))
  for(const c of z.children[i])n+=a[c]
  if(!Number.isSafeInteger(n))throw Error('Search count unavailable')
  a.push(n)
  return a
 },[])
 const root=follow(z,base).node,total=counts[root]
 function at(rank){
  if(!Number.isSafeInteger(rank)||rank<1||rank>total)throw Error('Invalid position')
  let node=root,path=base
  while(z.kind[node]!==4){
   const slot=z.children[node].findIndex(c=>{
    if(rank<=counts[c])return true
    rank-=counts[c]
    return false
   })
   path+='/'+ports[z.kind[node]][slot]
   node=z.children[node][slot]
  }
  return path
 }
 return {total,at}
}

// Describe the outermost argument of this application, without looking up a key.
export function application(z,path){
 const base=path.replace(/(\/fn)+$/,'')
 if(base===path)return ''
 const {node,scope}=follow(z,base+'/arg')
 if(z.kind[node]!==0)return 'Final argument is an expression'
 const binder=scope[z.payloads[node].index]
 return 'Final argument is '+(z.payloads[binder.node].binderName||'a local variable')
}

// A bound variable is identified by its binder occurrence, not by the DAG node
// or printed name. Count only inside the selected binder's body. A let value
// belongs to the enclosing scope. Memoize by node AND intervening binder depth.
export function binderUses(z,source){
 const binder=follow(z,source).node
 const slot=ports[z.kind[binder]].indexOf('body')
 if(slot<0)throw Error('Select a binder first')
 const start=z.children[binder][slot]
 const counts=new Map()
 const stack=[[start,0]]
 while(stack.length){
  const [i,depth]=stack.at(-1)
  const key=i+':'+depth
  if(counts.has(key)){stack.pop();continue}
  let total=Number(z.kind[i]===0&&Number(z.payloads[i].index)===depth)
  const fields=ports[z.kind[i]]
  let ready=true
  for(const [j,child] of z.children[i].entries()){
   const d=depth+Number(fields[j]==='body')
   const count=counts.get(child+':'+d)
   if(count===undefined){
    stack.push([child,d])
    ready=false
   }else total+=count
  }
  if(ready){
   if(!Number.isSafeInteger(total))throw Error('Reference count exceeds the supported range')
   counts.set(key,total)
   stack.pop()
  }
 }
 const total=counts.get(start+':0')
 function at(rank){
  if(!Number.isSafeInteger(rank)||rank<1||rank>total)throw Error('Invalid position')
  let node=start,path=source+'/body',depth=0
  while(z.kind[node]!==0){
   const fields=ports[z.kind[node]]
   const slot=z.children[node].findIndex((child,j)=>{
    const count=counts.get(child+':'+(depth+Number(fields[j]==='body')))
    if(rank<=count)return true
    rank-=count
    return false
   })
   path+='/'+fields[slot]
   depth+=Number(fields[slot]==='body')
   node=z.children[node][slot]
  }
  const scope=follow(z,path).scope
  if(scope[z.payloads[node].index]?.path!==source)throw Error('Wrong binder')
  return path
 }
 return {total,at}
}

// Accumulate multiplicities down the shared DAG without expanding occurrences.
export function constantGroups(z,query,base='value'){
 const root=follow(z,base).node,weight=new Float64Array(root+1)
 const names=new Map(),q=query.trim().toLowerCase()
 weight[root]=1
 for(let i=root;i>=0;i--){
  if(!weight[i])continue
  if(z.kind[i]===4){
   const name=z.payloads[i].name
   if(name.toLowerCase().includes(q))names.set(name,(names.get(name)||0)+weight[i])
  }
  for(const child of z.children[i])weight[child]+=weight[i]
 }
 return [...names].sort((a,b)=>b[1]-a[1])
}
