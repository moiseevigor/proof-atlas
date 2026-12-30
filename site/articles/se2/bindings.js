import {follow,ports} from './term.js'

function binding(z,route){
 const {node,scope}=follow(z,route)
 if(z.kind[node]!==0)throw Error('Select a bound variable')
 const index=z.payloads[node].index
 if(!Number.isSafeInteger(index)||!scope[index])throw Error('Invalid variable index')
 const {path:binder,node:owner}=scope[index]
 const kind={6:'lambda',7:'forall',8:'let'}[z.kind[owner]]
 const name=kind==='let'?z.payloads[owner].declName:z.payloads[owner].binderName
 return {route,node,index,binder,kind,name,domain:binder+(kind==='let'?'/type':'/domain'),entry:binder+'/body'}
}

// An outside occurrence can never refer to this binder. Within its body,
// only the number of intervening bodies matters. Keep the unique prefix separate.
export function contrasts(z,route){
 const selected=binding(z,route)
 const result={selected,same_node:null,same_binder:null}
 const root=route.split('/')[0],other=root==='type'?'value':'type'
 const stack=[[z[other],other,-1],[z[root],root,null]]
 const seen=new Set()
 while(stack.length){
  const [node,path,depth]=stack.pop()
  if(depth!==null){
   const key=node+':'+depth
   if(seen.has(key)||(depth===-1&&result.same_node))continue
   seen.add(key)
  }
  if(z.kind[node]===0){
   const level=z.payloads[node].index
   if(!Number.isSafeInteger(level)||level<0)throw Error('Invalid variable index')
   if(node===selected.node&&level!==depth&&!result.same_node)result.same_node=binding(z,path)
   if(level===depth&&level!==selected.index&&!result.same_binder)result.same_binder=binding(z,path)
   if(result.same_node&&result.same_binder)break
  }
  const fields=ports[z.kind[node]]
  for(let i=fields.length-1;i>=0;i--){
   const target=path+'/'+fields[i],child=z.children[node][i]
   if(!Number.isInteger(child)||child<0||child>=node)throw Error('Invalid expression graph')
   let next=depth
   if(depth===null){
    if(target===selected.entry)next=0
    else if(!selected.entry.startsWith(target+'/'))next=-1
   }else if(depth>=0&&fields[i]==='body')next++
   stack.push([child,target,next])
  }
 }
 return result
}

export function bindingPanel(z){
 let origin=null
 function add(parent,tag,text){
  const element=document.createElement(tag)
  element.textContent=text
  parent.append(element)
  return element
 }
 const title=b=>({forall:'∀ ',lambda:'λ ',let:'let '}[b.kind])+(b.name||'_')
 return (context,route,node)=>{
  if(origin&&origin!==route){
   const back=add(context,'button','← Return to variable comparison')
   back.dataset.route=origin
  }
  if(z.kind[node]!==0)return
  const panel=add(context,'details','')
  panel.className='occurrenceGroups bindingComparison'
  add(panel,'summary','What does #'+z.payloads[node].index+' refer to?')
  function populate(){
   if(!panel.open||panel.children.length>1)return
   try{
    const {selected,same_node,same_binder}=contrasts(z,route)
    function jump(text,path){
     const button=add(panel,'button',text)
     button.dataset.route=path
     button.onclick=()=>{origin=route}
    }
    const label=b=>'#'+b.index+' refers to '+title(b)
    add(panel,'p',label(selected)+'. Count enclosing bodies from zero, nearest first. A local definition enters scope only in its body.')
    jump('Open '+title(selected),selected.binder)
    jump('Declared type',selected.domain)
    jump('Start of scope',selected.entry)
    if(same_node){
     add(panel,'p','Same node '+node+', different binder. Here '+label(selected)+'. At the other position '+label(same_node)+'.')
     jump('Inspect the other use of #'+selected.index,same_node.route)
     jump('Other binder · '+title(same_node),same_node.binder)
    }
    if(same_binder){
     add(panel,'p','Same binder, different index. At another position '+label(same_binder)+' because the number of intervening bodies changes.')
     jump('Inspect #'+same_binder.index+' for '+title(selected),same_binder.route)
    }
    const evidence=add(panel,'details','')
    add(evidence,'summary','Compare exact paths')
    for(const [name,item] of [['Selected',selected],['Same node',same_node],['Same binder',same_binder]]){
     if(!item)continue
     const line=add(evidence,'p',name+' · '+title(item)+' · #'+item.index)
     add(line,'br','')
     add(line,'code',item.binder)
     add(line,'strong','/body')
     add(line,'code',item.route.slice(item.entry.length))
    }
    if(!same_node&&!same_binder)add(panel,'p','No other binder uses this node, and no other index refers to this binder.')
    add(panel,'p','These comparisons use exact binder positions. Separate statement and proof binders may represent the same mathematical input.')
   }catch{add(panel,'p','Could not verify the binding paths.')}
  }
  panel.ontoggle=populate
  if(origin===route){
   origin=null
   panel.open=true
   populate()
  }
 }
}
