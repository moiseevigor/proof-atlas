// All ranks refer to occurrences in ordered preorder, starting at one.
// A node may be reached in many contexts. Store counts by free index, never by binder name.
export const packetHash='2d55fcee4c570869eacb882d5c131deb173cfd82c941af68aa2b561943627f7b'
export const sourceHash='c07a081cbbe3ba11e7779ce10513ca146566681ed7d483ad556dfbd157faa172'
const fields=[[],[],[],[],[],['fn','arg'],['domain','body'],['domain','body'],['type','value','body'],[],['expr'],['struct']]
const opens=(kind,slot)=>Number((kind===6||kind===7)&&slot===1||kind===8&&slot===2)
export function makeIndex(z){
 const {kind,children,payloads,expanded}=z
 const counts=[]
 // On this pinned packet even the largest expanded subtree is exactly representable.
 for(let i=0;i<kind.length;i++){
  const k=kind[i], cs=children[i], tally=[]
  if(fields[k]?.length!==cs.length)throw Error('Port count')
  if(k===0)tally[payloads[i].index]=1
  let size=1
  for(let j=0;j<cs.length;j++){
   const child=cs[j],delta=opens(k,j)
   if(!(Number.isInteger(child)&&child>=0&&child<i))throw Error('Expected postorder')
   size+=Number(expanded[child])
   const sub=counts[child]
   for(let h=delta;h<sub.length;h++)if(sub[h])tally[h-delta]=(tally[h-delta]||0)+sub[h]
  }
  if(!Number.isSafeInteger(size)||BigInt(size)!==BigInt(expanded[i]))throw Error('Subtree size')
  counts.push(tally)
 }
 let node=z.roots[1],offset=1
 if(counts[node].length)throw Error('Open proof')
 const binders=[]
 while(kind[node]===6){
  binders.push({name:payloads[node].binderName,node,ordinal:offset})
  offset+=1+Number(expanded[children[node][0]])
  node=children[node][1]
 }
 const start=node
 binders.forEach((b,i)=>b.count=counts[start][binders.length-i-1]||0)
 function locate(slot,rank){
  const binder=binders[slot]
  if(!binder||!Number.isInteger(rank)||rank<1||rank>binder.count)throw Error('Occurrence outside range')
  let index=binders.length-slot-1,n=start,ordinal=offset,remaining=rank
  const route=binders.map(()=>1),path=binders.map(()=>'body')
  while(kind[n]!==0){
   const k=kind[n],cs=children[n]
   let found=false
   ordinal++
   for(let j=0;j<cs.length;j++){
    const child=cs[j],inner=index+opens(k,j),hits=counts[child][inner]||0
    if(remaining>hits){
     remaining-=hits
     ordinal+=Number(expanded[child])
    }else{
     n=child;index=inner;route.push(j);path.push(fields[k][j]);found=true;break
    }
   }
   if(!found)throw Error('Lost occurrence')
  }
  if(payloads[n].index!==index||remaining!==1)throw Error('Binder mismatch')
  return {ordinal,node:n,index,route,path:'root.value.'+path.join('.')}
 }
 // At an absolute occurrence, count uses below it and all earlier siblings.
 // Only the subtree after the initial introductions belongs to the use index.
 function region(path){
  const [side,...steps]=path.split('/')
  if(side!=='type'&&side!=='value')throw Error('Unknown root')
  let n=z.roots[side==='value'?1:0],ordinal=1,depth=0
  let eligible=side==='value'
  const earlier=binders.map(()=>0)
  for(const [level,field] of steps.entries()){
   const k=kind[n],j=fields[k].indexOf(field)
   if(j<0)throw Error('Invalid branch')
   const inside=eligible&&level>=binders.length
   ordinal++
   for(let left=0;left<j;left++){
    const child=children[n][left]
    ordinal+=Number(expanded[child])
    if(inside){
     const inner=depth+opens(k,left)
     for(let slot=0;slot<binders.length;slot++)
      earlier[slot]+=counts[child][inner+binders.length-1-slot]||0
    }
   }
   if(inside)depth+=opens(k,j)
   else if(field!=='body')eligible=false
   n=children[n][j]
  }
  const uses=[]
  if(eligible)for(const [slot,b] of binders.entries()){
   const count=steps.length<binders.length?b.count:counts[n][depth+binders.length-1-slot]||0
   if(count)uses.push({slot,first:earlier[slot]+1,last:earlier[slot]+count})
  }
  return {side,ordinal,size:Number(expanded[n]),node:n,eligible,uses}
 }
 return {binders,locate,region}
}
