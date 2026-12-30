import {steps as branches,packets as branchPackets} from './branches.js'
import {steps as extrema,packets as endpointPackets} from './extrema.js'
import {steps as continuity,circle} from './continuity.js'
import {steps as roots,sha as rootBundle} from './roots.js'
import {steps as fold,pins,checkBranch,foldSource} from './fold-sign.js'
import {checkedPath,guideTarget} from './positions.js'
import {positionVerdict} from './position-reviews.js'

// Build once per checked proof. The same constant can play different roles.
export function guideLinks(z,term,id,book,lines){
 const links=new Map()
 function add(guide,steps,i,j,clause,reference,source){
  const path=checkedPath(reference)
  const target=guideTarget(guide,steps,i,j,clause,reference,path,source)
  if(!target.excerpt)throw Error('Missing manuscript excerpt')
  if(!links.has(path))links.set(path,[])
  links.get(path).push(target)
 }
 if(lines){
  if(pins[id]!==term.sha)return links
  const projection=checkBranch(z,id,term)
  for(const [i,[,,uses]] of fold.entries()){
   for(const [j,[,index,name,rank,count]] of uses.entries()){
    if(id===index)add('foldSign',fold,i,j,'fold-sign',
     {z,name,rank,count,sha:term.sha,exact:name==='And.left'?projection:undefined},foldSource(book,lines))
   }
  }
  return links
 }
 for(const [guide,steps,packets] of [['branches',branches,branchPackets],['extrema',extrema,endpointPackets]]){
  for(const [i,[index,sha,declaration]] of packets.entries()){
   if(index!==id||sha!==term.sha||declaration!==z.name)continue
   for(const [j,[,name,rank,count]] of steps[i][2].entries())
    add(guide,steps,i,j,guide,{z,name,rank,count,sha})
  }
 }
 if(term.sha===circle.sha&&z.name===circle.name){
  for(const [j,[,name]] of continuity[4][2].entries())
   add('continuity',continuity,4,j,'continuity',{z,name,sha:circle.sha})
 }
 // The least-time proof is also in the guide's supplemental bundle.
 if(term.sha==='eb375ceecf82f63be49437f6a03fc822f5c1eb89e0dc62d3866090e82e6a791a'){
  for(const [j,[,declaration,name,rank,count]] of roots[4][2].entries()){
   if(declaration===z.name)add('roots',roots,4,j,'time',{z,name,rank,count,sha:rootBundle,scope:'Bundle'})
  }
 }
 return links
}

export function showLinks(context,items,open){
 const group=document.createElement('section')
 group.className='guideLinks'
 group.setAttribute('aria-live','polite')
 context.append(group)
 if(!items?.length){
  group.textContent='No guide annotation at this exact position.'
  return
 }
 for(const target of items){
  const title=document.createElement('b')
  title.textContent=target.label
  const note=document.createElement('div')
  const refresh=()=>{note.textContent=positionVerdict(target)}
  refresh()
  const button=document.createElement('button')
  button.textContent='Open explanation · '+target.title+' →'
  button.onclick=()=>open({target,fromFinder:true,onSave:refresh})
  group.append(title,note,button)
 }
}
