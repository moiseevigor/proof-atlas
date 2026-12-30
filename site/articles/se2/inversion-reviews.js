import {follow} from './term.js'
import {digest} from './clauses.js'
import {links} from './clock-gap.js'
import {evidence} from './winding.js'
import {positionReview,positionVerdict} from './position-reviews.js'

const manuscript='a0024f75503afecda69ac4287fd079f62bf2a2289237240174026bff6269c4e3'
const uses=[
 ...links.map(([id,label,explanation,path],i)=>({id,label,explanation,path,claim:45,guide:'clock',position:String(i)})),
 ...evidence.map(([claim,id,,label,explanation])=>({id,label,explanation,claim,guide:'winding',position:String(id)}))
]
const targets=new WeakMap()

export function inversionLocation(target,terms){
 const use=uses.find(u=>u.guide===target.guide&&u.position===target.position)
 if(!use||target.manuscript!==manuscript)return
 const {claim,id,path}=use,t=terms[id]
 if(!t||target.sha!==t.sha||target.claim!==t.claim||target.path!==(path||t.path))return
 return {book:2,claim,id,route:target.path,view:'tree'}
}

export async function attachInversionReviews(guide,book,terms,lines){
 if(!guide||book.sha!==manuscript)return
 const ids=[...new Set(uses.map(u=>u.id))]
 const rows=ids.map(id=>{
  const t=terms[id]
  return [id,t?.name,t?.sha,t?.claim,t?.dep,t?.path,t?.at,t?.quote]
 })
 if(await digest(JSON.stringify(rows))!=='c364b3d92a23a91a85b80b47d4e7fb39a5e558b750b9b5dcb51c54ec0241141e')return
 for(const use of uses){
  const button=guide.querySelector('[data-'+use.guide+'="'+use.position+'"]')
  if(!button)continue
  const t=terms[use.id],claim=book.claims[use.claim]
  const excerpt=lines.slice(t.at-1,t.at-1+t.quote.split('\n').length).join('\n')
  if(excerpt!==t.quote||claim?.id!==t.claim||!claim.ids.includes(use.id))continue
  const target={guide:use.guide,position:use.position,manuscript,claim:t.claim,
   label:'III · '+claim.number+' · '+use.label,explanation:use.explanation,
   reference:use.path?'birth':t.dep,declaration:t.name,sha:t.sha,scope:'Packet',
   line:t.at,excerpt,path:use.path||t.path}
  const status=document.createElement('span')
  status.className='useVerdict'
  button.append(status)
  const refresh=()=>{status.textContent=positionVerdict(target)}
  targets.set(button,{target,refresh})
  refresh()
 }
}

export function inversionPositions(reader,z){
 const positions=[]
 for(const button of reader.querySelectorAll('[data-clock],[data-winding]')){
  const target=targets.get(button)?.target
  if(target?.declaration!==z.name)continue
  const {node,scope}=follow(z,target.path)
  const payload=z.payloads[node]
  if(target.reference==='birth'){
   const binder=scope[payload.index]
   if(z.kind[node]!==0||binder?.path!=='value'+'/body'.repeat(10)||z.payloads[binder.node].binderName!=='birth')continue
  }else if(z.kind[node]!==4||payload.name!==target.reference)continue
  positions.push(target)
 }
 return positions
}

// A note only appears after the packet and the selected occurrence have matched.
export function reviewInversionUse(reader,context,z,path,requested,caller,returnToCaller){
 const box=context.querySelector('.clockNote,.windingNote')
 if(!box)return
 for(const button of reader.querySelectorAll('[data-clock],[data-winding]')){
  const entry=targets.get(button)
  if(!entry||entry.target.declaration!==z.name||entry.target.path!==path)continue
  box.querySelector('p').classList.add('inspection')
  const {target,refresh}=entry
  positionReview(box,target,requested,undefined,refresh)
  if(caller?.edition===manuscript&&caller[target.guide]===target.position){
   const back=document.createElement('button')
   back.className='reviewReturn'
   back.textContent='← Return to the reviewed step'
   back.onclick=returnToCaller
   box.querySelector('.positionReview').append(back)
  }
  return
 }
}
