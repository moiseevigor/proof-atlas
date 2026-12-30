import {rankExcerpt} from './kernel-rank.js'
import {follow} from './term.js'
import {proofSteps} from './proof-steps.js'

const paperII='e9065a352b303960117241373817571653b7a00011860aa3004d1e1c8b164405'
const manuscript='a0024f75503afecda69ac4287fd079f62bf2a2289237240174026bff6269c4e3'
export const stepGuides=[
 {guide:'cusp',id:1551,claim:15},
 {guide:'duration',id:1203,claim:61},
 {guide:'origin',id:1472,claim:61},
 {guide:'kernel',id:155,claim:2,book:1,edition:paperII},
 {guide:'pair',id:842,claim:31,book:1,edition:paperII},
 {guide:'kernelLine',id:580,claim:2,book:1,edition:paperII},
 {guide:'kernelRank',id:581,claim:2,book:1,edition:paperII}
]

export function stepLocation(target,terms){
 const spec=stepGuides.find(s=>s.guide===target.guide)
 if(!spec||target.manuscript!==(spec.edition??manuscript))return
 const {claim,id}=spec,t=terms[id]
 if(t?.sha!==target.sha||t.claim!==target.claim||t.name!==target.declaration)return
 return {book:spec.book??2,claim,id,route:target.path,view:'tree'}
}

function identity(z,path){
 const {node,scope}=follow(z,path)
 const kind=z.kind[node],payload=z.payloads[node]
 if(kind===0){
  const binder=scope[payload.index]
  return {node,reference:z.payloads[binder.node].binderName,binder:binder.path}
 }
 if(kind===6)return {node,reference:payload.binderName}
 if(kind===4)return {node,reference:payload.name}
 if(kind===5){
  let head=node
  while(z.kind[head]===5)head=z.children[head][0]
  if(z.kind[head]===4)return {node,reference:z.payloads[head].name}
 }
 throw Error('Unsupported step position')
}

export function checkStepIdentity(z,target){
 const fields=identity(z,target.path)
 return ['node','reference','binder'].every(k=>fields[k]===target[k])
}

export function stepTargets(z,t,id,book,claimIndex,lines){
 const spec=stepGuides.find(s=>s.id===id&&s.claim===claimIndex)
 if(!spec||book.sha!==(spec.edition??manuscript))return []
 const claim=book.claims[claimIndex]
 const quote=lines.slice(t.at-1,t.at-1+t.quote.split('\n').length).join('\n')
 if(t.claim!==claim.id||!claim.ids.includes(id)||quote!==t.quote||z.name!==t.name)return []
 const evidence=proofSteps(z,t)
 if(!evidence)return []
 const line=spec.guide==='pair'?2581:spec.guide==='kernel'?t.at-1:t.at
 const excerpt=spec.guide==='pair'?lines.slice(line-1,t.at).join('\n').split('  At ')[0]:spec.guide==='kernel'?lines.slice(line-1,t.at).join('\n').split(';')[0]:quote
 const paper=spec.book===1?'II':'III'
 const list=[]
 for(const [heading,explanation,links,range] of evidence.steps){
  for(const [label,path] of links){
   list.push({guide:spec.guide,position:String(list.length),manuscript:book.sha,claim:t.claim,
    title:evidence.title,label:paper+' · '+claim.number+' · '+label,explanation:heading+'. '+explanation,
    ...identity(z,path),declaration:t.name,sha:t.sha,scope:'Packet',line:evidence.rank?range[0]:line,
    excerpt:evidence.rank?rankExcerpt(lines,range):excerpt,path})
  }
 }
 return list
}
