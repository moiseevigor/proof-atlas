import {loadGuideIndex} from './guide-search.js'
import {localPositions,matchingPositions,positionVerdict} from './position-reviews.js'

// A named clause may use supplemental proofs absent from the declaration list.
// Without a clause, only claim a link to the selected declarations.
export async function passageReviews(before,book,claim,declarations,clause,open){
 const notes=localPositions().filter(({target:t})=>
  t.manuscript===book.sha&&t.claim===claim.id&&
  (clause?t.clause===clause:!declarations||declarations.has(t.declaration)))
 if(!notes.length)return
 const group=document.createElement('details')
 group.className='passageReviews'
 const summary=document.createElement('summary')
 summary.textContent='Checking local proof reviews…'
 group.append(summary)
 before.before(group)
 let index
 try{index=await loadGuideIndex()}
 catch{
  summary.textContent='Local proof reviews unavailable'
  group.append('The guide index could not be checked. No verdicts were applied.')
  return
 }
 if(!group.isConnected)return
 renderReviews(group,index,notes,clause?'clause':declarations?'results':'statement',open)
}

export function renderReviews(group,index,notes,scope,open){
 const matches=[]
 for(const target of index){
  const entries=matchingPositions(target,notes)
  if(entries.length)matches.push({target,entries,disputed:entries.some(r=>r.status==='Disputed')})
 }
 const stale=notes.length-matches.reduce((n,x)=>n+x.entries.length,0)
 const disputed=matches.filter(m=>m.disputed).length
 const mixed=matches.filter(m=>new Set(m.entries.map(r=>r.status)).size>1).length
 const summary=document.createElement('summary')
 group.replaceChildren(summary)
 group.toggleAttribute('data-attention',!!(disputed||mixed))
 summary.textContent='Local reviews · '+matches.length+' proof '+(matches.length===1?'position':'positions')+
  (disputed?' · '+disputed+' disputed':'')+(mixed?' · '+mixed+' with differing verdicts':'')+
  (stale?' · '+stale+' unmatched':'')
 const note=document.createElement('p')
 note.textContent='For this '+scope+'. Each verdict concerns one Lean use. Reviewer identity and independence are unknown.'
 if(scope==='results')note.textContent='These notes concern uses in the linked results. They may cover other parts of the argument. Reviewer identity and independence are unknown.'
 if(stale)note.textContent+=' Unmatched records are excluded. Check the edition and saved paths in Reviews.'
 group.append(note)
 for(const {target,entries} of matches.sort((a,b)=>Number(b.disputed)-Number(a.disputed))){
  const item=document.createElement('section')
  const button=document.createElement('button')
  button.dataset.position=target.position
  button.textContent=target.label+' →'
  button.onclick=event=>{
   event.stopPropagation()
   open({...entries[0],target,fromPassage:true})
  }
  const status=document.createElement('strong')
  status.textContent=positionVerdict(target,entries)
  item.append(button,status)
  for(const entry of entries){
   const reason=document.createElement('p')
   reason.textContent=entry.status+' · '+entry.reviewer+' — '+entry.reason
   item.append(reason)
  }
  group.append(item)
 }
}
