// Each key describes a manuscript/declaration link. Each save has its own storage slot.
import {config,storage as legacy} from './config.js'
import {checkedSupport} from './citation-links.js'

// Failed verification must never select the legacy review namespace.
export const reviewSupport=await checkedSupport().catch(()=>undefined)
export const reviewPlan=reviewSupport?.pin
export const reviewsAvailable=reviewPlan!==undefined
export const storage=reviewPlan?'atlas-'+config.key+'-v2/'+reviewPlan+'/':legacy
const prefix=storage
export const statuses=['Needs review','Verified by reviewer','Partial correspondence','Disputed']
export const evidenceStatuses=['Uncertain','Supported as stated','Partial support','Unsupported']
export const premiseStatuses=['Uncertain','Explicit assumption','Derived in passage','Partial match','Conflict','No passage located']
let byLink=new Map()

export function readReviews(){
 const records=[]
 if(!reviewsAvailable)return records
 let keys
 try{keys=Object.keys(localStorage)}catch{keys=[]}
 for(const slot of keys){
  if(!slot.startsWith(prefix))continue
  try{
   const r=JSON.parse(localStorage.getItem(slot))
   if(!r||(r.supportPlan??null)!==reviewPlan)continue
   if(!(r.kind==='premise'?premiseStatuses:r.kind==='article-evidence'?evidenceStatuses:statuses).includes(r.status)||!['reviewer','reason','key','url','date','name'].every(k=>typeof r[k]==='string'))continue
   if(slot!==(r.id?r.key+'/note/'+r.id:r.key))continue
   records.push(r)
  }catch{ /* A broken record must not prevent reading the paper. */ }
 }
 records.sort((a,b)=>b.date.localeCompare(a.date))
 byLink=new Map()
 for(const r of records){
  if(!byLink.has(r.key))byLink.set(r.key,[])
  byLink.get(r.key).push(r)
 }
 return records
}

export function linkNotes(key,describe){
 const candidates=byLink.get(key)
 if(!candidates)return []
 const expected=describe()
 return candidates.filter(r=>Object.entries(expected).every(([k,v])=>r[k]===v))
}

export function judgment(notes){
 const states=new Set(notes.map(r=>r.status))
 if(states.size>1)return 'Verdicts differ'
 return notes[0]?.status||'Unreviewed'
}

export function saveReview(record){
 if(!reviewsAvailable||!record.key.startsWith(prefix))throw Error('Unverified review scope')
 if(reviewPlan)record={...record,supportPlan:reviewPlan}
 const id=crypto.randomUUID()
 localStorage.setItem(record.key+'/note/'+id,JSON.stringify({...record,id,date:new Date().toISOString()}))
 readReviews()
}
readReviews()
window.addEventListener('storage',event=>{
 if(event.key===null||event.key.startsWith(prefix))readReviews()
})
