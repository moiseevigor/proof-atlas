import {escape as e} from './term.js'

const defaultSchema='atlas-se2-position-v1'
const statuses=['Supports this step','Partial support','Disputed','Uncertain']
export const matchesPosition=(target,saved)=>Object.keys(target).every(k=>target[k]===saved?.[k])

function records(schema){
 const prefix=schema+'/'
 const entries=[]
 let keys
 try{keys=Object.keys(localStorage)}catch{return entries}
 for(const key of keys){
  if(!key.startsWith(prefix))continue
  try{
   const r=JSON.parse(localStorage.getItem(key))
   if(r?.target&&typeof r.target.label==='string'&&typeof r.target.position==='string'&&
      statuses.includes(r.status)&&typeof r.reviewer==='string'&&typeof r.reason==='string'&&
      key===prefix+r.id)entries.push(r)
  }catch{ /* Ignore unreadable local records. */ }
 }
 return entries.sort((a,b)=>String(b.date).localeCompare(String(a.date)))
}

export function localPositions(schema=defaultSchema){
 return records(schema)
}
export function matchingPositions(target,entries){
 return entries.filter(r=>matchesPosition(target,r.target))
}

export function reviewCounts(targets,schema){
 const notes=records(schema)
 return targets.filter(target=>notes.some(r=>matchesPosition(target,r.target))).length
}

export function positionVerdict(target,entries=records(defaultSchema)){
 const notes=matchingPositions(target,entries)
 if(!notes.length)return 'No local reviews'
 const verdict=new Set(notes.map(r=>r.status)).size>1?'Verdicts differ':notes[0].status
 return notes.length+' local '+(notes.length===1?'review':'reviews')+' · '+verdict
}

export function positionVerdicts(targets){
 const entries=records(defaultSchema)
 return targets.map(target=>positionVerdict(target,entries))
}

export function positionReview(box,target,requested,schema=defaultSchema,onSave){
 if(requested?.fromSearch&&!matchesPosition(target,requested.target))return
 const host=document.createElement('details')
 host.className='positionReview'
 box.querySelector('.inspection').after(host)
 host.innerHTML='<summary></summary><p>Judge only how this use of <b>'+e(target.reference)+'</b> supports “'+e(target.label)+'”. These local notes do not verify the whole clause.</p>'+
  '<details><summary>Read the step and manuscript excerpt</summary><p>'+e(target.explanation)+'</p><code>'+e(target.excerpt)+'</code></details>'+
  '<div class="history"></div><form><label>Reviewer<input required name="reviewer" maxlength="100"></label>'+
  '<label>Verdict<select required name="status"><option value="">Choose a verdict</option>'+
  statuses.map(s=>'<option>'+s+'</option>').join('')+'</select></label>'+
  '<label>Reason and remaining assumptions<textarea required name="reason" maxlength="5000"></textarea></label>'+
  '<button class="primary">Save local review</button></form><div role="status"></div>'
 const form=host.querySelector('form')
 const message=host.querySelector('[role=status]')
 function refresh(){
  const notes=records(schema).filter(r=>matchesPosition(target,r.target))
  const statusesSeen=new Set(notes.map(r=>r.status))
  host.querySelector('summary').textContent=notes.length?
   'Local reviews · '+notes.length+' · '+(statusesSeen.size>1?'Verdicts differ':notes[0].status):
   'Review this use · No local reviews'
  host.querySelector('.history').innerHTML=notes.map(r=>'<blockquote><b>'+e(r.status)+'</b> · '+e(r.reviewer)+
    '<p>'+e(r.reason)+'</p><small>'+e(r.date)+'</small></blockquote>').join('')
  if(requested&&!requested.fromSearch){
   host.open=true
   if(!notes.some(r=>r.id===requested.id))message.textContent='Saved review does not match this edition, explanation or path. It has not been applied.'
  }
 }
 refresh()
 form.onsubmit=event=>{
  event.preventDefault()
  const data=Object.fromEntries(new FormData(form))
  const reviewer=data.reviewer.trim(),reason=data.reason.trim()
  if(!reviewer||!reason||!statuses.includes(data.status)){
   message.textContent='Enter a reviewer, verdict and reason.'
   return
  }
  if(host.hidden||!box.isConnected)return
  const record={id:crypto.randomUUID(),date:new Date().toISOString(),target,reviewer,reason,status:data.status}
  try{
   localStorage.setItem(schema+'/'+record.id,JSON.stringify(record))
  }catch{
   message.textContent='Unable to save on this browser. Your draft is still here.'
   return
  }
  form.reset()
  refresh()
  onSave?.()
  message.textContent='Review saved on this browser.'
  message.scrollIntoView({block:'nearest'})
 }
 return route=>{host.hidden=route!==target.path}
}

export function reviewIndex(parent,reopen,schema=defaultSchema,filename){
 const notes=records(schema)
 if(!notes.length)return
 const section=document.createElement('details')
 section.id='positionReviews'
 section.innerHTML='<summary>Proof guide reviews · '+notes.length+' · Open or export</summary><p>Each record covers one labelled Lean use in a proof guide. Reopen to check it against the current proof.</p>'+
  notes.map(r=>'<button class="termRow"><b>'+e(r.target.label)+'</b><span>'+e(r.status)+' · '+e(r.reviewer)+'</span><small>'+e(r.date)+'</small></button>').join('')+
  '<button id="exportPositions">Export guide reviews</button>'
 for(const [i,b] of [...section.querySelectorAll('.termRow')].entries())b.onclick=()=>reopen(notes[i])
 section.lastElementChild.onclick=()=>{
  const link=document.createElement('a')
  link.download=filename??(schema===defaultSchema?'se2-guide-reviews.json':'abc-guide-reviews.json')
  link.href=URL.createObjectURL(new Blob([JSON.stringify({schema,reviews:notes},null,2)],{type:'application/json'}))
  link.click()
  URL.revokeObjectURL(link.href)
 }
 parent.prepend(section)
}
