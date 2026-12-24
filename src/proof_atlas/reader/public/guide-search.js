import {digest} from './clauses.js'
import {config} from './config.js'
import {positionVerdicts} from './position-reviews.js'

const titles={kernelLine:'II · Kernel line',kernelRank:'II · Kernel line and rank',pair:'II · Exactly two roots',kernel:'II · Kernel pairings',roots:'I · First root',continuity:'I · Continuity',branches:'I · Inverse branches',
 extrema:'I · Extreme phases',foldSign:'II · Fold sign',incidence:'II · Two maxima',
 winding:'III · Winding',clock:'III · Clock gap',cusp:'III · Cusp bounds',duration:'III · Return control',origin:'III · Initial position'}
export async function loadGuideIndex(){
 const raw=await (await fetch('guide-index.json')).text()
 if(await digest(raw)!==config.pins?.guides)throw Error('Index mismatch')
 return JSON.parse(raw)
}
let resume

export function guideSearch(input,host,index,open,proofs){
 const controls=document.createElement('div')
 controls.className='searchModes'
 controls.innerHTML='<button value="proofs">Proofs</button><button value="steps">Guide steps</button><button value="extra">Supplemental</button>'
 input.before(controls)
 const shortcut=document.createElement('button')
 shortcut.className='guideShortcut'
 shortcut.hidden=true
 shortcut.onclick=()=>controls.querySelector('[value=steps]').click()
 host.before(shortcut)
 let mode=resume?.mode||'proofs',data,loading
 input.value=resume?.query||''
 function draw(){
  for(const button of controls.children)button.setAttribute('aria-pressed',String(mode===button.value))
  input.placeholder=mode==='proofs'?'Statement, phrase, Lean name or dependency':'Explanation or Lean name'
  shortcut.hidden=true
  if(mode==='proofs')proofs()
  if(!data)return
  const query=input.value.toLowerCase().trim()
  const words=query.split(/\s+/)
  const matches=data.filter(t=>{
   if(mode==='extra'&&index.has(t.declaration))return false
   const text=[titles[t.guide],t.title,t.label,t.declaration,t.reference,t.explanation].join(' ').toLowerCase()
   return words.every(word=>text.includes(word))
  })
  if(mode==='proofs'){
   if(query&&matches.length){
    shortcut.textContent='Show '+matches.length+' matching guide '+(matches.length===1?'step':'steps')+' →'
    shortcut.hidden=false
   }
   return
  }
  const verdicts=positionVerdicts(matches)
  const count=document.createElement('p')
  count.setAttribute('role','status')
  const n=new Set(matches.map(t=>t.declaration)).size
  count.textContent=matches.length+' guide '+(matches.length===1?'step':'steps')+' · '+n+(n===1?' declaration':' declarations')
  const note=document.createElement('p')
  note.textContent='Supplemental proofs open inside the article guides. Select a step to check its exact Lean position.'
  host.replaceChildren(count,note)
  for(const [i,target] of matches.entries()){
   const button=document.createElement('button')
   button.className='termRow guideMatch'
   button.dataset.key=target.guide+'/'+target.position
   const title=document.createElement('b'),label=document.createElement('span'),ref=document.createElement('small')
   title.textContent=titles[target.guide]+(index.has(target.declaration)?'':' · Supplemental')
   label.textContent=target.label
   ref.textContent=target.declaration+' → '+target.reference
   button.append(title,label,ref,verdicts[i])
   button.onclick=event=>{
    event.stopPropagation()
    resume={mode,query:input.value,key:button.dataset.key}
    open({target,fromSearch:true})
   }
   host.append(button)
  }
 }
 async function select(){
  draw()
  if(!data&&(mode!=='proofs'||input.value.trim())){
   if(mode!=='proofs')host.textContent='Checking the guide index…'
   try{
    loading??=loadGuideIndex()
    data=await loading
    if(!host.isConnected)return
   }catch{
    loading=undefined
    if(mode!=='proofs')host.textContent='Guide index unavailable or changed. Proof search is still available.'
    return
   }
   draw()
  }
 }
 controls.onclick=event=>{
  if(!event.target.value)return
  mode=event.target.value
  resume=undefined
  select()
  input.focus()
 }
 input.oninput=()=>{resume=undefined;select()}
 select().then(()=>{
  if(!resume||!host.isConnected)return
  const previous=[...host.querySelectorAll('.guideMatch')].find(row=>row.dataset.key===resume.key)
  previous?.focus()
 })
}
