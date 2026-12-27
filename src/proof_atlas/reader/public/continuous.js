import {readingEdition} from './editions.js'
import {escape as e} from './term.js'
import {annotateClaim} from './coverage.js'

// Only the selected claim owns the interactive guides and review handlers.
// The rest of the manuscript uses the same edition checks, in reading order.
export function continuous(terms, choose){
 const stream=document.getElementById('stream'), reader=document.getElementById('reader')
 let book, slots=[], active, timer, generation=0, pending=false, changed=false
 const top=el=>el.getBoundingClientRect().top-stream.getBoundingClientRect().top
 function jump(){
  clearTimeout(timer)
  stream.scrollTop+=top(reader.parentElement)-10
  settled=stream.scrollTop
 }
 function start(b,i,title,question){
  book=b
  const serial=++generation
  active=null
  const intro=document.createElement('div')
  intro.className='manuscript'
  intro.innerHTML='<h1>'+e(title)+'</h1><p>'+e(question)+'</p>'
  slots=b.claims.map((c,j)=>{
   const el=document.createElement('article')
   el.dataset.section=j
   const staticPart=document.createElement('div')
   staticPart.className='paperInner'
   staticPart.innerHTML='<h2>'+e(c.title)+'</h2><div class="prose">Loading…</div>'
   el.append(staticPart)
   return el
  })
  const coverageButton=document.getElementById('coverage')
  const count=b.claims.filter(c=>c.ids.length).length
  coverageButton.dataset.count=count+'/'+slots.length
  coverageButton.setAttribute('aria-label','Coverage · '+count+' of '+slots.length+' claims linked')
  coverageButton.title=count+' of '+slots.length+' claims have Lean links. Select highlighted text to inspect a link.'
  coverageButton.style.setProperty('--linked',100*count/(slots.length||1)+'%')
  stream.replaceChildren(intro,...slots)
  const queue=slots.map((_,j)=>j)
  async function load(){
   while(serial===generation&&queue.length){
    const j=queue.shift(), c=b.claims[j]
    const {fragment,problem,lines}=await readingEdition(b,c,i+'-'+j)
    if(serial!==generation)return
    const prose=slots[j].querySelector('.paperInner .prose')
    if(problem){prose.textContent=problem;continue}
    prose.innerHTML=fragment
    annotateClaim(prose,c,terms,lines)
   }
  }
  for(let n=0;n<3;n++)load()
 }
 function copyDetails(from,to){
  const before=from.querySelectorAll('.prose details')
  to.querySelectorAll('.prose details').forEach((detail,i)=>{
   if(before[i]&&before[i].querySelector('summary')?.textContent===detail.querySelector('summary')?.textContent)
    detail.open=before[i].open
  })
 }
 function mount(b,i,j,story,keep){
  // Capture the incoming section before changing any height above it.
  // Never reuse a previous claim's evidence while its replacement loads.
  clearTimeout(timer)
  const fresh=b!==book
  if(fresh)start(b,i,story.title,story.question)
  const slot=slots[j]
  if(!slot)return
  changed=active!==slot
  if(changed){
   const offset=top(slot)
   if(active){
    active.firstElementChild.hidden=false
    copyDetails(reader,active.firstElementChild)
   }
   active=slot
   slot.firstElementChild.hidden=true
   slot.firstElementChild.after(reader)
   if(keep)stream.scrollTop+=top(slot)-offset
   else if(j===0)stream.scrollTop=0
   // Align direct links after the full section and badges have their final height.
  }
 }
 // Preserve the actual text on screen, even when a split changes line wrapping.
 let settled
 function anchor(target){
  clearTimeout(timer)
  const slot=target?.closest('article[data-section]')
  const marks=el=>[...el.querySelectorAll('.paperInner:not([hidden]) [data-links]')]
  const index=slot?marks(slot).indexOf(target):-1
  const y=target?.getBoundingClientRect().top
  return ()=>{
   const node=index<0?target:marks(slot)[index]
   if(node?.isConnected){
    const box=stream.getBoundingClientRect()
    const goal=Math.max(box.top,Math.min(y,box.bottom-48))
    stream.scrollTop+=node.getBoundingClientRect().top-goal
   }
   settled=stream.scrollTop
  }
 }
 function coverage(on){
  stream.classList.toggle('covered',on)
  slots.forEach((slot,j)=>{
   let badge=slot.querySelector(':scope > button')
   if(!badge){
    badge=document.createElement('button')
    badge.className='linkCount'
    const n=book.claims[j].ids.length
    badge.textContent=n?n+' Lean '+(n===1?'link':'links'):'No Lean link'
    badge.disabled=!n
    badge.setAttribute('aria-label',book.claims[j].title+' · '+badge.textContent)
    if(n)badge.onclick=()=>choose(j,true,badge)
    slot.append(badge)
   }
   badge.hidden=!on
  })
 }
 stream.addEventListener('scroll',()=>{
  clearTimeout(timer)
  if(stream.scrollTop===settled)return
  settled=undefined
  timer=setTimeout(()=>{
   if(!stream.clientHeight||!active||pending||!reader.dataset.key)return
   const j=Math.max(0,slots.findLastIndex(slot=>top(slot)<Math.min(145,stream.clientHeight*.32)))
   if(slots[j]!==active||stream.hasAttribute('aria-busy'))choose(j,false)
  },180)
 })
 stream.addEventListener('click',ev=>{
  const slot=ev.target.closest('article[data-section]')
  if(!slot||slot===active||ev.target.closest('button,a,summary,input,select')||!getSelection().isCollapsed)return
  const link=ev.target.closest('[data-links]')
  choose(Number(slot.dataset.section),!!link&&stream.classList.contains('covered'),link)
 })
 return {anchor,mount,coverage,jump,loading(){pending=true;clearTimeout(timer)},ready(keep){
  if(changed){
   copyDetails(active.firstElementChild,reader)
   if(!keep&&active!==slots[0])jump()
  }
  pending=false
 }}
}
