import {fetchTerm} from './term.js'
import {readingEdition} from './editions.js'
import {escape as e} from './term.js'
import {annotateClaim} from './coverage.js'

// Presentation only. Keep the exact character stream, including indentation.
export function leanMarkup(source,numbered=false){
 let commentDepth=0,quoted=false
 const tokens=/--|\/-|-\/|"|\\.|[\p{L}_][\p{L}\p{M}\p{N}_'!?]*|\d+|:=|=>|→|↔|∀|∃|≤|≥|≠/gu
 const keywords=new Set('theorem lemma def example instance variable where let in if then else by have show from fun match with do calc suffices obtain'.split(' '))
 const steps=new Set('apply exact rw simp simpa rfl induction cases constructor intro refine omega ring nlinarith linarith norm_num assumption rcases'.split(' '))
 let declaration=false
 // Bound token markup even for a generated single-line certificate.
 let budget=1800
 return source.split('\n').map((line,i)=>{
  let offset=0,html=''
  for(const m of line.matchAll(tokens)){
   if(!budget)break
   const word=m[0]
   let kind
   if(commentDepth){
    if(word==='/-')commentDepth++
    if(word==='-/')commentDepth--
    continue
   }
   if(quoted){if(word==='"')quoted=false;continue}
   if(word==='--'){
    html+=e(line.slice(offset,m.index))+'<span class="lc">'+e(line.slice(m.index))+'</span>'
    offset=line.length
    break
   }
   if(word==='/-'){commentDepth++;continue}
   if(word==='"'){quoted=true;continue}
   if(keywords.has(word)){kind='lk';declaration=['theorem','lemma','def'].includes(word)}
   else if(declaration){kind='ln';declaration=false}
   else if(steps.has(word))kind='lt'
   else if(/^\d/.test(word))kind='lv'
   else if(/^[→↔∀∃≤≥≠:=]/.test(word))kind='lo'
   if(!kind)continue
   html+=e(line.slice(offset,m.index))+'<span class="'+kind+'">'+e(word)+'</span>'
   offset=m.index+word.length
   budget--
  }
  html+=e(line.slice(offset))
  return numbered?'<span class="sourceLine" data-row="'+(i+1)+'">'+html+'</span>':html
 }).join('\n')
}

// Share the verified manuscript markup with Compare. Cache by book identity
// and edition key, never by a declaration name or by displayed text.
const fragments=new WeakMap()
export function checkedFragment(book,claim,key){
 if(!fragments.has(book))fragments.set(book,new Map())
 const cache=fragments.get(book)
 if(!cache.has(key))cache.set(key,readingEdition(book,claim,key).then(result=>{
  if(result.problem)cache.delete(key)
  return result
 }))
 return cache.get(key)
}


// Keep offscreen prose searchable without retaining every KaTeX span in the DOM.
// Measure before eviction, so revisiting a section preserves the scroll range.
const plainText=new WeakMap()
export function searchable(text){
 return text.normalize('NFKC').toLowerCase().replace(/−/g,'-').replace(/\s+/g,' ').trim()
}
const searchIndex=new WeakMap()
export function indexPassage(data){
 if(!searchIndex.has(data)){
  const template=document.createElement('template')
  template.innerHTML=data.fragment
  const root=template.content
  const tex=Array.from(root.querySelectorAll('annotation'),node=>node.textContent)
  for(const node of root.querySelectorAll('.katex-mathml,style,script'))node.remove()
  for(const node of root.querySelectorAll('p,br,li,summary,div'))node.after(' ')
  const glyphs=searchable(root.textContent)
  // Never show flattened fractions or exponents as if they were formulas.
  for(const node of root.querySelectorAll('.katex'))node.replaceWith(' … ')
  const prose=root.textContent.replace(/\s+/g,' ').trim()
  searchIndex.set(data,{prose,words:searchable(prose),glyphs,tex})
 }
 return searchIndex.get(data)
}
function proseWindow(root,count){
 const entries=new Map()
 const near=new Set()
 function expand(el){
  const item=entries.get(el)
  if(!item||item.rendered)return
  item.rendered=true
  el.style.removeProperty('height')
  el.classList.remove('textPlaceholder')
  el.innerHTML=item.data.fragment
  item.decorate()
  const details=el.querySelectorAll('details')
  item.open?.forEach((open,i)=>{if(details[i])details[i].open=open})
 }
 function fold(el,height){
  const item=entries.get(el)
  if(!item||!item.rendered||!height||el.closest('details[open]')||el.contains(document.activeElement)||getSelection()?.containsNode(el,true))return
  item.open=Array.from(el.querySelectorAll('details'),d=>d.open)
  item.rendered=false
  el.classList.add('textPlaceholder')
  el.style.height=height+'px'
  el.textContent=item.text
 }
 let eviction,warm
 const observer=new IntersectionObserver(changes=>{
  for(const {target,isIntersecting} of changes){
   if(isIntersecting)near.add(target)
   else near.delete(target)
  }
  // Release distant markup after motion settles, batching layout reads.
  clearTimeout(eviction)
  eviction=setTimeout(()=>{
   const box=root.getBoundingClientRect()
   const away=[]
   for(const [el,item] of entries){
    if(!item.rendered||near.has(el))continue
    const rect=el.getBoundingClientRect()
    if(rect.bottom<box.top-2000||rect.top>box.bottom+2000||root.id!=='stream')away.push([el,rect.height])
   }
   for(const [el,height] of away)fold(el,height)
  },240)
  // Keep the next short flick within an already typeset band.
  if(root.id==='stream'&&root.closest('main[data-mode=geometry][data-expanded=""]')){
   clearTimeout(warm)
   warm=setTimeout(()=>{
    const box=root.getBoundingClientRect()
    const nearby=Array.from(entries.keys()).filter(el=>{
     const rect=el.getBoundingClientRect()
     return rect.height&&rect.bottom>box.top-2000&&rect.top<box.bottom+2000
    })
    for(const el of nearby)expand(el)
   },500)
  }
  for(const el of near)expand(el)
 },{root,rootMargin:root.id==='stream'?'850px 0px':'120px 0px'})
 function add(el,data,decorate,initial){
  let text=plainText.get(data)
  if(text===undefined){
   const template=document.createElement('template')
   template.innerHTML=data.fragment
   text=template.content.textContent
   plainText.set(data,text)
  }
  entries.set(el,{text,data,decorate})
  if(count<12||initial)expand(el)
  else{
   el.classList.add('textPlaceholder')
   el.textContent=text
  }
  if(count>=12)observer.observe(el)
  return text
 }
 // The static copy of a previously active article was display:none.
 // Observe it afresh even if both its previous and current positions are far away.
 function resume(el){
  if(count<12||!entries.has(el))return
  observer.unobserve(el)
  observer.observe(el)
 }
 return {add,expand,resume,close(){clearTimeout(warm);clearTimeout(eviction);observer.disconnect();entries.clear();near.clear()}}
}

// Only the selected claim owns the interactive guides and review handlers.
// The rest of the manuscript uses the same edition checks, in reading order.
export function continuous(terms, choose){
 const stream=document.getElementById('stream'), reader=document.getElementById('reader')
 let windowed
 let book, slots=[], active, timer, generation=0, pending=false, changed=false
 const top=el=>el.getBoundingClientRect().top-stream.getBoundingClientRect().top
 function jump(){
  clearTimeout(timer)
  const bar=document.querySelector('#reading>.bar').getBoundingClientRect()
  const inset=Math.max(0,bar.bottom-stream.getBoundingClientRect().top)
  stream.scrollTop+=top(reader.parentElement)-10-inset
  settled=stream.scrollTop
 }
 function start(b,i,title,question,selected){
  windowed?.close()
  windowed=proseWindow(stream,b.claims.length)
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
    const data=await checkedFragment(b,c,i+'-'+j)
    if(serial!==generation)return
    const prose=slots[j].querySelector('.paperInner .prose')
    if(data.problem){prose.textContent=data.problem;continue}
    windowed.add(prose,data,()=>annotateClaim(prose,c,terms,data.lines),false)
   }
  }
  // Do not race three offscreen requests against the first verified passage.
  checkedFragment(b,b.claims[selected],i+'-'+selected).then(()=>{
   if(serial===generation)for(let n=0;n<3;n++)load()
  })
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
  if(fresh)start(b,i,story.title,story.question,j)
  const slot=slots[j]
  if(!slot)return
  changed=active!==slot
  if(changed){
   const offset=top(slot)
   windowed.expand(slot.firstElementChild.querySelector('.prose'))
   if(active){
    active.firstElementChild.hidden=false
    windowed.expand(active.firstElementChild.querySelector('.prose'))
    copyDetails(reader,active.firstElementChild)
    windowed.resume(active.firstElementChild.querySelector('.prose'))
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

// A continuous claim-level review. The right column never invents sentence links.
export function compareArticle(book,index,title,selected,id,terms,open,initial='',selectedLean){
 const dialog=document.createElement('dialog')
 dialog.id='articleReview'
 dialog.setAttribute('aria-label','Compare article and Lean')
 dialog.innerHTML='<div class="compareBar"><strong>Article &amp; Lean</strong>'+
  '<input type="search" aria-label="Filter passages and Lean" placeholder="Find text or a Lean name">'+
  '<span role="status"></span><button class="indexAll">Load all statements</button><button class="done">Close</button></div>'+
  '<div class="sheets"><h1>'+e(title)+'</h1><p>Each row pairs an indexed passage with its linked declarations. A link can cover only part of the passage.</p></div>'
 document.body.append(dialog)
 const sheet=dialog.querySelector('.sheets'),query=dialog.querySelector('input'),status=dialog.querySelector('[role=status]')
 const loadAll=dialog.querySelector('.indexAll')
 const controller=new AbortController()
 const windowed=proseWindow(sheet,book.claims.length)
 const loaded=new Map(),queue=[]
 if(typeof selectedLean==='string')loaded.set(id,Promise.resolve(selectedLean))
 let running=0,all=false,remaining=book.claims.length,failed=0
 function pump(){
  while(running<3&&queue.length&&!controller.signal.aborted){
   const {term,resolve}=queue.shift()
   running++
   fetchTerm(term,terms[term],controller.signal).then(z=>resolve(z.lean)).catch(()=>{failed++;resolve(null)}).finally(()=>{running--;pump()})
  }
 }
 function source(term){
  if(!loaded.has(term)){
   loaded.set(term,new Promise(resolve=>queue.push({term,resolve})))
   pump()
  }
  return loaded.get(term)
 }

 const entries=[]
 const rows=book.claims.map((claim,j)=>{
  const row=document.createElement('section')
  row.hidden=true
  row.dataset.claim=j
  row.className='pair'
  row.innerHTML='<div class="comparisonPaper"><h2>'+e(claim.title)+'</h2><div class="prose">Loading passage…</div></div><div class="statements"></div>'
  const right=row.lastElementChild
  if(claim.ids.length){
   function jump(host,target,label){
    const button=document.createElement('button')
    button.className='pairJump'
    button.textContent=label
    button.onclick=()=>{
     sheet.scrollTop+=target.getBoundingClientRect().top-sheet.getBoundingClientRect().top-10
     target.tabIndex=-1
     target.focus({preventScroll:true})
    }
    host.prepend(button)
   }
   jump(row.firstElementChild,right,'Lean ↓')
   jump(right,row.firstElementChild,'Text ↑')
  }
  const head=document.createElement('h3')
  head.textContent=claim.ids.length?'Lean · '+claim.ids.length+' linked':'No Lean link'
  right.append(head)
  const ids=claim.ids.slice()
  if(j===selected&&ids.includes(id))ids.unshift(...ids.splice(ids.indexOf(id),1))
  const extra=document.createElement('details')
  extra.className='extra'
  extra.innerHTML='<summary>Other statements · '+(ids.length-1)+'</summary>'
  // Index names immediately. Most declarations are inside collapsed rows.
  const records=ids.map(term=>{
   const t=terms[term]
   const record={text:t.name.toLowerCase()}
   record.mount=()=>{
    if(record.entry)return record.entry
    const entry=document.createElement('details')
    entry.innerHTML='<summary>'+e(t.name)+'</summary><pre></pre><button>Inspect proof →</button>'
    const pre=entry.querySelector('pre')
    pre.textContent=record.excerpt??'Checking statement…'
    record.paint=()=>{
     if(!entry.open||record.painted||!record.excerpt)return
     pre.innerHTML=leanMarkup(record.excerpt)
     record.painted=true
    }
    entry.querySelector('button').onclick=()=>{dialog.close();open(j,term)}
    entry.ontoggle=()=>{if(entry.open){record.load();record.paint()}}
    if(term===ids[0])right.append(entry)
    else extra.append(entry)
    record.entry=entry
    return entry
   }
   record.load=async()=>{
    if(record.started||controller.signal.aborted)return
    record.started=true
    const lean=await source(term)
    if(controller.signal.aborted)return
    // Show an exact prefix. Keep the whole excerpt whenever the boundary is unclear.
    const boundary=lean?.search(/:=\s*by\b/)??-1
    const text=lean==null?'Lean packet unavailable or unmatched.':boundary<0?lean:lean.slice(0,boundary).trimEnd()
    record.excerpt=text
    if(record.entry)record.entry.querySelector('pre').textContent=text
    record.paint?.()
    record.text+=' '+searchable(text)
    record.done=true
    schedule()
   }
   return record
  })
  entries.push(...records)
  if(records.length)records[0].mount().open=j===selected&&ids[0]===id
  if(ids.length>1){
   extra.ontoggle=()=>{if(extra.open)for(const record of records)record.mount()}
   right.append(extra)
  }
  sheet.append(row)
  return {row,prose:row.querySelector('.prose'),text:claim.title.toLowerCase(),entries:records}
 })
 let frame
 function schedule(){if(!frame)frame=requestAnimationFrame(()=>{frame=0;filter()})}
 function filter(){
  if(remaining){status.textContent='Loading article…';return}
  const q=searchable(query.value)
  const single=q&&entries.filter(x=>x.text.includes(q)).length===1
  let shown=0
  for(const item of rows){
   const prose=item.text.includes(q)
   let found=false
   if(q&&(prose||item.entries.some(r=>r.text.includes(q))))for(const r of item.entries)r.mount()
   for(const record of item.entries){
    if(!record.entry)continue
    const match=record.text.includes(q)
    record.entry.hidden=!prose&&!match
    if(q&&single&&match&&!record.entry.open)record.entry.open=true
    found||=match
   }
   const extra=item.row.querySelector('.extra')
   if(extra&&q){
    extra.hidden=!extra.querySelector('details:not([hidden])')
    extra.open=!extra.hidden
   }else if(extra)extra.hidden=false
   item.row.hidden=!prose&&!found
   if(!item.row.hidden)shown++
   if(q&&shown===1&&!item.row.hidden)windowed.expand(item.prose)
  }
  status.textContent=shown+'/'+rows.length+' passages'+(failed?' · '+failed+' unavailable':'')
  if(all){
   const n=entries.filter(x=>x.done).length
   loadAll.textContent=n===entries.length?'Index complete':n+'/'+entries.length+' checked'
  }
 }
 query.oninput=()=>{filter();sheet.scrollTop=0}
 loadAll.onclick=()=>{
  all=true;loadAll.disabled=true
  for(const entry of entries)entry.load()
  filter()
 }
 dialog.querySelector('.done').onclick=()=>dialog.close()
 dialog.onclose=()=>{
  controller.abort()
  observer.disconnect()
  windowed.close()
  cancelAnimationFrame(frame)
  dialog.remove()
 }
 dialog.addEventListener('keydown',ev=>{
  ev.stopPropagation()
  if(ev.key==='Escape'){ev.preventDefault();dialog.close()}
 })
 dialog.addEventListener('click',ev=>ev.stopPropagation())
 dialog.showModal()
 query.value=initial
 dialog.querySelector('.done').focus({preventScroll:true})
 const observer=new IntersectionObserver(changes=>{
  for(const change of changes)if(change.isIntersecting){
   const item=rows.find(x=>x.row===change.target)
   if(item.entries.length&&!item.entries.some(x=>x.entry?.open)&&!query.value)item.entries[0].entry.open=true
   observer.unobserve(item.row)
  }
 },{root:sheet,rootMargin:'-8px 0px'})
 const order=rows.map((_,j)=>j)
 // Batch the article into one layout instead of reflowing hundreds of formulas per fetch.

 async function read(){
  while(order.length&&dialog.open){
   const j=order.shift(),item=rows[j]
   const data=await checkedFragment(book,book.claims[j],index+'-'+j)
   if(!dialog.open)return
   if(data.problem)item.prose.textContent=data.problem
   else windowed.add(item.prose,data,()=>{
    for(const node of item.prose.querySelectorAll('[id]'))node.removeAttribute('id')
    for(const link of item.prose.querySelectorAll('a[href]')){
     link.target='_blank'
     link.rel='noopener'
    }
   },j===selected)
   if(!data.problem)item.text+=' '+searchable(item.prose.textContent)
   remaining--
  }
 }
 filter()
 Promise.all([read(),read(),read()]).then(()=>{
  if(!dialog.open)return
  filter()
  if(!query.value&&selected>0&&rows[selected]){
   const align=()=>{sheet.scrollTop+=Math.ceil(rows[selected].row.getBoundingClientRect().top-sheet.getBoundingClientRect().top)}
   align()
   const initialTop=sheet.scrollTop
   document.fonts.ready.then(()=>{
    if(dialog.open&&!query.value&&initialTop===sheet.scrollTop)align()
   })
  }
  for(const item of rows)observer.observe(item.row)
 })
}
