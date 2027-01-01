import {proofUnits,inferUnit} from './inferences.js'
import {fetchTerm} from './term.js'
import {insertArticle,linkDeferred,completePassage} from './full-article.js'
import {checkedSource,checkedArticle,readingEdition} from './editions.js'
import {escape as e} from './term.js'
import {proofContext,resolveFormula,sourceLocationFor,annotateClaim} from './coverage.js'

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
// Passages fetched at once. The article is shown when all have arrived, so three
// at a time made a long article wait for dozens of round trips.
const READERS=16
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
// Keep the right-hand labels in the numbered rows of an aligned display.
function alignEquationNumbers(prose){
 for(const last of prose.querySelectorAll('.math.display > small + small:last-child')){
  const display=last.parentElement
  const tex=display.querySelector('annotation')?.textContent
  if(!tex?.startsWith('\\begin{aligned}'))continue
  const rows=tex.split('\\\\')
  const numbered=rows.map((row,i)=>/\\(?:notag|nonumber)\b/.test(row)?null:i+1).filter(Boolean)
  const labels=display.querySelectorAll(':scope > small')
  if(numbered.length!==labels.length)continue
  display.style.gridTemplateRows='repeat('+rows.length+',1fr)'
  labels.forEach((label,i)=>label.style.gridRow=numbered[i])
 }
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
  alignEquationNumbers(el)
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
  let text=data.plain??plainText.get(data)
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
  if(!document.getElementById('pdf').hidden){
   const start=document.createElement('button')
   start.dataset.fullPaper=''
   start.className='fullPaper'
   start.textContent='Read full article from page 1'
   intro.append(start)
  }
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
    windowed.add(prose,data,()=>annotateClaim(prose,c,terms,data.lines,false,data.htmlHash,b.sha),false)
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
 Promise.all(Array.from({length:READERS},read)).then(()=>{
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

// The passage owns its Lean blocks. There is only one reading position.
export async function pairedReader(books,terms,config,args,loadFacts){
 const get=id=>document.getElementById(id)
 const index=books[+args.book]?+args.book:0
 const book=books[index],story=config.story[index],claims=book.claims
 const selected=claims[+args.claim]?+args.claim:0
 const header=document.querySelector('header'),brand=header.querySelector('strong')??document.createElement('strong'),space=get('space')
 const shell=document.createElement('div')
 shell.id='articleReview'
 shell.innerHTML='<div id="side" hidden><div id="toc"></div></div><div class="sheets" tabindex="0" aria-label="Article with Lean"></div>'
 header.replaceChildren(brand,...header.querySelectorAll('a'))
 const title=document.createElement('select')
 title.setAttribute('aria-label','Switch article')
 config.story.forEach((s,i)=>title.add(new Option(s.title,i,false,i===index)))
 title.onchange=()=>location.assign(location.pathname+'#book='+title.value)
 const name=document.createElement('button')
 let authors=''
 name.className='paperName'
 name.textContent=story.title
 brand.replaceChildren(...brand.querySelectorAll('svg'),name)
 if(books.length>1)brand.append(title)
 try{
  const tex=(await checkedSource(book)).join('\n')
  const byline=tex.match(/\\author\{([\s\S]*?)\}\s*(?=\\(?:date|begin)\b)/)?.[1]
  if(byline){
   const clean=byline.replace(/\\thanks\{(?:[^{}]|\{[^{}]*\})*\}/g,'').replace(/\\and\b/g,', ').replace(/\s+/g,' ').trim()
   if(!/[\\{}]/.test(clean))authors=clean
  }
  const raw=tex.match(/\\title\{([\s\S]*?)\}\s*(?=\\(?:author|date|begin)\b)/)?.[1]
  if(raw){
   const text=raw.replace(/\\\\/g,' ').replace(/\\SE\b/g,'SE(2)').replace(/\\mathbb\{R\}/g,'ℝ')
    .replace(/\\rtimes/g,' ⋊ ').replace(/\^\{2\}/g,'²').replace(/\^\{3\}/g,'³')
    .replace(/\\(?:mathrm|text|emph)\b/g,'').replace(/[{}$]/g,'').replace(/\s+/g,' ').trim()
   if(text&&!text.includes('\\'))name.textContent=text
  }
 }catch{/* Passage verification supplies the manuscript error. */}
 document.title=name.textContent
 const info=document.createElement('span')
 info.id='articleInfo'
 info.textContent=document.title
 const fullTitle=document.title
 name.setAttribute('aria-label',fullTitle)
 const measure=document.createElement('span')
 measure.className='titleMeasure'
 measure.setAttribute('aria-hidden','true')
 const visibleTitle=document.createTextNode(fullTitle)
 name.replaceChildren(visibleTitle,measure)
 function fitTitle(){
  const width=name.clientWidth
  if(!width)return
  const words=fullTitle.split(' ')
  let text=fullTitle
  for(let keep=words.length-1;keep>=2;keep--){
   measure.textContent=text
   if(measure.offsetWidth<=width)break
   text=words.slice(0,Math.ceil(keep/2)).join(' ')+' … '+words.slice(-Math.floor(keep/2)).join(' ')
  }
  visibleTitle.data=text
 }
 new ResizeObserver(fitTitle).observe(name)
 document.fonts.ready.then(fitTitle)
 if(authors){
  const by=document.createElement('small')
  by.textContent=authors
  info.append(by)
 }
 brand.append(info)
 name.setAttribute('aria-controls',info.id)
 function showTitle(open){
  info.hidden=!open
  name.setAttribute('aria-expanded',String(open))
 }
 showTitle(false)
 name.onpointerenter=ev=>{if(ev.pointerType==='mouse')showTitle(true)}
 brand.onpointerleave=ev=>{if(ev.pointerType==='mouse')showTitle(false)}
 name.onfocus=()=>{if(name.matches(':focus-visible'))showTitle(true)}
 name.onblur=()=>showTitle(false)
 name.onclick=ev=>showTitle(ev.pointerType==='mouse'||info.hidden)
 document.addEventListener('pointerdown',ev=>{if(!brand.contains(ev.target))showTitle(false)})
 document.addEventListener('keydown',ev=>{if(ev.key==='Escape')showTitle(false)})
 const controls=document.createElement('nav')
 controls.innerHTML='<button id="contentsTab">Contents</button><button id="geometryTab">Geometry</button><button id="leanTab" aria-pressed="true">Lean</button><span class="toolDivider" aria-hidden="true"></span><button id="coverage" aria-pressed="false">Coverage</button>'
 header.append(controls)
 let reviewCopy,original,review
 if(config.pdf!==false){
  const pdf=document.createElement('details')
  pdf.className='pdfMenu'
  pdf.innerHTML='<summary>PDF</summary><div></div>'
  function option(label,file){
   const a=document.createElement('a')
   a.textContent=label;a.href=file;a.target='_blank';a.rel='noopener'
   a.onclick=()=>{pdf.open=false}
   pdf.lastChild.append(a)
   return a
  }
  original=option('Original article ↗',book.file.replace(/\.tex$/,'.pdf'))
  const copy=config.review?.[book.file]
  if(copy?.source===book.sha){
   pdf.firstChild.textContent='PDF + Lean'
   review=copy
   reviewCopy=option('Review with Lean ↗',copy.file)
  }
  header.append(pdf)
  document.addEventListener('pointerdown',ev=>{if(!pdf.contains(ev.target))pdf.open=false})
  document.addEventListener('keydown',ev=>{
   if(ev.key==='Escape'&&pdf.open){ev.stopImmediatePropagation();pdf.open=false;pdf.firstChild.focus()}
  })
 }
 const loading=get('readerLoading')
 document.body.replaceChildren(header,shell)
 if(loading)document.body.append(loading)
 document.body.classList.add('paired')
 const side=get('side'),toc=get('toc'),sheet=shell.querySelector('.sheets')
 const leanTab=get('leanTab')
 const leanHidden=()=>document.body.classList.contains('articleOnly')
 let restoreCoverage=false
 function setLean(visible){
  document.body.classList.toggle('articleOnly',!visible)
  leanTab.setAttribute('aria-pressed',String(visible))
  get('coverage').disabled=!visible
  get('coverage').title=visible?'Show article links':'Enable Lean to see coverage'
 }
 const reviewLink=['claim','node','id','fragment','mark','phrase','dep'].some(key=>args[key]!=null)
 setLean(reviewLink)
 document.body.inert=false
 let article,html
 if(original){
  try{
   article=await checkedArticle(book,index)
   if(article?.linkedPDF){
    original.href=article.linkedPDF.file
    original.textContent='Article · repaired links ↗'
   }
  }
  catch(err){
   sheet.textContent='Complete HTML article unavailable. '+err.message
   return
  }
 }
 side.append(space)
 const windowed=proseWindow(sheet,article?.blocks.length??claims.length)
 const loaded=new Map(),queue=[]
 let running=0,current=selected,term=claims[selected]?.ids[0],ticket=0,map,facts,ready=false
 function source(id){
  if(!loaded.has(id)){
   loaded.set(id,new Promise(resolve=>queue.push({id,resolve})))
   pump()
  }
  return loaded.get(id)
 }
 function pump(){
  while(running<3&&queue.length){
   const {id,resolve}=queue.shift()
   running++
   fetchTerm(id,terms[id]).then(z=>resolve(z.lean)).catch(()=>resolve(null)).finally(()=>{running--;pump()})
  }
 }
 const top=el=>el.getBoundingClientRect().top-sheet.getBoundingClientRect().top
 function align(el,offset=12){sheet.scrollTop+=top(el)-offset}
 function status(item,text){item.message.textContent=text}
 function proofRecord(item,id){
  const entry=document.createElement('details')
  entry.dataset.term=id
  entry.innerHTML='<summary><span>'+e(terms[id].name).replace(/[._]/g,'$&<wbr>')+'</span></summary><pre>Checking source…</pre><button hidden>Show proof</button><small hidden></small>'
  const pre=entry.querySelector('pre'),button=entry.querySelector('button'),note=entry.querySelector('small')
  pre.before(note)
  note.className='proofGuide'
  note.setAttribute('role','status')
  let code,cut,expanded=false,waiting,version=0
  function message(text){
   let feedback=note.querySelector('.proofFeedback')
   if(!feedback){
    feedback=document.createElement('span')
    feedback.className='proofFeedback'
    note.prepend(feedback)
   }
   feedback.textContent=text
  }
  const proofMarks=()=>linkedMarks(item,id).filter(m=>m.closest('.proof'))
  async function review(){
   windowed.expand(item.prose)
   const request=++version,marks=proofMarks()
   note.textContent='Checking proof steps…'
   await Promise.all(marks.filter(m=>m.dataset.query).map(m=>resolveFormula(m,terms,new AbortController().signal,null,null,source)))
   if(!expanded||!entry.open||request!==version||marks.some(m=>!item.prose.contains(m)))return
   const steps=new Map()
   for(const m of marks){
    const hint=sourceLocationFor(m,id)
    if(!hint)continue
    const key=hint.rows.join(',')
    if(!steps.has(key))steps.set(key,m)
    for(const n of hint.rows)pre.querySelector('[data-row="'+n+'"]')?.classList.add('proofHit')
   }
   note.replaceChildren()
   const refs=proofContext(item.prose,item.claim,books,terms).filter(r=>r.id===id)
   if(steps.size||marks.length){
    const go=document.createElement('button')
    if(steps.size){
     go.textContent='Show in article'
     go.onclick=()=>openStep(steps.values().next().value)
     const passages=[...steps.values()]
     const at=passages.findIndex(m=>m.classList.contains('chosenMark')||m.classList.contains('linkedScope'))
     if(at>=0)go.onclick=()=>openStep(passages[at])
     note.append(go,at<0?steps.size+' linked '+(steps.size===1?'step':'steps'):(at+1)+' of '+steps.size)
     if(steps.size>1)for(const [offset,label] of [[-1,'Previous step'],[1,'Next step']]){
      const move=document.createElement('button')
      move.textContent=offset<0?'←':'→'
      move.setAttribute('aria-label',label)
      move.disabled=!passages[at+offset]
      move.onclick=()=>openStep(passages[at+offset])
      note.append(move)
     }
    }else{
     go.textContent='Show passage'
     go.onclick=()=>{
      clearMarks()
      entry.classList.add('chosenMark')
      for(const m of proofMarks())m.classList.add('linkedScope')
      const first=proofMarks()[0]
      if(first)align(first,85)
     }
     note.append(go,'Declaration context only · no matching proof line')
    }
   }else note.textContent='No article proof step mapped.'
   const active=marks.find(m=>m.classList.contains('chosenMark'))
   if(active)message(sourceLocationFor(active,id)?.label||'No matching line for this passage.')
   for(const {link,dep} of refs){
    const ref=document.createElement('button')
    ref.textContent='Context · '+link.textContent+' ↔ '+terms[dep].name.split('.').at(-1)
    ref.title='The article cites this result and the Lean proof uses the linked declaration.'
    ref.onclick=()=>{clearPreview();align(link,80);link.classList.add('previewLine')}
    note.append(ref)
   }
   // Index reviewed local inferences separately from raw expression matches.
   const units=unitsFor(item)
   const matches=new Map()
   let passage
   try{
    for(const [n,u] of units.entries()){
     if(!expanded||!entry.open||request!==version||!u.block.isConnected)return
     for(const l of await evidenceFor(item,u)){
      if(l.id!==id||!matched(l))continue
      if(l.verdict==='yes')matches.set(l.row,n)
      if(passage==null||u.marks.includes(active)||route.node==='source-'+n+'-'+l.row)passage=n
     }
    }
   }catch{return}
   if(!expanded||!entry.open||request!==version)return
   for(const [row,n] of matches){
    const line=pre.querySelector('[data-row="'+row+'"]')
    if(line){
     line.classList.add('proofHit')
     line.dataset.inference=n
     line.title='Review this inference in the article'
    }
   }
   if(passage!=null){
    const go=document.createElement('button')
    go.textContent='Review proof'
    go.onclick=()=>reviewUnit(item,passage)
    note.prepend(go)
    positionGuide()
   }
  }
  async function openStep(mark){
   await inspect(item,mark,id)
   if(!mark.isConnected||!mark.classList.contains('chosenMark'))return
   if(top(mark)<0||top(mark)>sheet.clientHeight-70)align(mark,sheet.clientHeight*.43)
   revealRecord(item,entry.querySelector('.lineHit')||entry)
   save()
  }
  function stepAt(n){
   const marks=proofMarks().filter(m=>sourceLocationFor(m,id)?.rows.includes(n))
   const groups=new Set(marks.map(m=>m.dataset.clause||m))
   return groups.size===1?marks[0]:null
  }
  function proofLine(ev){
   const row=ev.target.closest('[data-row]')
   return expanded&&row&&!row.closest('.leanStatement')?Number(row.dataset.row):0
  }
  pre.onpointerover=ev=>{
   const n=proofLine(ev)
   if(!n)return
   clearPreview()
   const mark=stepAt(n)
   if(mark)for(const m of proofMarks())if(m===mark||mark.dataset.clause&&m.dataset.clause===mark.dataset.clause)m.classList.add('previewLine')
  }
  pre.onpointerout=clearPreview
  function paint(){
   const text=expanded||cut<0?code:code.slice(0,cut).trimEnd()
   pre.innerHTML=leanMarkup(text,true)
   if(cut>=0){
    // Split the rendered text, retaining source offsets even for an inline proof.
    const statement=document.createElement('span')
    statement.className='leanStatement'
    const range=document.createRange()
    range.selectNodeContents(pre)
    if(expanded){
     const walk=document.createTreeWalker(pre,NodeFilter.SHOW_TEXT)
     let left=cut
     while(walk.nextNode()){
      if(left<=walk.currentNode.length){range.setEnd(walk.currentNode,left);break}
      left-=walk.currentNode.length
     }
    }
    statement.append(range.extractContents())
    pre.prepend(statement)
   }
   button.hidden=cut<0
   button.textContent=expanded?'Hide proof':'Show proof'
   button.setAttribute('aria-expanded',String(expanded))
   note.hidden=!expanded
   if(expanded)review()
  }
  async function load(){
   if(!waiting)waiting=source(id).then(text=>{
    if(typeof text!=='string'){pre.textContent='Lean source unavailable or unmatched.';return}
    code=text
    cut=code.search(/:=\s*by\b/)
    paint()
   })
   await waiting
  }
  button.onclick=()=>{
   expanded=!expanded
   if(expanded||item.prose.querySelector('.proof .chosenMark')){
    ++ticket
    clearMarks()
    entry.classList.add('chosenMark')
   }
   const highlights=[...pre.querySelectorAll('.lineHit')].map(line=>line.dataset.row)
   paint()
   for(const n of highlights)pre.querySelector('[data-row="'+n+'"]')?.classList.add('lineHit')
   if(expanded){
    const first=pre.querySelector('.sourceLine:not(.leanStatement *)')
    if(first)revealRecord(item,first)
   }
   if(!expanded&&top(button)<0)align(button,sheet.clientHeight*.65)
  }
  entry.querySelector('summary').onclick=ev=>{
   if(entry.open&&entry.classList.contains('chosenMark')){
    ++ticket
    clearMarks()
    activate(item.j,id)
    return
   }
   ev.preventDefault()
   fromLean(item,id)
  }
  pre.onclick=ev=>{
   if(!getSelection().isCollapsed)return
   const n=proofLine(ev)
   if(!n&&expanded&&!ev.target.closest('.leanStatement'))return
   if(!n){fromLean(item,id,Number(ev.target.closest('[data-row]')?.dataset.row));return}
   const mark=stepAt(n)
   if(mark){openStep(mark);return}
   const inference=ev.target.closest('[data-row]').dataset.inference
   if(inference!=null){reviewUnit(item,+inference);return}
   clearMarks()
   entry.classList.add('chosenMark')
   ev.target.closest('[data-row]').classList.add('lineHit')
   status(item,'No unique article step mapped for this proof line.')
   message('No unique article step mapped for this proof line.')
  }
  entry.ontoggle=()=>{if(entry.open){load();if(expanded)review()}}
  async function show(hint,proof=false){
   entry.open=true
   const stamp=ticket
   await load()
   if(stamp!==ticket||!code)return
   if(proof&&cut>=0){
    if(!expanded){expanded=true;paint()}
    else await review()
    if(stamp!==ticket)return
   }
   if(!hint)return
   if(!expanded&&(hint.proof||hint.rows.some(n=>!pre.querySelector('[data-row="'+n+'"]')))){expanded=true;paint()}
   for(const n of hint.rows)pre.querySelector('[data-row="'+n+'"]')?.classList.add('lineHit')
   highlight(hint,'atlas-expression')
  }
  function highlight(hint,key){
   if(hint.span){
    const line=pre.querySelector('[data-row="'+hint.span.row+'"]')
    if(line){
     const walker=document.createTreeWalker(line,NodeFilter.SHOW_TEXT)
     const range=new Range()
     let pos=0
     while(walker.nextNode()){
      const node=walker.currentNode,end=pos+node.length
      if(pos<=hint.span.start&&hint.span.start<end)range.setStart(node,hint.span.start-pos)
      if(pos<hint.span.end&&hint.span.end<=end){
       range.setEnd(node,hint.span.end-pos)
       CSS.highlights?.set(key,new Highlight(range));break
      }
      pos=end
     }
    }
   }
  }
  function preview(hint){
   if(!entry.open)return
   if(hint.span)highlight(hint,'atlas-hover')
   else for(const n of hint.rows)pre.querySelector('[data-row="'+n+'"]')?.classList.add('previewLine')
  }
  return {entry,show,preview}
 }
 const filter=document.createElement('select')
 filter.setAttribute('aria-label','Filter contents')
 const kinds=[...new Set(claims.map(c=>c.kind).filter(Boolean))]
 filter.add(new Option('All results · '+claims.length,''))
 for(const kind of kinds)filter.add(new Option(kind[0].toUpperCase()+kind.slice(1)+' · '+claims.filter(c=>c.kind===kind).length,kind))
 toc.append(filter)
 filter.onchange=()=>{
  for(const item of rows)item.link.hidden=!!filter.value&&item.claim.kind!==filter.value
  for(const heading of toc.querySelectorAll('h4'))heading.hidden=!rows.some(item=>item.heading===heading&&!item.link.hidden)
  const scroller=toc.querySelector(".outlineScroll")||toc
  scroller.scrollTop=0
 }
 let section,heading
 const rows=claims.map((claim,j)=>{
  const row=document.createElement('section')
  row.className='pair';row.dataset.claim=j
  const label=[claim.number,claim.title].filter(Boolean).join('  ')
  const link=document.createElement('button')
  const group=claim.number?.split('.')[0]
  if(group!==section){
   section=group
   heading=document.createElement('h4')
   heading.textContent='Section '+group
   toc.append(heading)
  }
  const kind=claim.kind||'result'
  link.innerHTML='<small>'+e(kind[0].toUpperCase()+kind.slice(1)+' '+(claim.number||''))+'</small>'+e(claim.title||'')
  link.onclick=()=>jump(j)
  toc.append(link)
  row.innerHTML='<div class="comparisonPaper"><h2>'+e(label)+'</h2><div class="prose">Loading passage…</div></div><div class="statements"><h3>'+e(claim.ids.length?'Lean · '+label:'No linked Lean declaration')+'</h3><div class="matchStatus" role="status"></div></div>'
  const right=row.lastElementChild,prose=row.querySelector('.prose')
  const item={j,claim,link,heading,row,right,prose,message:right.querySelector('.matchStatus'),records:new Map()}
  function mount(id){
   if(!item.records.has(id)){
    const record=proofRecord(item,id)
    item.records.set(id,record)
    right.append(record.entry)
   }
   return item.records.get(id)
  }
  item.order=()=>{
   const ids=new Set(claim.ids)
   const ordered=new Set()
   for(const mark of prose.querySelectorAll('[data-links]')){
    // An alternate witness for a shared assumption should not move a
    // later conclusion ahead of its first substantive occurrence.
    const primary=mark.dataset.contextTerm??mark.dataset.links
    for(const id of primary.split(',').map(Number))if(ids.has(id))ordered.add(id)
   }
   for(const id of ids)ordered.add(id)
   item.first=ordered.values().next().value
   let previous=item.message
   for(const id of ordered){
    const entry=mount(id).entry
    if(previous.nextElementSibling!==entry)previous.after(entry)
    previous=entry
   }
  }
  item.front=id=>{
   if(id==null)return
   for(const [n,record] of item.records)if(n!==id)record.entry.open=false
   item.primary=id
   return mount(id)
  }
  item.mount=mount
  sheet.append(row)
  return item
 })
 let showDependencies
 function visitDependency(id){
  if(id===route.dep)return
  save()
  if(id==null)delete route.dep
  else route.dep=id
  showDependencies(id,term)
  draw()
  save(true)
 }
 function draw(){
  if(!map||side.hidden||space.hidden)return
  const linked=route.dep==null?-1:claims.findIndex(c=>c.ids.includes(route.dep))
  map({...book,label:story.title},story.groups,terms,linked<0?current:linked,linked<0?term:route.dep)
  get('edges').disabled=term==null
  get('edges').title='Explore direct proof dependencies in the index'
 }
 history.scrollRestoration='manual'
 let route={},restoring=false
 function save(push=false){
  if(restoring)return
  const readingStart=!article&&leanHidden()&&route.claim===0&&!route.node&&route.dep==null
  const hash='#'+new URLSearchParams(readingStart?{book:index}:route)
  const item=rows[current]
  const state={hash,route,offset:top(html?.targets.get(route.section)?.row||item.row),side:shell.dataset.side,large:space.classList.contains('large'),
   leanVisible:!leanHidden(),restoreCoverage,coverage:shell.classList.contains('showLinks'),lean:item.right.scrollTop,camera:map?.camera(),refs:!!map?.facts}
  history[push?'pushState':'replaceState'](state,'',hash)
 }
 const reveal=document.createElement('button')
 reveal.className='revealLean'
 reveal.textContent='Lean ↓'
 reveal.hidden=true
 shell.append(reveal)
 function clearPreview(){
  CSS.highlights?.delete('atlas-hover')
  sheet.querySelectorAll('.previewLine').forEach(el=>el.classList.remove('previewLine'))
 }
 function linkedMarks(item,id){
  return [...item.prose.querySelectorAll('[data-links]')].filter(m=>m.dataset.links.split(',').includes(String(id)))
 }
 function showScope(item,id,mark){
  const proof=mark?.closest('.proof')
  for(const el of linkedMarks(item,id)){
   if(proof?(el===mark||mark.dataset.clause&&el.dataset.clause===mark.dataset.clause):!el.closest('.proof'))el.classList.add('linkedScope')
  }
 }
 let reviewing
 function fitReview(){
  if(!reviewing)return
  const bottom=reviewing.row.getBoundingClientRect().bottom-sheet.getBoundingClientRect().top
  reviewing.right.style.setProperty('--review-height',Math.max(230,bottom-45)+'px')
 }
 sheet.addEventListener('scroll',fitReview)
 window.addEventListener('resize',fitReview)
 function stopReview(){
  if(!reviewing)return
  reviewing.right.classList.remove('reviewing')
  reviewing.right.querySelector('.inference')?.remove()
  CSS.highlights?.delete('atlas-inference')
  reviewing=null
 }
 function unitsFor(item){
  windowed.expand(item.prose)
  if(!item.units?.[0]?.block.isConnected)item.units=proofUnits(item.prose,item.claim,books,terms,book.sha)
  return item.units
 }
 async function showEvidence(item,n,id,row){
  const u=unitsFor(item)[n]
  if(!u)return
  const version=++ticket
  const link=(await evidenceFor(item,u)).find(l=>l.id===id&&l.row===row)
  if(!link||version!==ticket)return
  if(ready)save()
  clearMarks()
  const record=item.front(id)
  record.entry.classList.add('chosenMark')
  activate(item.j,id,'',null,ready,'source-'+n+'-'+row)
  CSS.highlights?.set('atlas-inference',new Highlight(u.range))
  await record.show({rows:link.rows,proof:true,label:link.note},true)
  if(version!==ticket||restoring)return
  const line=record.entry.querySelector('.lineHit')||record.entry
  revealRecord(item,line)
  if(matchMedia('(max-width:850px)').matches)align(line,60)
  save()
 }
 function sourceNode(node){return /^source-\d+-\d+$/.test(node)}
 function evidenceFor(item,step){
  return step.links??=inferUnit(step,item.hash,terms,source)
 }
 function reviewNode(node){return /^step-\d+$/.test(node)}
 async function reviewUnit(item,n){
  for(const d of item.prose.querySelectorAll('.deferred'))d.open=true
  const units=unitsFor(item),u=units[n]
  if(!u)return
  if(ready)save()
  const stamp=++ticket
  clearMarks()
  reviewing=item
  const panel=document.createElement('section')
  panel.className='inference'
  panel.innerHTML='<nav><button aria-label="Previous passage">←</button><strong>Passage '+(n+1)+' / '+units.length+'</strong><button aria-label="Next passage">→</button><button>Done</button></nav><div role="status">Checking Lean source…</div>'
  item.right.classList.add('reviewing')
  item.message.after(panel)
  item.right.scrollTop=0
  const [prev,next,done]=panel.querySelectorAll('button')
  prev.disabled=!n;next.disabled=n===units.length-1
  prev.onclick=()=>reviewUnit(item,n-1)
  next.onclick=()=>reviewUnit(item,n+1)
  done.onclick=()=>{
   save();++ticket;clearMarks()
   activate(item.j,undefined,'',null,true)
  }
  CSS.highlights?.set('atlas-inference',new Highlight(u.range))
  const body=panel.lastChild
  const evidence=step=>evidenceFor(item,step)
  let links
  try{links=await evidence(u)}catch{
   body.textContent='Cannot verify this source. Reload to retry.'
   links=null
  }
  if(stamp!==ticket)return
  const id=links?.find(matched)?.id??links?.[0]?.id??u.ids[0]??null
  activate(item.j,id,'',null,ready,'step-'+n)
  if(links){
   body.replaceChildren()
   if(!links.length){
    body.textContent='No inference mapped here.'
    const note=document.createElement('small')
    note.textContent=u.ids.length?'Related declarations only · '+u.ids.map(i=>terms[i].name).join(', '):'This passage has no local Lean evidence in the index.'
    body.append(note)
   }
   for(const l of links){
    const labels={yes:'Reviewed inference',editorial:'Reviewed passage',context:'Context only',part:'Supporting step only',no:'Different conclusion',unreviewed:'Unreviewed suggestion'}
    const card=document.createElement('article')
    card.dataset.verdict=l.verdict
    card.innerHTML='<strong>'+labels[l.verdict]+'</strong><small>'+e(terms[l.id].name)+'</small><p>'+e(l.note)+'</p>'
    if(l.name)card.querySelector('small').append(' · uses '+l.name)
    if(l.line){
     const pre=document.createElement('pre')
     pre.innerHTML=leanMarkup(l.line)
     card.append(pre)
     const open=document.createElement('button')
     open.textContent='Full Lean proof'
     open.onclick=()=>showEvidence(item,n,l.id,l.row)
     card.append(open)
    }
    body.append(card)
   }
   const skip=document.createElement('button')
   skip.textContent='Next reviewed passage'
   skip.onclick=async()=>{
    skip.disabled=true;skip.textContent='Checking…'
    try{
     for(let k=n+1;k<units.length;k++){
      if((await evidence(units[k])).some(matched)){
       if(ticket===stamp)reviewUnit(item,k)
       return
      }
      if(ticket!==stamp)return
     }
     skip.textContent='No further reviewed passages'
    }catch{skip.textContent='Source unavailable'}
   }
   if(!next.disabled)panel.append(skip)
  }
  if(!restoring){
   if(top(u.range)<12||top(u.range)>sheet.clientHeight*.44||!ready)align(u.range,sheet.clientHeight*.2)
   save()
  }
  fitReview()
 }
 const matched=l=>['yes','editorial'].includes(l.verdict)
 // Only inspect proofs whose Lean pane is visible. Reuse the same evidence as review.
 const reviewObserver=new IntersectionObserver(entries=>{
  for(const {target,isIntersecting} of entries)if(isIntersecting){
   reviewObserver.unobserve(target)
   summarizeReview(rows[+target.closest('.pair').dataset.claim],target)
  }
 })
 async function summarizeReview(item,start){
  try{
   const units=unitsFor(item)
   if(!units.length){start.remove();return}
   let first,exact=0,editorial=0
   for(const [n,u] of units.entries()){
    const links=await evidenceFor(item,u)
    if(!links.some(matched))continue
    first??=n
    if(links.some(l=>l.verdict==='yes'))exact++
    else editorial++
   }
   const total=units.length
   const kinds=[exact&&'inference',editorial&&'editorial'].filter(Boolean).join(' + ')
   start.disabled=false
   start.textContent='Review proof · '+(exact+editorial)+'/'+total+' passages · '+(kinds||'no reviewed matches')+' →'
   start.onclick=()=>reviewUnit(item,first??0)
  }catch{
   start.textContent='Review proof · count unavailable'
   start.disabled=false
   start.onclick=()=>reviewUnit(item,0)
  }
 }
 function attachReview(item,hash){
  item.hash=hash
  item.units=null
  const block=item.prose.querySelector('.proof')
  if(!block)return
  if(item.boundReview)return
  const start=document.createElement('button')
  start.className='startReview'
  start.textContent='Checking proof matches…'
  start.disabled=true
  item.message.before(start)
  reviewObserver.observe(start)
  item.boundReview=true
  item.prose.addEventListener('click',ev=>{
   if(reviewing!==item||!ev.target.closest('.proof')||ev.target.closest('a')||!getSelection().isCollapsed)return
   const point=document.caretPositionFromPoint?.(ev.clientX,ev.clientY)??document.caretRangeFromPoint?.(ev.clientX,ev.clientY)
   if(!point)return
   const n=unitsFor(item).findIndex(u=>u.range.isPointInRange(point.offsetNode??point.startContainer,point.offset??point.startOffset))
   if(n<0)return
   ev.stopPropagation()
   reviewUnit(item,n)
  },true)
 }
 function clearMarks(){
  stopReview()
  CSS.highlights?.delete('atlas-inference')
  clearPreview()
  sheet.querySelectorAll('.linkedScope').forEach(el=>el.classList.remove('linkedScope'))
  reveal.hidden=true
  sheet.querySelectorAll('.lineHit,.chosenMark').forEach(el=>el.classList.remove('lineHit','chosenMark'))
  sheet.querySelectorAll('.reverseNote').forEach(el=>el.remove())
  sheet.querySelectorAll('.matchStatus').forEach(el=>el.replaceChildren())
  CSS.highlights?.delete('atlas-expression')
 }
 function activate(j,id=rows[j].primary??rows[j].first??claims[j].ids[0],fragment='',mark=null,push=false,node=''){
  rows[current].link.removeAttribute('aria-current')
  current=j;term=id
  if(original&&claims[j].spot)original.hash='page='+claims[j].spot[0]
  if(reviewCopy)reviewCopy.hash=claims[j].kind==='passage'?'':'nameddest=claim'+j
  rows[j].link.setAttribute('aria-current','location')
  html?.highlight(j)
  const state={book:index,claim:j}
  if(id!=null)state.id=id
  if(fragment)state.fragment=fragment
  if(mark)state.mark=[...rows[j].prose.querySelectorAll('[data-links]')].indexOf(mark)
  if(node)state.node=node
  if(route.dep!=null&&!restoring&&id!=null)state.dep=id
  if(route.dep!=null&&!restoring)showDependencies(state.dep,id)
  route=state
  save(push)
  draw()
 }
 // Stabilize explicit navigation while adjacent KaTeX and statements
 // acquire their true heights. A user gesture always takes priority.
 let landing
 function release(event){
  // A coverage change leaves the reading position intact while math settles.
  if(event?.target===get('coverage')&&event.type!=='wheel')return
  landing=null
 }
 for(const event of ['pointerdown','wheel','touchstart','keydown'])document.addEventListener(event,release,{capture:true,passive:true})
 function land(item,mark,restoreOffset){
  const token=landing={}
  const start=performance.now()
  function settle(){
   if(token!==landing)return
   const deep=mark?.isConnected&&top(mark)-top(item.row)>sheet.clientHeight*.67
   const fraction=mark?.closest?.('.proof')?0.43:0.25
   const el=deep&&restoreOffset==null?mark:item.row,offset=restoreOffset??(deep?sheet.clientHeight*fraction:0)
   if(Math.abs(top(el)-offset)>1)align(el,offset)
   if(performance.now()-start<850)requestAnimationFrame(settle)
   else release()
  }
  settle()
 }
 leanTab.onclick=()=>{
  release()
  const hide=!leanHidden()
  const anchor=[...sheet.querySelectorAll('.comparisonPaper :is(h2,p,.display,li)')].find(el=>
   el.getBoundingClientRect().bottom>sheet.getBoundingClientRect().top+12&&top(el)<sheet.clientHeight)
   ??rows[current].row
  const y=anchor.getBoundingClientRect().top
  if(hide){
   restoreCoverage=shell.classList.contains('showLinks')
   ++ticket
   clearMarks()
   delete route.mark
   delete route.fragment
   if(route.node!=='claim')delete route.node
  }
  setLean(!hide)
  coverage(!hide&&restoreCoverage)
  sheet.scrollTop+=anchor.getBoundingClientRect().top-y
  const pair=anchor.closest('.pair,.articleText')
  land({row:pair},null,top(pair))
  save()
 }
 let pyramidTarget
 function jump(j,id,node='',fromPyramid=false){
  const item=rows[j]
  if(!item)return
  save()
  if(!fromPyramid&&route.dep!=null){delete route.dep;showDependencies(null)}
  ++ticket
  clearMarks()
  pyramidTarget=fromPyramid&&space.classList.contains('large')?item:null
  if(!pyramidTarget){
   if(space.classList.contains('large'))get('expand').click()
   if(matchMedia('(max-width:950px)').matches)sidebar('')
  }
  windowed.expand(item.prose)
  item.right.scrollTop=0
  if(id!=null&&item.claim.ids.includes(id)){
   if(leanHidden()){setLean(true);coverage(restoreCoverage)}
   const record=item.front(id)
   record.show()
   sheet.querySelectorAll('details.chosenMark').forEach(el=>el.classList.remove('chosenMark'))
   record.entry.classList.add('chosenMark')
   revealRecord(item,record.entry)
  }
  activate(j,id,'',null,true,node)
  land(item)
  save()
 }
 let frame,timer
 function remember(){
  clearTimeout(timer)
  timer=setTimeout(()=>{if(ready&&!restoring)save()},120)
 }
 sheet.addEventListener('scroll',remember,true)
 // Near the end of a pair the sticky pane moves above the visible sheet.
 // Keep proof feedback visible within the remaining portion of that pane.
 function positionGuide(){
  const guide=sheet.querySelector('.chosenMark[open] .proofGuide:not([hidden])')
  if(!guide)return
  const panel=guide.closest('.statements')
  const inset=panel.scrollHeight>panel.clientHeight?Math.max(0,-top(panel)):0
  guide.style.top=inset+'px'
 }
 sheet.addEventListener('scroll',positionGuide)
 window.addEventListener('resize',positionGuide)
 sheet.onscroll=()=>{
  if(!ready||frame||landing)return
  frame=requestAnimationFrame(()=>{
   frame=0
   // Resizing geometry must not replace the result under review.
   if(landing||restoring||route.dep!=null||pyramidTarget)return
   // A reflow can bring the previous heading above the reading line.
   // Preserve the explicit selection while the chosen passage is visible.
   const selectedMark=route.mark!=null&&rows[current].prose.querySelector('.chosenMark')
   if(selectedMark&&top(selectedMark)<sheet.clientHeight&&selectedMark.getBoundingClientRect().bottom>sheet.getBoundingClientRect().top)return
   if(html){
    const visibleRow=[...sheet.children].find(el=>top(el)<=110&&top(el)+el.offsetHeight>110)
    if(visibleRow?.dataset.part){
     if(route.section!==visibleRow.dataset.part&&html.targets.get(route.section)?.row!==visibleRow){
      route={book:index,section:visibleRow.dataset.part}
      html.highlight(route.section)
      save()
     }
     return
    }
   }
   const j=rows.findLastIndex(item=>top(item.row)<=Math.min(120,sheet.clientHeight*.2))
   if(reviewing&&top(reviewing.row)<sheet.clientHeight&&reviewing.row.getBoundingClientRect().bottom>sheet.getBoundingClientRect().top)return
   if(j>=0&&(j!==current||route.section)&&top(rows[j].row)+rows[j].row.offsetHeight>0){if(reviewing){++ticket;stopReview()}reveal.hidden=true;activate(j)}
  })
 }
 get('edges').disabled=true
 async function sidebar(which){
  const item=rows[current]
  const visible=el=>top(el)>0&&top(el)<sheet.clientHeight
  const chosen=item.prose.querySelector('.chosenMark')
  const anchor=chosen&&visible(chosen)?chosen:[...sheet.querySelectorAll('.comparisonPaper h1,.comparisonPaper p,.comparisonPaper .display')].find(visible)||item.row
  const y=top(anchor)
  const x=anchor.getBoundingClientRect().left
  if(space.classList.contains('large'))get('expand').click()
  side.hidden=!which;space.hidden=which!=='geometry';toc.hidden=which!=='contents'
  shell.dataset.side=which
  for(const key of ['contents','geometry'])get(key+'Tab').setAttribute('aria-pressed',String(which===key))
  if(ready)align(anchor,y)
  if(ready&&!restoring&&matchMedia('(prefers-reduced-motion:no-preference)').matches){
   const dx=x-anchor.getBoundingClientRect().left
   if(dx)sheet.animate([{transform:'translateX('+dx+'px)'},{transform:'none'}],{duration:180,easing:'ease-out'})
  }
  if(which==='contents'&&item.link.hidden){filter.value='';filter.onchange()}
  if(which==='contents'){
   if(html)html.reveal()
   else toc.scrollTop=item.link.offsetTop-toc.offsetTop-toc.clientHeight*.35
  }
  if(which!=='geometry'){
   if(route.dep!=null){delete route.dep;showDependencies(null);save()}
   map?.pause();return
  }
  if(!map){
   const {pyramid,dependencies}=await import('./graph.js')
   map??=pyramid(get('graph'),node=>{
    if(route.dep!=null&&node.term!=null){
     visitDependency(node.term)
     return true
    }
    if(node.fact){
     const place=facts.places(facts.get(node.fact)).find(p=>p.book===index&&rows[p.claim])
     if(place)jump(place.claim,undefined,'ref-'+node.fact,true)
    }else jump(node.claim,node.term??undefined,['root','idea','claim','term'][node.level],true)
    return true
   })
   showDependencies??=dependencies(space,terms,claims,visitDependency,(j,id)=>{
    jump(j,id,'term')
   })
   showDependencies(null)
   get('edges').onclick=()=>visitDependency(route.dep==null?term:null)
  }
  draw()
 }
 for(const key of ['contents','geometry'])get(key+'Tab').onclick=()=>sidebar(shell.dataset.side===key?'':key)
 get('expand').onclick=event=>{
  const large=space.classList.toggle('large')
  get('expand').textContent=large?'Return':'Open larger'
  get('expand').setAttribute('aria-pressed',String(large))
  if(!large){
   const selected=pyramidTarget
   pyramidTarget=null
   if(event.isTrusted&&matchMedia('(max-width:950px)').matches)sidebar('')
   if(selected&&event.isTrusted)land(selected)
  }
  if(ready&&event.isTrusted)save()
 }
 get('refs').hidden=!config.references
 get('refs').onclick=async()=>{
  const btn=get('refs')
  btn.disabled=true
  try{
   facts??=await loadFacts()
   map.facts=map.facts?null:facts.draw(index)
   btn.setAttribute('aria-pressed',String(!!map.facts))
   get('refKey').hidden=!map.facts
   draw()
  }catch{btn.textContent='Unavailable'}finally{btn.disabled=false}
 }
 document.addEventListener('keydown',ev=>{
  if(ev.key==='Escape'){
   if(route.dep!=null)visitDependency(null)
   else if(space.classList.contains('large'))get('expand').click()
   else sidebar('')
  }
 })
 sidebar('')
 function coverage(on){
  shell.classList.toggle('showLinks',on)
  get('coverage').setAttribute('aria-pressed',String(on))
  for(const mark of sheet.querySelectorAll('[data-links]'))mark.tabIndex=on?0:-1
 }
 get('coverage').onclick=()=>coverage(!shell.classList.contains('showLinks'))
 function revealRecord(item,focus){
  const panel=item.right
  if(panel.scrollHeight<=panel.clientHeight)return
  const delta=top(focus)-top(panel)
  const start=Math.max(0,-top(panel))
  const end=Math.min(panel.clientHeight,sheet.clientHeight-top(panel))
  positionGuide()
  const guide=focus.closest('details')?.querySelector('.proofGuide:not([hidden])')
  const inset=guide?guide.offsetHeight+12:0
  if(delta<start+inset||delta>end-95)panel.scrollTop+=delta-start-inset-50
 }
 async function fromLean(item,id,line){
  windowed.expand(item.prose)
  // Reverse the same many-to-many links used by article clicks, including proofs.
  const marks=linkedMarks(item,id)
  const matched=line&&marks.filter(m=>sourceLocationFor(m,id)?.rows.includes(line))
  const group=matched?.length?matched:marks
  const mark=group[0]
  for(const el of group)if(el.closest('.deferred'))el.closest('.deferred').open=true
  if(ready)save()
  const stamp=++ticket
  clearMarks()
  showScope(item,id,mark)
  for(const el of group)el.classList.add('chosenMark')
  const record=item.front(id)
  record.entry.classList.add('chosenMark')
  activate(item.j,id,'',mark,ready,'lean')
  // Keep the explanation beside the open declaration even in a long scrolled list.
  const shared=group.some(m=>m.dataset.links.includes(','))
  const note=document.createElement('small')
  note.className='reverseNote'
  note.setAttribute('role','status')
  note.textContent=!mark?'No article passage mapped for this declaration.'
   :shared?'Shared passage · linked to several declarations'
   :!matched?.length&&!marks.some(m=>sourceLocationFor(m,id))?'Declaration link only':''
  if(note.textContent)record.entry.firstElementChild.after(note)
  await record.show(matched?.length===1?sourceLocationFor(mark,id):null)
  if(stamp!==ticket||restoring)return
  if(mark&&!group.some(el=>top(el)>=0&&top(el)<sheet.clientHeight-45))align(mark,60)
  revealRecord(item,record.entry)
  save()
 }
 async function inspect(item,mark,preferred){
  if(leanHidden())return
  const stamp=++ticket
  const ids=mark.dataset.links.split(',').map(Number).filter(n=>item.claim.ids.includes(n))
  if(!ids.length)return
  if(ready)save()
  clearMarks()
  mark.classList.add('chosenMark')
  if(mark.dataset.query){
   status(item,'Checking source…')
   await resolveFormula(mark,terms,new AbortController().signal,undefined,null,source)
   if(stamp!==ticket)return
  }
  const exact=ids.filter(id=>sourceLocationFor(mark,id))
  const context=Number(mark.dataset.contextTerm)
  const targets=ids.includes(context)?[context,...exact.filter(n=>n!==context)]:exact.length?exact:ids
  const open=targets.find(n=>item.records.get(n)?.entry.open)
  const id=targets.includes(preferred)?preferred:open??targets[0]
  activate(item.j,id,mark.dataset.fragment,mark,ready)
  item.front(id)
  item.right.scrollTop=0
  showScope(item,id,mark)
  const hint=sourceLocationFor(mark,id)
  status(item,mark.closest('.proof')&&!hint?'Proof passage · no unique Lean line':id===context?mark.dataset.contextNote:hint?(hint.label||''):(ids.length===1?'Declaration link only':'Several linked declarations · no unique line'))
  for(const n of targets){
   if(ids.includes(context)&&n!==id)continue
   const record=item.mount(n)
   record.entry.classList.add('chosenMark')
   const location=sourceLocationFor(mark,n)
   if(n===id||(location&&!location.editorial))await record.show(location,!!mark.closest('.proof'))
   if(ticket!==stamp)return
  }
  const target=item.mount(id).entry
  const focus=target.querySelector('.lineHit')||target
  // Only the evidence pane may scroll in response to a coverage click.
  revealRecord(item,focus)
  if(matchMedia('(max-width:850px)').matches&&ready){
   reveal.hidden=false
   reveal.onclick=()=>{
    reveal.hidden=true
    align(focus,70)
   }
  }
  save()
 }
 let pendingSection
 function navigate(key,push=true){
  const destination=html?.targets.get(key)
  if(!destination)return
  if(push&&!ready){pendingSection=key;return}
  if(push)save()
  if(!restoring&&matchMedia('(max-width:950px)').matches)sidebar('')
  if(ready){++ticket;clearMarks()}
  windowed.expand(destination.prose)
  const target=key==='title-block-header'?destination.row:destination.prose.querySelector('[id="'+CSS.escape(key)+'"]')||destination.row
  route={book:index,section:key}
  html.highlight(key)
  if(original)original.hash=''
  if(reviewCopy)reviewCopy.hash=''
  land({row:target})
  if(ready)save(push)
 }
 if(article)html=insertArticle({article,book,index,terms,review,sheet,toc,rows,windowed,jump,navigate})
 const order=rows.slice()
 async function read(){
  while(order.length){
   const item=order.shift(),{claim,j,prose}=item
   const data=await checkedFragment(book,claim,index+'-'+j)
   if(data.problem){prose.textContent=data.problem;rows[j].order();continue}
   windowed.add(prose,data,()=>{
    annotateClaim(prose,claim,terms,data.lines,false,data.htmlHash,book.sha)
    if(article){
     completePassage(prose,article.corrections?.[j])
     for(const [key,anchor] of Object.entries(article.anchors)){
      if(anchor.claim!==j)continue
      const tag=[...prose.querySelectorAll('.math.display small')].find(el=>el.textContent==='('+anchor.number+')')
      if(tag)tag.id=key
     }
     linkDeferred(prose,claim,article.remote[j],navigate)
    }
    item.order()
    attachReview(item,data.htmlHash)
    for(const a of prose.querySelectorAll('a[href]')){
     const href=a.getAttribute('href')
     if(href.startsWith('#')){
      a.onclick=ev=>{
       ev.preventDefault()
       const ref=new URLSearchParams(href.slice(1))
       if(ref.has('claim')&&ref.has('book')&&Number(ref.get('book'))!==index){location.hash=href;return}
       const target=(ref.has('claim')&&rows[+ref.get('claim')])||rows.find(x=>x.claim.id===href.slice(1)||x.prose.querySelector('[id="'+CSS.escape(href.slice(1))+'"]'))
       if(target)jump(target.j)
       else status(item,'Reference outside the indexed passages.')
      }
     }else{a.target='_blank';a.rel='noopener'}
    }
    for(const mark of prose.querySelectorAll('[data-links]')){
     mark.tabIndex=shell.classList.contains('showLinks')?0:-1
     mark.setAttribute('role','button')
     mark.onpointerenter=ev=>{
      if(leanHidden()||ev.pointerType==='touch')return
      clearPreview()
      for(const id of mark.dataset.links.split(',').map(Number)){
       const hint=sourceLocationFor(mark,id)
       if(hint)rows[j].records.get(id)?.preview(hint)
      }
     }
     mark.onpointerleave=clearPreview
     mark.onfocus=()=>{if(mark.matches(':focus-visible')&&!mark.classList.contains('chosenMark'))inspect(item,mark)}
     mark.onclick=ev=>{if(!ev.target.closest('a')&&getSelection().isCollapsed)inspect(item,mark)}
     mark.onkeydown=ev=>{if(['Enter',' '].includes(ev.key)){ev.preventDefault();inspect(item,mark)}}
    }
   },j===selected)
  }
 }
 await Promise.all(Array.from({length:READERS},read))
 const item=rows[selected]
 if(!item)return
 const initial=html&&args.claim==null&&args.node==null&&args.id==null&&args.fragment==null
 const firstKey=initial&&(html.targets.has(args.section)?args.section:args.page>1?
  [...html.pages].filter(([p])=>p<=+args.page).sort(([a],[b])=>b-a)[0]?.[1].key:null)
 const id=item.claim.ids.includes(+args.id)?+args.id:item.first??item.claim.ids[0]
 if(args.node==='term'&&id!=null)await item.front(id).show()
 activate(selected,id,'',null,false,args.node)
 const mark=args.mark!=null?item.prose.querySelectorAll('[data-links]')[+args.mark]:args.fragment&&[...item.prose.querySelectorAll('[data-links]')].find(el=>el.dataset.fragment===args.fragment||el.dataset.query===args.fragment)
 if(sourceNode(args.node))await showEvidence(item,+args.node.split('-')[1],id,+args.node.split('-')[2])
 else if(reviewNode(args.node))await reviewUnit(item,+args.node.slice(5))
 else if(args.node==='lean'&&id!=null)await fromLean(item,id)
 else if(mark){coverage(true);await inspect(item,mark,id)}
 if(args.phrase&&!mark)coverage(true)
 if(args.dep!=null&&Number.isInteger(+args.dep)&&terms[+args.dep]){
  await sidebar('geometry')
  route.dep=+args.dep
  showDependencies(route.dep,term)
  draw()
 }
 await document.fonts.ready
 if(initial)navigate(firstKey||'title-block-header',false)
 else land(item,mark,reviewing||sourceNode(args.node)?top(item.row):undefined)

 if(args.geometry==='1'||(args.geometry==='wide'&&matchMedia('(min-width:951px)').matches))await sidebar('geometry')
 ready=true
 shell.dataset.ready='true'
 save()
 if(pendingSection)navigate(pendingSection)
 window.onpopstate=async event=>{
  const state=event.state
  if(!state?.route||state.route.book!==index){location.reload();return}
  restoring=true
  release()
  ++ticket
  clearMarks()
  if(state.route.section&&html){
   await sidebar(state.side)
   setLean(state.leanVisible!==false)
   coverage(state.coverage)
   navigate(state.route.section,false)
   land({row:html.targets.get(state.route.section).row},state.offset)
   restoring=false
   return
  }
  const {claim:j,id,mark,node}=state.route,here=rows[j]
  windowed.expand(here.prose)
  activate(j,id,'',null,false,node)
  await sidebar(state.side)
  if(state.large)get('expand').click()
  if(map&&state.camera)map.restore(state.camera)
  if(state.side==='geometry'&&state.refs!==!!map?.facts)await get('refs').onclick()
  restoreCoverage=state.restoreCoverage
  setLean(state.leanVisible!==false)
  coverage(state.coverage)
  const target=here.prose.querySelectorAll('[data-links]')[mark]
  if(sourceNode(node))await showEvidence(here,+node.split('-')[1],id,+node.split('-')[2])
  else if(reviewNode(node))await reviewUnit(here,+node.slice(5))
  else if(node==='lean'&&id!=null)await fromLean(here,id)
  else if(target)await inspect(here,target,id)
  else if(node==='term'&&id!=null){
   const record=here.front(id)
   await record.show()
   if(node)record.entry.classList.add('chosenMark')
  }
  else for(const {entry} of here.records.values())entry.open=false
  route={...state.route}
  showDependencies?.(route.dep,term)
  draw()
  here.right.scrollTop=state.lean
  land(here,null,state.offset)
  restoring=false
 }
 window.onhashchange=()=>{if(history.state?.hash!==location.hash)location.reload()}
}
