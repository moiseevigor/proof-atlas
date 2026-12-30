import {illustrate} from './illustrations.js'

// A declaration may occur in multiple claims. Keep every incidence and the
// source location of each passage, including those without a separate claim.
export function articleIndex(book,index,terms,count,review){
 const entries=[...book.claims,...book.passages].map((c,i)=>{
  const claim=i<book.claims.length?i:null
  const [page,y]=c.spot||[]
  if(!Number.isInteger(page)||page<1||page>count||!Number.isFinite(y)||y<0||y>1)throw Error('Invalid PDF location for '+c.id)
  const web='#book='+index+'&page='+page
  const compare=claim==null?null:'#book='+index+'&claim='+claim
  const declarations=c.ids.map(id=>{
   const t=terms[id]
   if(!t)throw Error('Missing declaration '+id)
   return {id,name:t.name,module:t.module,line:t.line,packet:t.sha,
    url:compare?compare+'&id='+id+'&node=lean':'#classic=1&book='+index+'&claim='+i+'&id='+id}
  })
  return {id:c.id,kind:c.kind,title:c.title,number:c.number,claim,lines:[c.line,c.end],page,y,
   proof:c.proof||null,web,compare,review:review&&compare?review.file+'#nameddest=claim'+claim:null,declarations}
 }).sort((a,b)=>a.lines[0]-b.lines[0])
 return {schema:'article-links/1',source:book.file,sha:book.sha,pdf:book.file.replace(/\.tex$/,'.pdf'),pages:count,entries}
}

// Insert unindexed HTML around the original, hash-checked Lean pairs.
export function insertArticle({article,book,index,terms,review,sheet,toc,rows,windowed,jump,navigate}){
 const model=articleIndex(book,index,terms,article.pages,review)
 const targets=new Map(),pages=new Map()
 for(const [key,{claim}] of Object.entries(article.anchors)){
  const {prose,row}=rows[claim]
  targets.set(key,{prose,row,key,claim})
 }
 const stream=document.createDocumentFragment()
 const tabs=document.createElement('div')
 tabs.className='outlineTabs'
 tabs.innerHTML='<button>Sections</button><button>Results</button>'
 const results=document.createElement('div')
 results.append(...toc.childNodes)
 const contents=document.createElement('ol')
 contents.className='sectionList'
 const list=document.createElement('div')
 list.className='outlineScroll'
 list.append(contents,results)
 toc.append(tabs,list)
 const [sectionsTab,resultsTab]=tabs.children
 function select(resultsMode){
  results.hidden=!resultsMode
  contents.hidden=resultsMode
  sectionsTab.setAttribute('aria-pressed',String(!resultsMode))
  resultsTab.setAttribute('aria-pressed',String(resultsMode))
  list.scrollTop=0
 }
 sectionsTab.onclick=()=>select(false)
 resultsTab.onclick=()=>select(true)
 select(false)
 const levels=[contents],outline=new Map()
 let active
 function link(level,text,fn){
  if(level)levels.length=Math.min(level,levels.length)
  const li=document.createElement('li'),button=document.createElement('button')
  button.textContent=text
  button.onclick=fn
  li.append(button)
  levels.at(-1).append(li)
  if(level){
   const nested=document.createElement('ol')
   li.append(nested)
   levels.push(nested)
  }
  return button
 }
 function highlight(key){
  active?.removeAttribute('aria-current')
  active=outline.get(key)
  active?.setAttribute('aria-current','location')
 }
 function reveal(){
  const target=results.hidden?active:results.querySelector('[aria-current]')
  list.scrollTop=target?target.getBoundingClientRect().top-list.getBoundingClientRect().top+list.scrollTop-list.clientHeight*.35:0
 }
 function addTarget(key,row,prose,page){
  const target={row,prose,key}
  targets.set(key,target)
  if(page&&!pages.has(page))pages.set(page,target)
  return target
 }
 const figure=document.createElement('figure')
 figure.className='inlineExploration'
 const selected=illustrate(figure,model)
 for(const [k,block] of article.blocks.entries()){
  if(block.claim!=null){
   const item=rows[block.claim]
   const child=link(0,'',item.link.onclick)
   child.className='outlineResult'
   child.innerHTML=item.link.innerHTML
   outline.set(item.j,child)
   stream.append(item.row)
   addTarget(item.claim.id,item.row,item.prose,item.claim.spot?.[0])
   if(selected?.claim===item.j)item.prose.after(figure)
   continue
  }
  const row=document.createElement('section')
  row.className='articleText'
  row.innerHTML='<div class="comparisonPaper"><div class="prose"></div></div>'
  const prose=row.querySelector('.prose')
  stream.append(row)

  const key=block.ids[0]||'part-'+k
  row.dataset.part=key
  addTarget(key,row,prose,block.page)
  for(const id of block.ids)addTarget(id,row,prose)
  if(k===0)outline.set(key,link(1,'Title and abstract',()=>navigate(key)))
  for(const [,level,id,title] of block.html.matchAll(/<h([123])\b[^>]*id="([^"]+)"[^>]*>([\s\S]*?)<\/h\1>/g)){
   const label=document.createElement('span')
   label.innerHTML=title
   label.querySelectorAll('.katex-mathml').forEach(el=>el.remove())
   outline.set(id,link(Number(level),label.textContent,()=>navigate(id)))
  }
  if(!outline.has(key))outline.set(key,levels.at(-1).previousElementSibling)
  windowed.add(prose,{fragment:block.html,plain:block.plain},()=>{
   for(const p of prose.querySelectorAll('[data-proof-for]')){
    const j=Number(p.dataset.proofFor)
    const button=document.createElement('button')
    button.className='compareDeferred'
    button.textContent='Review with Lean · '+rows[j].claim.number
    button.onclick=()=>{
     jump(j)
     for(const d of rows[j].prose.querySelectorAll('.deferred'))d.open=true
    }
    p.before(button)
   }
  },k===0)
 }
 sheet.replaceChildren(stream)
 const download=document.createElement('a')
 download.textContent='Download article links · JSON'
 download.href=URL.createObjectURL(new Blob([JSON.stringify(model)],{type:'application/json'}))
 download.download=book.file.replace(/\.tex$/,'-links.json')
 list.append(download)
 sheet.addEventListener('click',ev=>{
  const a=ev.target.closest('a')
  if(!a||ev.metaKey||ev.ctrlKey||ev.shiftKey||ev.altKey)return
  const href=a.getAttribute('href')||''
  const key=a.dataset.reference||(href.startsWith('#')?href.slice(1):'')
  if(!targets.has(key))return
  ev.preventDefault();ev.stopPropagation()
  const claim=rows.find(item=>item.claim.id===key)
  if(claim)jump(claim.j)
  else navigate(key)
 },true)
 return {targets,pages,highlight,reveal}
}

export function linkDeferred(prose,claim,remote,navigate){
 const proofs=[...prose.querySelectorAll('.proof')]
 function collapse(nodes,id){
  if(!nodes.length)return
  const d=document.createElement('details')
  d.className='deferred'
  d.innerHTML='<summary>Compare later proof here</summary>'
  nodes[0].before(d)
  d.append(...nodes)
  if(id){
   const a=document.createElement('button')
   a.textContent='Read proof in article order →'
   a.onclick=()=>navigate(id)
   d.before(a)
  }
 }
 for(const [i,id] of remote||[])if(proofs[i])collapse([proofs[i]],id)
 if(claim.assembled)collapse([...prose.children].slice(1))
}

// Render editorial additions only after the original Lean anchors are applied.
// Formula and cross-reference nodes occupy one position regardless of typesetting.
function restorePaths(paragraph,paths){
 const points=[]
 function scan(node){
  if(node.nodeType===3){
   for(let i=0;i<node.length;i++)if(!/\s/.test(node.data[i]))points.push([node,i])
  }else if(node.matches?.('.math,[data-cites],[data-reference]')){
   points.push([node])
  }else node.childNodes.forEach(scan)
 }
 scan(paragraph)
 for(const {at,text} of paths.reverse()){
  const [node,i]=points[at]||[]
  const code=document.createElement('code')
  code.className='sourcePath'
  code.textContent=text
  const next=node?.nodeType===3?node.splitText(i):node
  if(next)next.before(code)
  else paragraph.append(code)
  if(next&&/^[\p{L}\d]/u.test(next.textContent))code.after(' ')
 }
}

export function completePassage(prose,edits){
 if(!edits)return
 const groups=[prose.firstElementChild,...prose.querySelectorAll('.proof')]
 edits.forEach(({cites,markers,paths,tags},k)=>{
  const group=groups[k]
  const paragraphs=group.querySelectorAll('p')
  for(const p of new Set(paths.map(x=>x.p)))restorePaths(paragraphs[p],paths.filter(x=>x.p===p))
  group.querySelectorAll('[data-cites]').forEach((el,i)=>{if(cites[i])el.innerHTML=cites[i]})
  group.querySelectorAll('ol>li').forEach((el,i)=>{if(markers[i])el.dataset.marker=markers[i]})
  for(const {index,labels} of tags){
   const display=group.querySelectorAll('.math.display')[index]
   for(const label of labels){
    const value='('+label+')'
    if([...display.querySelectorAll('small')].some(x=>x.textContent===value))continue
    const tag=document.createElement('small')
    tag.textContent=value
    display.append(tag)
   }
  }
 })
}
