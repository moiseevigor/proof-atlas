import {proofFlow} from './proof-flow.js'
import {bindingPanel} from './bindings.js'
import {compareOccurrences} from './occurrence-groups.js'
import {inputContext,readerInputs} from './inputs.js'
import {positionVerdict} from './position-reviews.js'
import {outlineSteps} from './argument-map.js'
import {application,binderUses,occurrences,constantGroups} from './locate.js'
import {escape as e,follow,geometry,ports} from './term.js'

const kernelRoles=[
 ['Eq.trans','Simplify the whole left side','The chained equality reduces the covector of the sum to t. This call carries that equality into a proposition. It is the archived reference.'],
 ['Eq.trans','Cancel the angular sum','The equality combines the first two pairings to replace the angular contribution by zero.'],
 ['Eq.trans','Simplify the first summand','The equality reduces the covector of a·u to zero inside a sum.'],
 ['hu','Scale the first zero','Apply scalar multiplication by a to the equality covector(u) = 0.'],
 ['hv','Scale the second zero','Apply scalar multiplication by b to the equality covector(v) = 0.'],
 ['hξ','Keep the time coefficient','Apply scalar multiplication by t to covector(ξ) = 1. This is why the time term survives.'],
 ['hk','Apply the covector','This is the call written explicitly in Lean. Its last argument is the original vector equation hk. The other six calls simplify the scalar result.']
]
function kernelCalls(term,z){
 if(term.sha!=='286ef92297e2ff0d31d5fb0794b0b87393d21b7c497a0e8546c57c9816565b1b')return []
 const hits=occurrences(z,'congrArg')
 if(hits.total!==7||hits.at(1)!==term.path)throw Error('Kernel references changed')
 return kernelRoles.map(([input,title,role],i)=>{
  const head=hits.at(i+1),app=head.replace(/(\/fn)+$/,'')
  const arg=app+'/arg'
  const {node,scope}=follow(z,arg)
  const binder=z.kind[node]===0?scope[z.payloads[node].index]:null
  let root=node
  while(z.kind[root]===5)root=z.children[root][0]
  const name=binder?z.payloads[binder.node].binderName:z.payloads[root].name
  if(head!==app+'/fn'.repeat(6)||z.payloads[follow(z,head).node].name!=='congrArg'||input!==name||
     (i===6&&binder?.path!=='value'+'/body'.repeat(13)))throw Error('Kernel argument changed')
  return {input,title,role,head,app,arg,binder:binder?.path}
 })
}

export function kernelEvidence(z,t){
 const calls=kernelCalls(t,z)
 if(!calls.length)return
 return {kernel:true,title:'Why the time component vanishes',
  steps:calls.map(({title,role,head,app,arg,input},i)=>{
   const call='Call '+(i+1)+' · '+title
   return [call,role,[[call+' · constant',head],[call+' · application',app],[call+' · last argument '+input,arg]]]
  })}
}

export function kernelStep(term,z){
 const calls=kernelCalls(term,z)
 if(!calls.length)return ''
 return '<div class="why kernelSteps"><small>Why the time component vanishes</small>'+
  '<p>The kernel equation hk says a·u + b·v + t·ξ = 0. Apply the covector to both sides. By linearity this gives a·0 + b·0 + t·1 = 0, so t = 0.</p>'+
  '<p>Lean takes those three pairings as hypotheses here. Their geometric justification is a separate step.</p>'+
  '<button data-route="'+calls[6].head+'">Inspect congrArg applied to hk →</button> '+
  '<button data-route="'+calls[6].binder+'">See the assumption hk →</button>'+
  '<details class="kernelCalls"><summary>Why are there seven calls to congrArg?</summary>'+
  '<p>The source writes one call. The compiled proof also records simplification. Compare the last arguments in proof-tree order, which differs from the order of the mathematical reasoning.</p>'+
  '<ol>'+calls.map(c=>'<li><button data-route="'+c.head+'">'+c.title+' · '+c.input+' →</button>'+
   '<button data-route="'+c.app+'">Application →</button> <button data-route="'+c.arg+'">Last argument →</button></li>').join('')+'</ol></details></div>'
}

function describeCall(context,calls,route){
 const index=calls.findIndex(c=>[c.head,c.app,c.arg].includes(route))
 if(index<0)return
 const c=calls[index]
 const label=route===c.head?'constant':route===c.arg?'last argument':'application'
 const options=[[c.head,'Constant'],[c.app,'Application'],[c.arg,'Last argument'],
  index===6?[calls[0].head,'Compare archived call 1']:[calls[6].head,'Compare call 7 on hk']]
 const links=options.filter(([path])=>route!==path).map(([path,title])=>
  '<button data-route="'+path+'">'+title+' →</button>')
 context.insertAdjacentHTML('beforeend','<div class="why kernelCall"><small>Editorial reading · Call '+(index+1)+' of 7 · '+label+'</small>'+
  '<p><b>'+c.title+'</b> · '+c.input+'</p><p class="inspection">'+c.role+'</p>'+links.join(' ')+'</div>')
}

export function explanationList(context,positions,source=false){
 if(!positions.length)return ()=>{}
 const list=document.createElement('details')
 list.className='explanationList'
 const summary=document.createElement('summary')
 summary.textContent='Linked explanations · '+positions.length
 list.append(summary)
 const rows=positions.map(target=>{
  const button=document.createElement('button')
  button.type='button'
  button.dataset.route=target.path
  button.textContent=target.label
  const status=document.createElement('span')
  button.append(status)
  list.append(button)
  return {button,status,target}
 })
 list.ontoggle=()=>{
  if(list.open)for(const {status,target} of rows)status.textContent=positionVerdict(target)
 }
 if(source){
  context.before(list)
  return
 }
 const back=document.createElement('button')
 back.className='beforeExplanation'
 back.textContent='← Return to previous proof position'
 back.hidden=true
 context.before(list,back)
 let selected
 list.onclick=event=>{
  const button=event.target.closest('button[data-route]')
  if(!button)return
  if(selected&&!back.dataset.route&&selected!==button.dataset.route)back.dataset.route=selected
  list.open=false
 }
 return route=>{
  selected=route
  if(route===back.dataset.route)delete back.dataset.route
  back.hidden=!back.dataset.route
  for(const {button,target} of rows){
   if(route===target.path)button.setAttribute('aria-current','location')
   else button.removeAttribute('aria-current')
  }
 }
}

// Interpret the selected occurrence, never the node in isolation. Keep these
// frames in sync with proof_atlas.context.logical_context (see context-parity).
export function logicalContext(z,route){
 const [root,...steps]=route.split('/')
 const {node}=follow(z,route)
 const frames=[]
 let current=z[root],i=0
 const frame=(kind,label)=>frames.push({kind,label,node:current,route:[root,...steps.slice(0,i)].join('/')})
 function advance(count=1){
  for(let n=0;n<count;n++){
   current=z.children[current][ports[z.kind[current]].indexOf(steps[i++])]
  }
 }
 if(root==='value')frame('proof','Proof term')
 while(root==='type'&&i<steps.length){
  const kind=z.kind[current],payload=z.payloads[current]
  if(kind===7){
   const name=payload.binderName||'_'
   if(steps[i]==='domain')frame('domain','Input type · '+name)
   else if(payload.binderInfo==='default')frame('forall','∀ '+name)
   advance()
   continue
  }
  if(kind===8||kind===10){
   if(kind===8)frame('let','let '+payload.declName+' · '+steps[i])
   advance()
   continue
  }
  let fn=current,arity=0
  while(z.kind[fn]===5){
   const next=z.children[fn][0]
   if(next>=fn)throw Error('Expected a bottom-up packet')
   fn=next
   arity++
  }
  const head=z.kind[fn]===4?z.payloads[fn].name:null
  const arg=steps[i]==='arg'
  if((head==='And.left'||head==='And.right')&&arity===3&&arg){
   frame('projection',head==='And.left'?'Take left conjunct':'Take right conjunct')
  }else if(head&&arity&&arity===steps.length-i&&steps.slice(i).every(s=>s==='fn')){
   frame('application',arity===1?'Applied to one argument':'Applied to '+arity+' arguments')
   break
  }else if(head==='Not'&&arity===1&&arg){
   frame('not','¬ Negated')
  }else if(head==='Exists'&&arity===2&&arg&&steps[i+1]==='body'&&z.kind[z.children[current][1]]===6){
   frame('exists','∃ '+z.payloads[z.children[current][1]].binderName)
   advance(2)
   continue
  }else if(['And','Or','Iff'].includes(head)&&arity===2&&(arg||steps[i]==='fn'&&steps[i+1]==='arg')){
   frame(head.toLowerCase(),{And:'∧',Or:'∨',Iff:'↔'}[head]+(arg?' Right':' Left'))
   advance(arg?1:2)
   continue
  }else{
   frame('opaque','Further structure unclassified')
   break
  }
  advance()
 }
 return {node,route,frames}
}

// Match tracing.instrument before assigning names to compiled positions.
// Packet comparisons cannot authenticate an archive or replace Lean replay.
function markedSource(source,spans){
 if(source.includes('atlasMark')||!spans.length)throw Error('Missing trace evidence')
 const edits=spans.map((span,i)=>{
  if(!span.trim()||source.split(span).length!==2)throw Error('Missing source fragment')
  const end=source.indexOf(span)+span.length
  const term=span.replace(/^[\p{L}\p{N}_]+\s*:\s+(?!=)/u,'')
  return {start:end-term.length,end,text:'(atlasMark'+i+' ('+term+'))'}
 })
 let last=source.length
 for(const {start,end,text} of edits.sort((a,b)=>b.start-a.start)){
  if(end>last)throw Error('Overlapping source fragments')
  source=source.slice(0,start)+text+source.slice(end)
  last=start
 }
 let end=0,offset=0
 for(const line of source.split(/(?<=\n)/)){
  offset+=line.length
  const text=line.split('--',1)[0].trim()
  if(!text)continue
  if(!/^import[ \t]+[A-Za-z_][A-Za-z_0-9]*$/.test(text))break
  end=offset
 }
 const markers=spans.map((_,i)=>'abbrev atlasMark'+i+' {α : Sort u} (x : α) : α := x\n').join('')
 return source.slice(0,end)+markers+source.slice(end)
}

// Recover all positions of archived markers without expanding shared subtrees.
export function markerPositions(z){
 const positions=new Map()
 if(!z.trace)return positions
 const {packet:marked,spans}=z.trace
 if(marked.name!==z.name||marked.lean!==markedSource(z.lean,spans))throw Error('Instrumented source mismatch')
 const labels=new Map(spans.map((span,i)=>['atlasMark'+i,span]))
 const memo=new Map()
 function payload(p,n){
  const data=p.payloads[n]
  if((p.kind[n]===6||p.kind[n]===7)&&data.binderName.includes('._hygCtx._hyg.')){
   return {...data,binderName:data.binderName.slice(0,data.binderName.lastIndexOf('.')),binderNameParts:data.binderNameParts.slice(0,-1)}
  }
  return data
 }
 function compare(a,b){
  const key=a+','+b
  if(memo.has(key))return memo.get(key)
  const hits=[]
  const [fn,arg]=marked.children[b]
  const head=marked.kind[b]===5&&marked.kind[fn]===5?marked.children[fn][0]:null
  const span=head!==null&&marked.kind[head]===4?labels.get(marked.payloads[head].name):null
  if(span){
   hits.push({span,suffix:''},...compare(a,arg))
  }else{
   const kind=z.kind[a]
   if(kind!==marked.kind[b]||JSON.stringify(payload(z,a))!==JSON.stringify(payload(marked,b)))throw Error('Trace mismatch')
   if(z.children[a].length!==ports[kind].length||marked.children[b].length!==ports[kind].length)throw Error('Wrong constructor shape')
   ports[kind].forEach((port,j)=>{
    for(const hit of compare(z.children[a][j],marked.children[b][j])){
     if(hits.length>=10000)throw Error('Too many trace paths')
     hits.push({span:hit.span,suffix:'/'+port+hit.suffix})
    }
   })
  }
  memo.set(key,hits)
  return hits
 }
 const groups=new Map(spans.map(span=>[span,[]]))
 for(const root of ['type','value']){
  for(const {span,suffix} of compare(z[root],marked[root])){
   const route=root+suffix
   const routes=groups.get(span)
   if(positions.has(route))throw Error('Ambiguous marker')
   routes.push(route)
   positions.set(route,{span,routes})
  }
 }
 for(const routes of groups.values())if(!routes.length)throw Error('Missing source fragment')
 return positions
}

function showContext(host,z,route,positions,back){
 const hit=positions?.get(route)
 const frames=route.startsWith('type/')?logicalContext(z,route).frames:[]
 if(!hit&&!frames.length&&!back&&positions)return
 const panel=document.createElement('div')
 panel.className='guideLinks logicalContext'
 function text(tag,value){
  const item=document.createElement(tag)
  item.textContent=value
  panel.append(item)
  return item
 }
 function jump(label,path,kind){
  const button=text('button',label)
  button.dataset.route=path
  button.dataset.kind=kind
  panel.append(' ')
 }
 if(back)jump('← Return to selected fragment',back,'return')
 if(!positions)text('p','Source positions unavailable. Check the archived trace.')
 if(hit){
  text('b','Archived Lean fragment')
  text('code',hit.span)
  if(hit.routes.length>1){
   text('p','Same fragment at other positions')
   const counts={type:0,value:0}
   for(const path of hit.routes){
    const root=path.split('/')[0]
    const ordinal=++counts[root]
    if(path!==route)jump((root==='type'?'Statement ':'Proof ')+ordinal,path,'fragment')
   }
  }
 }
 if(frames.length){
  const direct=frames.at(-1)
  if(direct.kind==='not'&&direct.route+'/arg'===route)text('p','A negation (¬) directly encloses this expression.')
  text('p','Enclosing expressions · outermost first')
  for(const item of frames)jump(item.label,item.route,item.kind)
 }
 host.append(panel)
}

export function finder(root,z,t,path,navigate,annotate,positions=[]){
 root.innerHTML='<form class="lookup"><input aria-label="Constant in this proof" type="search" placeholder="Find a constant in this proof" required><button>Search</button></form>'+
  '<div class="results" role="status"></div><div class="context"></div><div class="termTree"></div><details class="proofFlow" open></details>'
 const calls=kernelCalls(t,z)
 const form=root.querySelector('form'),query=form.querySelector('input')
 const results=root.querySelector('.results'),context=root.querySelector('.context')
 const tree=root.querySelector('.termTree')
 const inputs=readerInputs(z,t.sha)
 const flow=root.querySelector(".proofFlow")
 const updateFlow=proofFlow(flow,z,inputs,visit)
 const selectExplanation=explanationList(context,positions)
 const compare=compareOccurrences(z,visit)
 const bindings=bindingPanel(z)
 let markers,selectedFragment
 try{markers=markerPositions(z)}catch{markers=null}
 function inspect(route){
  const {node}=follow(z,route)
  updateFlow(route)
  selectExplanation(route)
  tree.innerHTML=geometry(z,t,route)
  context.replaceChildren()
  tree.querySelector('.switch button:last-child').textContent='Archived reference'
  const label=document.createElement('p')
  label.textContent=route===t.path?'Archived reference':route.startsWith('type')?'Statement · selected position':'Proof · selected position'
  context.append(label)
  if(markers?.has(route))selectedFragment=route
  showContext(context,z,route,markers,selectedFragment!==route?selectedFragment:null)
  const info=application(z,route)
  if(info){
   const arg=route.replace(/(\/fn)+$/,'')+'/arg'
   context.insertAdjacentHTML('beforeend','<button data-route="'+arg+'">'+e(info)+' →</button>')
  }
  if(ports[z.kind[node]].includes('body')){
   const b=document.createElement('button')
   b.dataset.binderSearch=route
   b.textContent='Find uses of '+(z.payloads[node].binderName||z.payloads[node].declName||'this binder')
   b.onclick=()=>{
    query.value=''
    filter={binder:route}
    search(binderUses(z,route),'References in this body, including nested types')
   }
   context.append(b)
  }
  compare(context,route,node)
  bindings(context,route,node)
  context.insertAdjacentHTML('beforeend',inputContext(z,inputs.rows,route,inputs.result))
  describeCall(context,calls,route)
  annotate?.(context,route)
 }
 let matchPath
 function visit(route){
  inspect(route)
  const paused=results.querySelector('small')
  if(paused)paused.hidden=route===matchPath
  navigate(route)
  remember()
 }
 let filter
 function remember(){
  if(!filter)return
  history.replaceState({...history.state,proofSearch:{...filter,sha:t.sha}},'')
 }
 function search(hits,title,rank=1,restore=false){
  results.textContent=title
  if(!hits.total){results.textContent+=' · No matches';remember();return}
  results.insertAdjacentHTML('beforeend','<form><button type="button" aria-label="Previous occurrence">←</button><input type="number" aria-label="Occurrence number" min="1" required><span></span><button>Go</button><button type="button" aria-label="Next occurrence">→</button></form><small hidden>Viewing a different position. Go opens the numbered search match.</small>')
  const controls=results.querySelector('form')
  const [prev,input,count,,next]=controls.children
  input.max=hits.total
  count.textContent='of '+hits.total.toLocaleString('en-US')
  function show(n,quiet=false){
   filter.rank=n
   input.value=n
   prev.disabled=n===1
   next.disabled=n===hits.total
   prev.onclick=()=>show(n-1)
   next.onclick=()=>show(n+1)
   matchPath=hits.at(n)
   if(!quiet)visit(matchPath)
   else results.querySelector('small').hidden=path===matchPath
  }
  controls.onsubmit=event=>{event.preventDefault();show(input.valueAsNumber)}
  show(rank<=hits.total?rank:1,restore)
 }
 function constantSearch(state,restore=false){
  filter=state
  const {q,base='value',name='',rank=1}=state
  query.value=q
  const groups=constantGroups(z,q,base)
  search(occurrences(z,q,base,name),'Proof matches for “'+q+'”',rank,restore)
  function pick(label,options,value,change){
   const select=document.createElement('select')
   select.setAttribute('aria-label',label)
   for(const [text,key] of options)select.add(new Option(text,key))
   select.value=value
   select.onchange=()=>change(select.value)
   results.prepend(select)
  }
  if(groups.length>1||name)pick('Constant name',[
   ['All '+groups.length+' names',''],...groups.map(([key,n])=>[key+' · '+n.toLocaleString('en-US'),key])
  ],name,v=>constantSearch({q,base,name:v}))
  const {steps,route}=outlineSteps(z)
  if(steps.length)pick('Argument region',[
   ['Whole proof','value'],...steps.map((s,i)=>[(i+1)+' · '+s.name,s.route]),['Remaining term',route]
  ],base,v=>constantSearch({q,base:v}))
 }
 form.onsubmit=event=>{
  event.preventDefault()
  const q=query.value.trim()
  if(!q){results.textContent='Enter part of a Lean constant name';return}
  constantSearch({q})
 }
 root.onclick=event=>{
  const button=event.target.closest('[data-route]')
  if(!button)return
  event.stopPropagation()
  const fromFlow=flow.contains(button),role=button.querySelector('small')?.textContent
  visit(button.dataset.route)
  if(fromFlow){
   const marked=[...flow.querySelectorAll('[aria-current]')]
   const selected=marked.find(b=>b.querySelector('small').textContent===role)||marked[0]
   const back=document.createElement('button')
   back.type='button'
   back.className='exactTerm'
   back.textContent='Exact term ↑'
   back.onclick=()=>{
    context.scrollIntoView({block:'nearest'})
    tree.querySelector('.active')?.focus({preventScroll:true})
   }
   selected?.after(back)
   back.scrollIntoView({block:'nearest'})
   selected?.focus({preventScroll:true})
   selected?.scrollIntoView({block:'nearest'})
   return
  }
  context.scrollIntoView({block:'nearest'})
  const active=tree.querySelector('.active')
  if(context.querySelector('.crossingContext'))active?.scrollIntoView({block:'nearest'})
  active?.focus({preventScroll:true})
 }
 const saved=history.state?.proofSearch
 if(history.state?.tracePrev){
  const back=document.createElement('button')
  back.className='tracePrevious'
  back.textContent='← Previous position'
  back.onclick=()=>history.back()
  root.prepend(back)
 }
 try{inspect(path)}catch(error){
  context.textContent='Unable to open this position. '+error.message
  tree.innerHTML='<button data-route="'+t.path+'">Return to archived reference</button>'
 }
 if(saved?.sha===t.sha){
  if(saved.q)constantSearch(saved,true)
  else if(saved.binder){
   filter=saved
   search(binderUses(z,saved.binder),'Uses of the selected binder',saved.rank,true)
  }
 }
}
