import {checkStepIdentity,stepGuides} from './step-reviews.js'
import {loadGuideIndex} from './guide-search.js'
import {compareReviews,key} from './review-comparison.js'
import {fetchPacket,follow,geometry} from './term.js'

const project=new URLSearchParams(location.search).get('project')
let moveHash
const grid=project==='heilbronn'
const files=[...document.querySelectorAll('input')]
const progress=document.getElementById('progress'),report=document.getElementById('report')
const captions={different:'Different verdicts',mixed:'Mixed within a file',same:'Same verdict',one:'One file only'}
let targets,packets,revision=0
function add(parent,tag,text,style){
 const el=document.createElement(tag)
 el.textContent=text
 if(style)el.className=style
 parent.append(el)
 return el
}

async function inspect(tree,target){
 tree.textContent='Checking this occurrence…'
 try{
  let z
  if(grid){
   z=packets.get(target)
   if(z.name!==target.declaration||follow(z,target.path).node!==target.node)throw Error()
  }else{
   const id=target.scope==='Bundle'?(target.guide==='roots'?'first-roots':'extrema'):
    target.guide==='continuity'&&target.declaration==='JacobiConcrete.FirstRoot.continuous_scaled'?'continuous-scaled':packets.get(target.sha)
   if(id===undefined)throw Error()
   const data=await fetchPacket(id,target.sha)
   z=target.scope==='Bundle'?data[target.declaration]:data
   if(z.name!==target.declaration)throw Error()
   const {node,scope}=follow(z,target.path),payload=z.payloads[node]
   if(stepGuides.some(s=>s.guide===target.guide)){
    if(!checkStepIdentity(z,target))throw Error()
   }else if(z.kind[node]===0){
    const binder=scope[payload.index]
    if(binder.path!==(target.binder||'value'+'/body'.repeat(10))||
       z.payloads[binder.node].binderName!==target.reference)throw Error()
   }else if(z.kind[node]!==4||payload.name!==target.reference)throw Error()
  }
  tree.replaceChildren()
  const status=grid&&target.guide==='move'?'Local four-point proof · compiled occurrence matched.':
   grid&&target.edition==='Control'?'Synthetic definition · This comparison uses zero.':
   grid&&target.guide==='witness'&&target.edition==='Challenge'?'Admitted proof · This occurrence uses sorryAx.':
   'Archived packet and occurrence matched.'
  add(tree,'p',status+' The mathematical interpretation requires review.')
  const viewer=add(tree,'div','')
  function show(path){viewer.innerHTML=geometry(z,target,path)}
  viewer.onclick=event=>{
   const button=event.target.closest('button[data-route]')
   if(!button)return
   show(button.dataset.route)
   viewer.querySelector('.active').focus()
  }
  show(target.path)
 }catch{
  tree.textContent='Occurrence unavailable or changed. The displayed notes refer to the indexed edition only.'
 }
}

function example(){
 if(files.some(input=>input.files.length))return
 ++revision
 report.replaceChildren()
 const file=(reviewer,notes)=>({schema:grid?'atlas-heilbronn-position-v1':'atlas-se2-position-v1',reviews:notes.map(([position,status,reason])=>({
  id:crypto.randomUUID(),date:new Date().toISOString(),target:targets.get((grid?'threshold/':'clock/')+position),reviewer,status,reason
 }))})
 const a=file('Example A',grid?[
  ['Solution','Supports this step','The comparison uses the threshold parameter t.'],
  ['Control','Supports this step','The synthetic definition tests against zero.']
 ]:[
  [2,'Supports this step','The two clocks are continuous on the closed interval. A positive gap derivative in the interior suffices for strict increase.'],
  [3,'Supports this step','At the left endpoint the clocks agree by hypothesis. This makes the initial difference zero.']
 ])
 const b=file('Example B',grid?[
  ['Solution','Supports this step','The right reference resolves to the threshold binder.'],
  ['Control','Disputed','I expected the parameter t because the statement still mentions 8.']
 ]:[
  [2,'Supports this step','The positive derivative is used only between the endpoints. The argument does not require differentiability at the fold.'],
  [3,'Partial support','The equality is assumed. The proof does not show that arbitrary endpoints of a sublevel component come from one pair with a shared starting time.']
 ])
 show(compareReviews(a,b,targets),true)
 report.querySelector('.comparison').open=true
}

function show({counts,repeated,groups},demo=false){
 const both=groups.length-counts.one
 progress.textContent=both+' of '+groups.length+' positions have notes in both files.'
 if(demo){
  add(report,'h2','Synthetic example · No human data')
  add(report,'p',grid?
   'Which definition uses the threshold parameter? Inspect the disputed position and compare it with the original solution.':
   'These invented reviews agree about the rate but judge the starting clock differently. Is the disagreement about the Lean inference or the range of cases it covers?')
 }
 if(repeated)add(report,'p','A reviewer label occurs in both files.','warning')
 add(report,'p','Each position counts once. Mixed means that both files cover it and at least one contains conflicting judgments. Matching verdicts establish neither reviewer independence nor mathematical correctness.')
 const select=add(report,'select','')
 select.setAttribute('aria-label','Filter by comparison')
 select.add(new Option('All reviewed positions · '+groups.length,'all'))
 for(const [k,v] of Object.entries(counts))select.add(new Option(captions[k]+' · '+v,k))
 const results=add(report,'div','')
 select.onchange=()=>{
  results.replaceChildren()
  for(const {target,notes,result} of groups){
   if(select.value!=='all'&&result!==select.value)continue
   const item=add(results,'details','','comparison')
   const heading=add(item,'summary','')
   add(heading,'span',captions[result]+' · ')
   add(heading,'b',target.label)
   add(item,'code',target.declaration+' → '+target.reference)
   add(item,'p',target.explanation)
   const source=add(item,'details','')
   add(source,'summary','Manuscript excerpt and indexed position')
   add(source,'pre',target.excerpt)
   add(source,'code',target.path)
   const cols=add(item,'div','','columns')
   for(const [i,rows] of notes.entries()){
    const column=add(cols,'section','')
    add(column,'h3',i?'File B':'File A')
    if(!rows.length)add(column,'p','No note at this position.')
    for(const r of rows){
     add(column,'b',r.status)
     add(column,'p',r.reason,'reason')
     add(column,'div',demo?r.reviewer:r.reviewer+' · '+r.date,'byline')
    }
   }
   if(grid&&target.guide==='move'){
    const link=add(item,'a','Open this move and its Lean position ↗')
    link.href='heilbronn.html#'+new URLSearchParams({move:target.position,packet:target.sha,guide:moveHash})
    link.target='_blank'
    link.rel='noopener'
   }
   const button=add(item,'button','Inspect this Lean occurrence')
   const tree=add(item,'div','','proofInspection')
   button.onclick=async()=>{
    button.disabled=true
    await inspect(tree,target)
    button.disabled=false
   }
  }
  if(!results.children.length)add(results,'p','No positions in this category.')
 }
 select.onchange()
}

async function update(){
 const version=++revision
 report.replaceChildren()
 const pair=files.map(input=>input.files[0])
 document.getElementById('example').disabled=pair.some(Boolean)
 if(!pair.every(Boolean)){
  progress.textContent='Choose both files to compare their notes.'
  return
 }
 progress.textContent='Checking both files against the guide index…'
 try{
  const [a,b]=await Promise.all(pair.map(async file=>JSON.parse(await file.text())))
  if(version===revision)show(compareReviews(a,b,targets))
 }catch(error){
  if(version!==revision)return
  report.replaceChildren()
  progress.textContent=error instanceof SyntaxError?'Invalid JSON. Choose two guide exports.':error.message
 }
}
try{
 if(grid){
  document.querySelector('.kicker').textContent='Heilbronn · Proof guides'
  const reader=document.querySelector('header a')
  reader.textContent='Sixteen points'
  reader.href='heilbronn.html'
  document.querySelector('article > p').textContent='Choose two Heilbronn exports from Proof guide reviews. Each position belongs to one edition. A matching path in another edition has its own judgments. Files stay on this page.'
  const {comparisonIndex}=await import('./heilbronn-evidence.js')
  packets=await comparisonIndex()
  if([...packets.keys()].some(target=>target.guide==='move'))moveHash=(await import('./move-terms.js')).indexHash
  targets=new Map([...packets.keys()].map(t=>[key(t),t]))
  if(targets.size!==packets.size)throw Error('Repeated review position')
 }else{
  const index=await loadGuideIndex()
  targets=new Map(index.map(t=>[key(t),t]))
  const terms=await (await fetch('atlas.json')).json()
  packets=new Map(terms.map((t,i)=>[t.sha,i]))
 }
 for(const input of files){input.disabled=false;input.onchange=update}
 document.getElementById('clear').onclick=()=>{
  for(const input of files)input.value=''
  update()
 }
 document.getElementById('example').onclick=example
 update()
 if(location.hash==='#example')example()
}catch{
 progress.textContent='Guide index unavailable or changed. Comparison disabled.'
}
