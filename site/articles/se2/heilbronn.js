import {attachInputs} from './heilbronn-inputs.js'
import {positionReview,reviewIndex,matchesPosition} from './position-reviews.js'
import {geometry,follow} from './term.js'
import {proofHash,definitionHash,schema,witnessPositions,thresholdPosition} from './heilbronn-evidence.js'
import {digest} from './clauses.js'

const $=id=>document.getElementById(id)
const reviews=new Map()
let openProof,openDefinition,moveGuide

function refreshIndex(){
 const list=$('reviewList')
 list.replaceChildren()
 reviewIndex(list,async record=>{
  const target=record.target
  const reopen=target.guide==='threshold'?openDefinition:openProof
  $('reviewIssue').textContent=''
  if(target.guide==='move'){
   $('reviewIssue').textContent='Checking the saved move…'
   const open=await moveGuide
   const current=await open?.(target)
   $('reviewIssue').textContent=revealReview($('moveReview'),target,current)?'':
    'This move could not be matched to the current proof, diagram and question.'
   return
  }
  if(!reopen||!reopen(target)){
   $('reviewIssue').textContent='This note could not be matched to the current edition and position.'
  }
 },schema,'heilbronn-guide-reviews.json')
}

// Retain unsaved notes when following a binder or changing editions.
function review(host,target){
 host.replaceChildren()
 if(!target)return
 const key=JSON.stringify(target)
 if(!reviews.has(key)){
  const box=document.createElement('div')
  const description=document.createElement('p')
  description.className='inspection'
  description.textContent=target.label
  box.append(description)
  positionReview(box,target,null,schema,refreshIndex)
  reviews.set(key,box)
 }
 host.append(reviews.get(key))
}
function revealReview(host,expected,target){
 if(!target||!matchesPosition(target,expected))return false
 const details=host.querySelector('.positionReview')
 details.open=true
 details.querySelector('summary').focus({preventScroll:true})
 details.scrollIntoView({block:'center'})
 return true
}

const feedback={
 equal:'The witness proves a(16) ≥ 8. Its smallest triangle gives an upper bound for this arrangement only. Another arrangement might do better.',
 exists:'Yes. Take n = 16. The same points work because a twice-area of at least 8 is also at least 7.',
 all:'The 14-point example reaches 6. That does not rule out a better example, and the 16-point example cannot settle every n.'
}
for(const button of $('questions').children)button.onclick=()=>{
 $('answer').textContent=feedback[button.dataset.answer]
}

function minima({points,n,minimum,triples,tight}){
 const best=[]
 let count=0
 if(points.length!==n||new Set(points.map(String)).size!==n||
   points.some(p=>p.some(x=>!Number.isInteger(x)||x<0||x>=n)))throw Error('grid')
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
  const [p,q,r]=[points[i],points[j],points[k]]
  const a=q[0]-p[0],b=q[1]-p[1],c=r[0]-p[0],d=r[1]-p[1]
  const value=Math.abs(a*d-b*c)
  count++
  if(value<minimum)throw Error('bound')
  if(value===minimum)best.push({vertices:[p,q,r],a,b,c,d})
 }
 if(count!==triples||best.length!==tight)throw Error('count')
 return best
}

function show(data){
 const sets=data.grids.map(minima)
 for(const grid of data.grids)$('size').add(new Option(grid.n+' × '+grid.n,grid.n))
 function draw(index){
  const i=$('size').selectedIndex
  const {points,n,minimum,triples}=data.grids[i]
  const best=sets[i],{vertices,a,b,c,d}=best[index]
  const xy=([x,y])=>x+','+(n-1-y)
  const grid=$('grid')
  grid.setAttribute('viewBox','-1 -1 '+(n+1)+' '+(n+1))
  grid.innerHTML=Array.from({length:n},(_,j)=>'<path d="M0 '+j+'H'+(n-1)+' M'+j+' 0V'+(n-1)+'" stroke="#d3dfdc" stroke-width=".04"/>').join('')+
   '<polygon points="'+vertices.map(xy).join(' ')+'" fill="#ffdf91" stroke="#a9541a" stroke-width=".12"/>'+
   points.map(point=>'<circle cx="'+point[0]+'" cy="'+(n-1-point[1])+'" r="'+(vertices.includes(point) ? .29 : .21)+'" fill="'+(vertices.includes(point)?'#913814':'#00675e')+'"/>').join('')
  $('minimum').textContent=triples+' triples checked. Smallest area = '+minimum/2+'.'
  $('triangle').innerHTML='<b>Minimum '+(index+1)+' of '+best.length+'</b><p>'+vertices.map(p=>'('+p.join(', ')+')').join(' · ')+'</p>'+
   '<p>|'+a*d+' − ('+b*c+')| = '+minimum+'<br>Area = '+minimum+' / 2 = '+minimum/2+'</p>'
  $('previous').onclick=()=>draw((index+best.length-1)%best.length)
  $('next').onclick=()=>draw((index+1)%best.length)
 }
 for(const {packet} of data.entries.slice(5))$('claim').add(new Option(packet.name.split('.').pop(),$('claim').length))
 function evidence(){
  const i=$('claim').selectedIndex,solution=$('edition').value==='5'
  const entry=data.entries[i+Number($('edition').value)]
  const {packet:z,path,module}=entry
  const {calls,targets,explanation}=witnessPositions(entry,i,$('witnessScope').textContent)
  const src=$('origin').href.replace('/tree/','/blob/')+'/'+module+'.lean#L'+
   (solution?[199,204,209,214,221]:[61,66,71,76,83])[i]
  $('status').classList.toggle('hole',!solution)
  $('status').textContent=(solution?'Solution · proof compiled':'Challenge · admitted with sorryAx')+' · '+data.reports[module].axioms[i]
  $('interpretation').textContent=explanation
  $('calls').replaceChildren()
  for(const [route,title] of calls){
   const button=document.createElement('button')
   button.textContent=title
   button.dataset.route=route
   button.onclick=()=>visit(route)
   $('calls').append(button)
  }
  function visit(route){
   const target=targets.get(route)
   review($('treeReview'),target)
   for(const button of $('calls').children){
    const active=button.dataset.route===route
    button.classList.toggle('chosen',active)
    button.setAttribute('aria-pressed',String(active))
   }
   $('tree').innerHTML='<a href="'+src+'" target="_blank" rel="noopener">Source in '+module+'.lean ↗</a>'+
    '<p>'+(calls.get(route)||'Exploring another position')+'</p>'+geometry(z,{path},route)
   return target
  }
  $('tree').onclick=event=>{
   const button=event.target.closest('button[data-route]')
   if(!button)return
   visit(button.dataset.route)
   $('tree').querySelector('.active').focus()
  }
  const inputs=$('lemmaInputs')
  inputs.replaceChildren()
  if(solution&&i<4)attachInputs(inputs,entry,visit)
  visit(path)
  return visit
 }
 $('size').value='16'
 $('size').onchange=()=>{
  draw(0)
  $('claim').selectedIndex=$('size').selectedIndex
  evidence()
 }
 function chooseClaim(){
  if($('claim').selectedIndex<4&&$('claim').selectedIndex!==$('size').selectedIndex){
   $('size').selectedIndex=$('claim').selectedIndex
   draw(0)
  }else if($('claim').selectedIndex===4&&$('size').value!=='16'){
   $('size').value='16'
   draw(0)
  }
  return evidence()
 }
 $('claim').onchange=chooseClaim
 $('edition').onchange=evidence
 openProof=target=>{
  if(!['Solution','Challenge'].includes(target.edition)||!Number.isInteger(target.claim)||target.claim<0||target.claim>4)return false
  $('edition').value=target.edition==='Solution'?'5':'0'
  $('claim').selectedIndex=target.claim
  const visit=chooseClaim()
  if(![...$('calls').children].some(b=>b.dataset.route===target.path))return false
  $('proofs').open=true
  return revealReview($('treeReview'),target,visit(target.path))
 }
 $('back').onclick=()=>{
  $('proofs').open=false
  $('size').focus({preventScroll:true})
  $('plot').scrollIntoView({block:'center'})
 }
 $('claim').selectedIndex=4
 draw(0)
 evidence()
 const link=new URLSearchParams(location.hash.slice(1))
 if(link.has('grid')){
  try{
   const i=data.grids.findIndex(grid=>String(grid.n)===link.get('grid'))
   const z=data.entries[i+5].packet
   const route=link.get('route')
   if(i<0||link.get('proof')!==proofHash||String(follow(z,route).node)!==link.get('node'))throw Error()
   $('edition').value='5'
   $('claim').selectedIndex=i
   chooseClaim()(route)
   $('proofs').open=true
   requestAnimationFrame(()=>$('tree').querySelector('.active').focus())
  }catch{
   const warning=document.createElement('p')
   warning.setAttribute('role','alert')
   warning.textContent='The linked grid proof position could not be matched.'
   $('plot').before(warning)
  }
 }
 $('loading').hidden=true
 $('plot').hidden=$('proofs').hidden=false
}
async function compareDefinitions(){
 const raw=await (await fetch('heilbronn-definitions.json')).text()
 if(await digest(raw)!==definitionHash)throw Error('definitions')
 const definitions=JSON.parse(raw),{grids}=definitions
 const tree=$('definitionTree')
 const select=$('definitionEdition')
 function inspect(){
  const z=grids[select.value]
  const target=thresholdPosition(definitions,select.value,$('diagonalScope').textContent)
  const route=target.path
  $('comparison').textContent=target.explanation
  function visit(position){
   review($('definitionTreeReview'),position===route?target:null)
   tree.innerHTML=geometry(z,{path:route},position)
  }
  tree.onclick=event=>{
   const button=event.target.closest('button[data-route]')
   if(!button)return
   visit(button.dataset.route)
   tree.querySelector('.active').focus()
  }
  visit(route)
  return target
 }
 openDefinition=expected=>{
  if(!Object.hasOwn(grids,expected.edition))return false
  select.value=expected.edition
  $('definitions').open=true
  $('explanation').hidden=false
  return revealReview($('definitionTreeReview'),expected,inspect())
 }
 select.onchange=inspect
 inspect()
 $('choices').onclick=event=>{
  const button=event.target.closest('button')
  if(!button)return
  $('explanation').hidden=false
  $('decision').textContent=button.value==='no'?'Correct. One collinear triple suffices.':'Look inside the definition. The statement alone hides which threshold is enforced.'
  for(const choice of $('choices').children)choice.setAttribute('aria-pressed',String(choice===button))
 }
 $('returnGrid').onclick=()=>{
  if($('size').value!=='16'){
   $('size').value='16'
   $('size').dispatchEvent(new Event('change'))
  }
  $('back').click()
 }
 $('definitions').hidden=false
 if(location.hash==='#definitions'){
  $('definitions').open=true
  $('definitions').scrollIntoView()
 }
}
try{
 const raw=await (await fetch('heilbronn.json')).text()
 if(await digest(raw)!==proofHash)throw Error('edition')
 const data=JSON.parse(raw)
 show(data)
 moveGuide=import('./grid-moves.js').then(m=>m.attachMoves(data.grids,review)).catch(()=>{$('moves').hidden=true})
 const requested=new URLSearchParams(location.hash.slice(1))
 if(requested.has('move')){
  const open=await moveGuide
  const current=await open?.({position:requested.get('move'),sha:requested.get('packet'),guideHash:requested.get('guide')},true)
  if(current){
   $('moveDeclaration').focus({preventScroll:true})
   $('moveInspector').scrollIntoView({block:'start'})
  }else{
   $('moves').open=true
   $('moveStatus').textContent='The linked move or proof edition could not be matched.'
   $('moves').scrollIntoView()
  }
 }
 await compareDefinitions().catch(()=>{$('definitionError').hidden=false})
}catch{
 $('loading').textContent='Evidence edition unavailable or inconsistent. Grid and Lean inspection disabled.'
}

refreshIndex()
