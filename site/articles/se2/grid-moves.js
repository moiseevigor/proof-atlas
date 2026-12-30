import {digest} from './clauses.js'

const $=id=>document.getElementById(id)
export const edition='e478e5b3cc3ff7fd41b31e9c9a12e4bb3db8e4649c31c7c2d366eaa861fe7bb3'
const coord=p=>'('+p.join(', ')+')'

function triangle(points){
 let score=Infinity,indices
 for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++)for(let k=j+1;k<points.length;k++){
  const [[x,y],[a,b],[c,d]]=[points[i],points[j],points[k]]
  const area=Math.abs((a-x)*(d-y)-(c-x)*(b-y))
  if(area<score){score=area;indices=[i,j,k]}
 }
 return {score,indices}
}

function evaluate(points,row){
 const n=points.length,empty=[]
 for(let x=0;x<n;x++)for(let y=0;y<n;y++)
  if(!points.some(p=>p[0]===x&&p[1]===y))empty.push([x,y])
 const counts=Array(row.minimum).fill(0)
 let best=-1,from,to
 // Only triples containing the replacement can fall below the old minimum.
 for(let i=0;i<n;i++){
  const kept=points.filter((_,k)=>k!==i)
  for(const [j,[x,y]] of empty.entries()){
   let least=Infinity
   for(let a=0;a<kept.length;a++)for(let b=0;b<a;b++){
    const u=kept[a],v=kept[b]
    least=Math.min(least,Math.abs((u[0]-x)*(v[1]-y)-(v[0]-x)*(u[1]-y)))
   }
   if(least>=row.minimum)throw Error('nondecreasing move')
   counts[least]++
   if(least>best){best=least;from=i;to=j}
  }
 }
 if(row.n!==n||triangle(points).score!==row.minimum||counts.some((c,i)=>c!==row.counts[i]))
  throw Error('different neighborhood')
 return {points,empty,from,to,best}
}

function figure(label,points,changed){
 const {score,indices}=triangle(points)
 const n=points.length,xy=([x,y])=>x+','+(n-1-y)
 const mark=changed===undefined?'':'<circle cx="'+points[changed][0]+'" cy="'+(n-1-points[changed][1])+'" r=".42" fill="none" stroke="#913814" stroke-width=".08"/>'
 const caption=label+' · '+score
 return '<figure><svg role="img" aria-label="'+caption+' twice-area" viewBox="-1 -1 '+(n+1)+' '+(n+1)+'">'+
  Array.from({length:n},(_,i)=>'<path d="M0 '+i+'H'+(n-1)+' M'+i+' 0V'+(n-1)+'" stroke="#d3dfdc" stroke-width=".04"/>').join('')+
  '<polygon points="'+indices.map(i=>xy(points[i])).join(' ')+'" fill="#ffdf91" stroke="#a9541a" stroke-width=".08"/>'+
  points.map(([x,y])=>'<circle cx="'+x+'" cy="'+(n-1-y)+'" r=".18" fill="#00675e"/>').join('')+
  mark+'</svg><figcaption>'+caption+'</figcaption></figure>'
}

function show(data,lines,grids,review){
 let updateExample=()=>{}
 const size=$('moveSize'),from=$('moveFrom'),to=$('moveTo')
 const sets=[data.tilted,...grids.map(g=>g.points)]
 const results=sets.map((p,i)=>evaluate(p,data.rows[i]))
 if(triangle(data.corners).score!==9)throw Error('control')
 size.replaceChildren(...sets.map((p,i)=>new Option(p.length+' × '+p.length,i)))
 function choose(){
  const index=size.selectedIndex
  const {points,empty,best,from:start,to:end}=results[index]
  const n=points.length
  $('moveTotal').textContent='All '+(n*empty.length).toLocaleString('en-US')+' moves lower the minimum twice-area. The best move reaches '+best+'. The shaded triangle in each grid attains its minimum.'
  $('moveScope').textContent=index===0?
   'Moving several points to form the four corners raises the minimum from 4 to 9. This refutes the proposed implication.':
   'These are integer calculations on the Solution points. They leave the global optimum open. The four-point Lean proof covers only the teaching example.'
  $('moveProof').hidden=index!==0
  $('moveFigures').classList.toggle('larger',n>16)
  from.replaceChildren(...points.map((p,i)=>new Option(coord(p),i)))
  to.replaceChildren(...empty.map((p,i)=>new Option(coord(p),i)))
  function draw(){
   const i=from.selectedIndex,moved=points.slice()
   moved[i]=empty[to.selectedIndex]
   const {indices,score}=triangle(moved)
   $('moveFigures').innerHTML=figure('Start',points,i)+figure('After move',moved,i)+
    (index===0?figure('Corners',data.corners):'')
   if(!index)updateExample(i,moved[i])
   $('moveDetail').textContent='The ring marks the move from '+coord(points[i])+' to '+coord(moved[i])+'. The triple '+indices.map(j=>coord(moved[j])).join(' · ')+' has twice-area '+score+'.'
  }
  from.onchange=to.onchange=draw
  function reset(){
   from.selectedIndex=start
   to.selectedIndex=end
   draw()
  }
  $('bestMove').onclick=reset
  reset()
 }
 size.onchange=choose
 choose()
 const steps=$('moveSteps')
 const excerpts={
  starting_score:['Starting score',26,29],every_move_loses:['All moves',31,34],
  better_grid:['Better grid',36,38],move:['Move definition',21,22]
 }
 function source(name){
  const [,start,end]=excerpts[name]
  for(const peer of steps.children)peer.setAttribute('aria-pressed',String(peer.dataset.name===name))
  $('moveCode').textContent=lines.slice(start-1,end).map((s,i)=>(start+i)+'  '+s).join('\n')
 }
 for(const [name,[label]] of Object.entries(excerpts)){
  const button=document.createElement('button')
  button.textContent=label
  button.dataset.name=name
  button.onclick=()=>{
   if($('moveInspector').hidden)source(name)
   else{
    $('moveDeclaration').value=name
    $('moveDeclaration').onchange()
   }
  }
  steps.append(button)
 }
 source('starting_score')
 const terms=$('moveTerms')
 let inspector
 async function loadTerms(){
  $('moveReply').textContent='Checking compiled positions…'
  $('moveQuiz').hidden=true
  try{
   const {inspectMoves}=await import('./move-terms.js')
   const controls=await inspectMoves(data,source,review)
   updateExample=controls.update
   if(size.selectedIndex===0)updateExample(from.selectedIndex,results[0].empty[to.selectedIndex])
   $('moveReply').textContent=''
   $('moveQuiz').hidden=false
   return controls
  }catch{
   $('moveReply').textContent='Compiled positions unavailable. Close and reopen to retry.'
   inspector=null
  }
 }
 terms.ontoggle=()=>{
  if(terms.open)inspector??=loadTerms()
 }
 return async (saved,link=false)=>{
  const controls=await (inspector??=loadTerms())
  return controls?.reopen(saved,(i,x,y)=>{
   size.selectedIndex=0
   choose()
   from.selectedIndex=i
   to.selectedIndex=results[0].empty.findIndex(([a,b])=>a===x&&b===y)
   from.onchange()
   $('moves').open=$('moveProof').open=terms.open=true
  },link)
 }
}

export function attachMoves(grids,review){
 const box=$('moves'),buttons=[...$('moveChoices').children]
 box.hidden=false
 if(location.hash==='#moves'){box.open=true;box.scrollIntoView()}
 const status=$('moveStatus')
 let ready
 async function load(){
  status.textContent='Checking every move…'
  for(const peer of buttons)peer.disabled=true
  try{
   const [raw,proof]=await Promise.all(['heilbronn-moves.json','lean/GridMove.lean'].map(url=>fetch(url).then(r=>r.text())))
   if(await digest(raw)!==edition)throw Error('edition')
   const data=JSON.parse(raw)
   if(await digest(proof)!==data.proof)throw Error('proof')
   const reopen=show(data,proof.split('\n'),grids,review)
   $('moveLab').hidden=false
   status.textContent=''
   return reopen
  }catch{
   status.textContent='Move check unavailable. Choose an answer to retry.'
   ready=null
  }finally{for(const peer of buttons)peer.disabled=false}
 }
 for(const button of buttons)button.onclick=async()=>{
  for(const peer of buttons)peer.setAttribute('aria-pressed',String(peer===button))
  if(!await (ready??=load()))return
  if($('moveSize').selectedIndex!==0){
   $('moveSize').selectedIndex=0
   $('moveSize').onchange()
  }
  status.textContent=button.value==='no'?'Correct. Compare the tilted square with the corners.':'A better grid can differ at several points. Try the four-point example.'
 }
 return async (saved,link=false)=>{
  const reopen=await (ready??=load())
  return reopen?.(saved,link)
 }
}
