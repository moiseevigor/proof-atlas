import {makeIndex,packetHash,sourceHash} from './midpoint-index.mjs'
import {geometry,follow,escape as e} from './term.js'
import {pyramid} from './graph.js'
const $=id=>document.getElementById(id)
const main=document.querySelector('main'), mobile=matchMedia('(max-width:960px)')
const fmt=n=>n.toLocaleString('en-US')
function panel(name){
 main.dataset.panel=name
 for(const x of $('panels').children)x.setAttribute('aria-pressed',String(x.dataset.panel===name))
}
function mode(name){
 main.dataset.mode=name
 panel('article')
 for(const x of $('modes').children){
  x.classList.toggle('active',x.dataset.mode===name)
  x.setAttribute('aria-pressed',String(x.dataset.mode===name))
 }
}
async function verified(data,hash){
 const digest=await crypto.subtle.digest('SHA-256',data)
 if(Array.from(new Uint8Array(digest),x=>x.toString(16).padStart(2,'0')).join('')!==hash)
  throw Error('Different evidence edition')
 return JSON.parse(new TextDecoder().decode(data))
}
let drop=9
function article(report){
 const sequence=[{name:'Start',terms:report.terms},...report.stages]
 for(const {name,terms} of sequence){
  const line=document.createElement('div')
  const bar=document.createElement('progress')
  bar.max=Math.max(...sequence.map(x=>x.terms));bar.value=terms
  const label=name==='Start'?name:name.slice(1)+'²'
  bar.setAttribute('aria-label',label)
  line.append(label,bar,String(terms))
  $('bars').append(line)
 }
 function example(name){
  drop=9+report.stages.findIndex(x=>x.name===name)
  const {point,residual}=report.examples[name]
  for(const x of $('choices').children)x.setAttribute('aria-pressed',String(x.dataset.drop===name))
  const values=[...'cdCD'].map(x=>x+' = '+point[report.variables.indexOf(x)])
  $('residual').textContent=values.join(', ')+'. The other three equations hold. The left side equals '+String(residual).replace('-','−')+' instead of zero.'
 }
 for(const x of $('choices').children)x.onclick=()=>example(x.dataset.drop)
 example('hd')
}
function setup(z){
 if(z.source.moduleSha256!==sourceHash||z.declaration.name!=='JacobiConcrete.AmplitudeChart.midpoint_polynomial')
  throw Error('Wrong module')
 const {binders,locate,region}=makeIndex(z)
 const data={...z,type:z.roots[0],value:z.roots[1]}
 $('hash').textContent=z.declaration.name+'\nPacket SHA-256 '+packetHash+'\nModule SHA-256 '+sourceHash
 const end='value'+'/body'.repeat(13)
 const target=end+'/fn/arg'
 const expanded=end+'/arg'
 const head=route=>{
  let {node}=follow(data,route)
  while(z.kind[node]===5)node=z.children[node][0]
  return z.payloads[node].name
 }
 if(head(end)!=='id'||head(target)!=='Eq'||head(expanded)!=='Mathlib.Tactic.LinearCombination.eq_of_eq')
  throw Error('Unexpected final step')
 const returns=[]
 function summary(route){
  const {side,ordinal,size,eligible,uses}=region(route)
  const equations=uses.filter(u=>u.slot>=9).length
  const label=(side==='type'?'Statement':'Proof')+' · position '+fmt(ordinal)+' · '+fmt(size)+' occurrences'
  if(!eligible)return '<p class="branchInfo">'+label+'. Outside the indexed proof body.</p>'
  if(!uses.length)return '<p class="branchInfo">'+label+'. No uses of the initial inputs here.</p>'
  const row=({slot,first,last})=>{
   const jump=rank=>'<button data-use="'+slot+','+rank+'" aria-label="Inspect '+e(binders[slot].name)+' use '+rank+'">'+fmt(rank)+'</button>'
   const label=slot<9?binders[slot].name:binders[slot].name+' · '+$('equations').querySelector('[data-slot="'+slot+'"]').textContent
   return '<div><b>'+e(label)+'</b><span>'+jump(first)+(last>first?' … '+jump(last):'')+'</span></div>'
  }
  return '<details class="branchInfo"><summary>'+label+' · '+equations+' of 4 equations</summary>'+
   '<p>Choose the first or last use inside this branch. Numbers count from the start of the proof after the initial introductions. A use alone cannot show necessity.</p>'+
   [...uses.filter(u=>u.slot>=9),...uses.filter(u=>u.slot<9)].map(row).join('')+'</details>'
 }
 function jumps(pane,route,restore){
  for(const button of pane.querySelectorAll('[data-use]'))button.onclick=()=>{
   const [slot,rank]=button.dataset.use.split(',').map(Number)
   const hit=locate(slot,rank)
   const found=hit.path.split('.').slice(1).join('/')
   if(found!==route&&!found.startsWith(route+'/'))throw Error('Use outside the selected branch')
   returns.push({selected,rank:currentRank,anchor,route,button:button.dataset.use,
    restore,mode:main.dataset.mode,top:$('evidence').scrollTop})
   open(slot,rank,null,true)
   $('returnBranch').focus({preventScroll:true})
  }
 }
 for(const [id,path] of [['named',target],['expanded',expanded]]){
  const button=$(id)
  button.disabled=false
  button.onclick=()=>{
   const pane=$('bridgeTree')
   const visit=route=>{
    pane.innerHTML='<button data-close>← Return to explanation</button><code>'+e(route)+'</code>'+summary(route)+geometry(data,{path},route)
    jumps(pane,route,()=>visit(route))
    pane.querySelector('[data-close]').onclick=()=>{pane.replaceChildren();button.focus()}
    for(const node of pane.querySelectorAll('[data-route]'))node.onclick=()=>visit(node.dataset.route)
    pane.querySelector('[data-close]').focus()
   }
   visit(path)
  }
 }
 let selected=9,use,anchor,currentRank
 const terms=binders.map(b=>({title:b.name+' · '+fmt(b.count)+' uses',links:{value:{}}}))
 const book={label:'Midpoint identity',claims:binders.map((b,i)=>({title:b.name,number:i+1,ids:[i]}))}
 const groups=[[0,'Real numbers'],[9,'Equations']]
 const map=pyramid($('graph'),node=>{
  $('space').classList.remove('large')
  select(node.claim,1)
  back()
 })
 function back(){
  panel('article')
  anchor.scrollIntoView({block:'center'})
  anchor.focus({preventScroll:true})
 }
 function inspect(path){
  $('tree').innerHTML=summary(path)+geometry(data,{path:use},path)
  if(path===use)$('tree').querySelector('[data-use]').disabled=true
  jumps($('tree'),path)
  for(const x of $('tree').querySelectorAll('[data-route]'))x.onclick=()=>inspect(x.dataset.route)
 }
 function select(i,rank,origin,nested=false){
  if(!nested)returns.length=0
  $('returnBranch').hidden=!returns.length
  currentRank=rank
  const b=binders[i], hit=locate(i,rank)
  selected=i
  anchor=origin||$('reader').querySelector('[data-slot="'+i+'"]')
  $('premise').textContent=i<9?'':document.querySelector('#equations [data-slot="'+i+'"]').textContent
  $('pick').value=String(i)
  $('rank').value=rank
  $('rank').max=b.count
  $('total').textContent='of '+fmt(b.count)
  $('name').textContent=b.name+' · '+(i<9?'real parameter':'equation')
  $('position').textContent='Selected use · proof position '+fmt(hit.ordinal)+' of '+fmt(+z.expanded[data.value])+'. This use points back to '+b.name+'.'
  $('route').textContent=hit.path
  use=hit.path.split('.').slice(1).join('/')
  for(const x of document.querySelectorAll('[data-slot]'))x.classList.toggle('chosen',+x.dataset.slot===i)
  inspect(use)
  map({...book,layerNames:['Identity',i<9?'Numbers':'Equations',b.name,fmt(b.count)+(b.count===1?' use':' uses')]},groups,terms,i,i)
  $('evidence').scrollTop=0
 }
 $('returnBranch').onclick=()=>{
  const prior=returns.pop()
  if(!prior)return
  mode(prior.mode)
  select(prior.selected,prior.rank,prior.anchor,true)
  const pane=prior.restore?$('bridgeTree'):$('tree')
  if(prior.restore){
   $('bridge').open=true
   prior.restore()
  }else{
   panel('evidence')
   inspect(prior.route)
  }
  const link=pane.querySelector('[data-use="'+prior.button+'"]')
  if(!link)return
  link.closest('details').open=true
  if(!prior.restore)$('evidence').scrollTop=prior.top
  link.focus({preventScroll:true})
  link.scrollIntoView({block:'nearest'})
 }
 function open(i,rank,el,nested=false){
  if(main.dataset.mode==='article'){
   mode('lean')
   el?.scrollIntoView({block:'center'})
  }
  select(i,rank,el,nested)
  if(mobile.matches)panel('evidence')
 }
 $('variables').replaceChildren()
 for(const [i,b] of binders.entries()){
  $('pick').add(new Option(b.name+' · '+fmt(b.count),i))
  const item=document.createElement('button')
  item.className='item'
  item.dataset.slot=i
  item.textContent=b.name+' · '+fmt(b.count)+(b.count===1?' use':' uses')
  item.onclick=()=>{select(i,1);back()}
  $('outline').append(item)
  if(i>=9)continue
  const v=document.createElement('button')
  v.dataset.slot=i
  v.textContent=b.name
  if(i)$('variables').append(', ')
  $('variables').append(v)
 }
 for(const el of $('reader').querySelectorAll('[data-slot]'))el.onclick=()=>open(+el.dataset.slot,1,el)
 $('many').onclick=()=>open(1,binders[1].count,$('many'))
 $('inspectUse').onclick=()=>open(drop,1,$('inspectUse'))
 $('choices').addEventListener('click',ev=>{
  if(ev.target.closest('[data-drop]')&&main.dataset.mode!=='article')select(drop,1,$('inspectUse'))
 })
 $('pick').onchange=()=>select(+$('pick').value,1)
 $('findUse').onsubmit=ev=>{ev.preventDefault();select(selected,+$('rank').value)}
 $('back').onclick=back
 $('binder').onclick=()=>inspect('value'+'/body'.repeat(selected))
 for(const button of $('panels').children)button.onclick=()=>panel(button.dataset.panel)
 for(const button of $('modes').children)button.onclick=()=>mode(button.dataset.mode)
 mode('article')
 select(9,1)
 if(location.hash==='#bridge'){
  $('bridge').open=true
  $('bridge').scrollIntoView({block:'start'})
 }
}
try{
 article(await verified(await (await fetch('midpoint-math.json')).arrayBuffer(),'9859e946bcb7839dfba354fd86b85cfecc5a4c8e20feed16c8738821882b0646'))
 const response=await fetch('midpoint.gz')
 const data=await new Response(response.body.pipeThrough(new DecompressionStream('gzip'))).arrayBuffer()
 setup(await verified(data,packetHash))
}catch(err){
 $('issue').textContent='Evidence unavailable · '+err.message
 $('modes').textContent='Article only'
 for(const x of document.querySelectorAll('[data-slot],#many,#inspectUse'))x.disabled=true
}
