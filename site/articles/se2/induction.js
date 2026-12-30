import {geometry} from './term.js'
const $=id=>document.getElementById(id)
const main=document.querySelector('main')
const sha='a3ad68d67a41fac626a96b4b2fe72c00b41a504eac6f76aaa1766df901ab51be'
const labels=['Claim family','Base case','Successor step','Original input','Induction hypothesis','Whole application','Induction operator']
const answers=[
 'The second argument is unknown. Neither rule can start the calculation for 0 + n.',
 'Yes. The second argument is zero, so the first rule applies for every n.',
 'Try checking the second argument in each expression. Only n + 0 has a known second argument.'
]
for(const [i,b] of [...$('choices').children].entries())b.onclick=()=>{
 for(const btn of $('choices').children)btn.setAttribute('aria-pressed',String(btn===b))
 $('residual').textContent=answers[i]
}
function setView(group,field,name){
 main.dataset[field]=name
 for(const b of $(group).children){
  const on=b.dataset[field]===name
  b.setAttribute('aria-pressed',String(on))
  b.classList.toggle('active',on)
 }
}
function setup(packets){
 let side=0,port=4
 const anchors=[...document.querySelectorAll('[data-case]')]
 let origin=anchors[0]
 labels.forEach((s,i)=>$('pick').add(new Option(s,i)))
 function select(which,part){
  side=which
  port=part
  origin=anchors.find(b=>+b.dataset.case===side&&+b.dataset.port===port)||
   anchors[side]
  const z=packets[side],paths=z.uses[port],source=z.paths[port]
  const messages=[
   'The motive takes a fresh n and returns a proposition. Its n is local to this family.',
   'At zero both statements reduce to the same equality.',
   'The first binder introduces the predecessor. Its references include implicit arguments and the type of the next binder.',
   'This is the only reference to the outer n in the proof body.',
   side?'The step takes the hypothesis but never refers to it. Its body closes by reflexivity.':'The step uses the hypothesis once as the equality argument to congrArg. The arrow leads to its binder.',
   'The four arguments are the family, the base proof, the step and the original input. Only the last one refers to the outer binder.',
   'Both terms use Nat.rec at universe zero because the family produces propositions.'
  ]
  $('name').textContent=side?'n + 0 = n':'0 + n = n'
  $('swap').textContent=side?'Compare 0 + n':'Compare n + 0'
  $('pick').value=String(port)
  $('premise').textContent=z.domains[port]??[side?'n + 0 = n':'0 + n = n',z.result,'Nat.rec.{0}'][port-4]
  $('position').textContent=messages[port]
  $('edition').textContent=z.name+' · SHA-256 '+sha
  function inspect(path){
   $('tree').innerHTML=geometry(z,{path:source},path)
   for(const btn of $('tree').querySelectorAll('[data-route]'))btn.onclick=()=>inspect(btn.dataset.route)
  }
  $('uses').replaceChildren()
  for(const [i,path] of paths.entries()){
   const b=document.createElement('button')
   b.textContent=paths.length===1?'Show use':'Use '+(i+1)
   b.onclick=()=>inspect(path)
   $('uses').append(b)
  }
  inspect(port===4&&paths.length?paths[0]:source)
  $('evidence').scrollTop=0
  $('content').scrollTop=0
  for(const b of anchors)b.classList.toggle('chosen',b===origin)
 }
 for(const b of anchors)b.onclick=()=>{
  setView('modes','mode','lean')
  select(+b.dataset.case,+b.dataset.port)
  setView('panels','panel','evidence')
  if(matchMedia('(max-width:960px)').matches)$('back').focus({preventScroll:true})
  else origin.scrollIntoView({block:'nearest'})
 }
 $('pick').onchange=()=>select(side,+$('pick').value)
 $('swap').onclick=()=>{
  select(1-side,port)
  if(!matchMedia('(max-width:960px)').matches)origin.scrollIntoView({block:'nearest'})
 }
 $('back').onclick=()=>{
  setView('panels','panel','article')
  origin.scrollIntoView({block:'center'})
  origin.focus({preventScroll:true})
 }
 for(const b of $('panels').children)b.onclick=()=>setView('panels','panel',b.dataset.panel)
 for(const b of $('modes').children)b.onclick=()=>{
  setView('modes','mode',b.dataset.mode)
  setView('panels','panel','article')
 }
 setView('modes','mode','article')
 setView('panels','panel','article')
 select(side,port)
}
try{
 const bytes=await (await fetch('induction.json')).arrayBuffer()
 const digest=await crypto.subtle.digest('SHA-256',bytes)
 if(Array.from(new Uint8Array(digest),x=>x.toString(16).padStart(2,'0')).join('')!==sha)
  throw Error('Different proof edition')
 setup(JSON.parse(new TextDecoder().decode(bytes)))
}catch(err){
 $('issue').textContent='Evidence unavailable · '+err.message
 $('modes').textContent='Article only'
 for(const b of document.querySelectorAll('[data-case]'))b.disabled=true
}
