const $=id=>document.getElementById(id)
const body=document.body, sections=[...document.querySelectorAll('section')]
const names=sections.map(s=>s.dataset.name)
const meaning=[
 'The function tests the remainder modulo two. The theorem uses only its even branch.',
 'The second argument counts the steps left. Each recursive call decreases it by one.',
 'Induction on k gives two obligations. Check zero, then prove the successor case assuming the result for k.',
 'With zero steps the two sides reduce to 1. Reflexivity closes the goal.',
 'Expand the power, then test parity. The even branch divides out the factor of two. Arithmetic rules out the odd branch.',
 'Unfold one step of the walk. Substitute the halving identity, then use the induction hypothesis.',
 'Both equalities hold by computation. This example checks two values of the walk from 12.',
 'Neither declaration settles the conjecture for every positive integer.'
]
const coverage=['Definition','Definition','Statement and induction','Proof','Proof','Proof','Computation','No Lean link']
const narrow=matchMedia('(max-width:780px)'),single=matchMedia('(max-width:1100px)')
let left='',right=false,marks=false,current=0,level=1,full=false,term=false,route='',timer
const pressed=(el,on)=>el.setAttribute('aria-pressed',String(on))
function reveal(){
 body.classList.add('show')
 clearTimeout(timer)
 timer=setTimeout(()=>body.classList.remove('show'),2500)
}
for(const edge of document.querySelectorAll('.edge'))edge.onpointerenter=reveal
$('tools').onpointerenter=()=>clearTimeout(timer)
$('tools').onpointerleave=()=>body.classList.remove('show')
$('menu').onclick=()=>{reveal();$('tools').querySelector('button').focus()}
document.addEventListener('keydown',e=>{
 if(e.key==='Escape'){layout('',false,false);$('menu').focus({preventScroll:true});body.classList.remove('show')}
 if(e.key.toLowerCase()==='m'&&!e.metaKey&&!e.ctrlKey)$('menu').click()
})
function layout(l,r,c){
 const anchor=[...document.querySelectorAll('article h1,article h2,article h3,article p,article .eq,article figure')].find(el=>el.getBoundingClientRect().bottom>=110)||sections[current]
 const before=anchor.getBoundingClientRect().top
 left=l;right=r;marks=c
 body.classList.toggle('left',!!left)
 body.classList.toggle('right',right)
 body.classList.toggle('coverage',marks)
 $('left').hidden=!left;$('right').hidden=!right
 $('map').hidden=left!=='map';$('toc').hidden=left!=='toc'
 for(const el of document.querySelectorAll('[data-tool]')){
  pressed(el,({map:left==='map',toc:left==='toc',lean:right,paper:!left&&!right&&!marks,coverage:marks})[el.dataset.tool])
 }
 if(scrollY>0)scrollBy(0,anchor.getBoundingClientRect().top-before)
 refresh()
}
for(const el of document.querySelectorAll('[data-tool]'))el.onclick=()=>{
 const action=el.dataset.tool
 if(action==='paper'){
  layout('',false,false);el.blur();body.classList.remove('show')
 }else if(action==='lean')layout(single.matches?'':left,!right,marks)
 else if(action==='coverage')layout(left,right,!marks)
 else layout(left===action&&el.closest('header')?'':action,single.matches?false:right,marks)
}
$('left').querySelector('.close').onclick=()=>layout('',right,marks)
$('right').querySelector('.close').onclick=()=>layout(left,false,marks)
single.onchange=()=>{if(single.matches&&left&&right)layout('',true,marks)}
sections.forEach((s,i)=>{
 const b=document.createElement('button')
 b.textContent=coverage[i]+(data.evidence[i]?'  ·  '+data.evidence[i].name+'.lean '+data.evidence[i].start+'–'+data.evidence[i].end:'')
 b.className='badge'
 b.onclick=e=>{e.stopPropagation();select(i);layout(single.matches?'':left,true,marks);jump(i)}
 s.prepend(b)
 s.onclick=()=>select(i)
 const row=document.createElement('button')
 row.innerHTML='<span>'+String(i+1).padStart(2,'0')+'</span>'+names[i]
 row.onclick=()=>{if(narrow.matches)layout('',false,marks);jump(i)}
 $('sections').append(row)
})
function select(i){
 if(i===current)return
 $('right').scrollTop=0
 current=i;route='';full=false
 refresh()
}
function jump(i){
 select(i)
 scrollBy(0,sections[i].getBoundingClientRect().top-(narrow.matches?86:105))
}
function refresh(){
 $('location').textContent=(current+1)+' of '+sections.length+'  ·  '+names[current]
 ;[...$('sections').children].forEach((el,i)=>el.setAttribute('aria-current',String(i===current)))
 if(right)review()
 if(left==='map')draw()
}
function track(){
 const y=Math.min(190,innerHeight*.28)
 const visible=sections.findLastIndex(s=>s.getBoundingClientRect().top<=y)
 select(Math.max(0,visible))
 $('progress').value=Math.min(1,scrollY/(document.documentElement.scrollHeight-innerHeight))
}
addEventListener('scroll',track,{passive:true})
function escapeText(t){return String(t).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;')}
function locate(e,path){
 const z=data.packets[e.name], [root,...rest]=path.split('/')
 let id=z[root]
 for(const port of rest)id=z.children[id][data.ports[z.kind[id]].indexOf(port)]
 return id
}
function label(z,id){
 const p=z.payloads[id]
 return p.name||p.value||p.binderName||p.declName||['#'+p.index,'free','meta','sort','const','apply','λ','∀','let','literal','metadata','projection'][z.kind[id]]
}
function review(){
 const e=data.evidence[current],host=$('review'),focus=host.contains(document.activeElement)?document.activeElement.id:''
 let html='<div class="pager"><small>Passage '+(current+1)+' of 8</small><button id="prev" aria-label="Previous passage" '+(!current?'disabled':'')+'>↑</button><button id="next" aria-label="Next passage" '+(current===7?'disabled':'')+'>↓</button></div><h2>'+names[current]+'</h2>'
 if(e){
  const z=data.packets[e.name],path=route||e.route,id=locate(e,path)
  html+='<div class="seg">'+['Meaning','Lean','Trace'].map((name,i)=>'<button id="level'+i+'" aria-pressed="'+(level===i)+'">'+name+'</button>').join('')+'</div>'
  html+='<p>'+meaning[current]+'</p>'
  if(level===0)html+=sections[current].querySelector('.eq')?.outerHTML||''
  if(level===1){
   html+='<small>'+e.name+'.lean · '+(e.start===e.end?'Line '+e.start:'Lines '+e.start+(e.end===e.start?'':'–'+e.end))+'</small><pre>'
   z.source.forEach((line,i)=>{
    const hot=i+1>=e.start&&i+1<=e.end
    if(hot||full)html+='<span class="line '+(hot?'hot':'')+'"><i>'+ (i+1)+'</i><code>'+escapeText(line).replace(/\b(have|by|theorem|induction|with|def|split|unfold|rw|rfl|omega)\b/g,'<strong>$1</strong>')+'</code></span>'
   })
   html+='</pre><button class="link" id="expand">'+(full?'Show excerpt':'Show full file')+'</button>'
  }
  if(level===2){
   const claim=e.name==='Collatz'?0:1
   html+='<small>'+e.name+' · packet node '+id+'</small><p><code>'+escapeText(path===e.route?e.head:label(z,id))+'</code></p><pre>'+path.split('/').join(' → ')+'</pre><p class="hint">'+(path===e.route?'Selected occurrence for this passage. The pairing is editorial.':'Exploring a different occurrence in the same declaration.')+'</p><a target="_blank" rel="noopener" href="https://proofatlas.dev/gallery/collatz/reader/#book=0&claim='+claim+'&mode=geometry&view=tree&id='+claim+'&route='+path+'">Open occurrence in Atlas ↗</a><details><summary>Packet SHA-256</summary><code>'+z.sha+'</code></details>'
  }
 }else html+='<p>No Lean link</p><p>'+meaning[current]+'</p>'
 host.innerHTML=html
 $('prev').onclick=()=>jump(current-1);$('next').onclick=()=>jump(current+1)
 host.querySelectorAll('.seg button').forEach((b,i)=>b.onclick=()=>{level=i;review()})
 if($('expand'))$('expand').onclick=()=>{full=!full;review()}
 if(focus)$(focus)?.focus({preventScroll:true})
}
let yaw=0,pitch=0,zoom=1,pan=false,dx=0,dy=0,drag=null
const plot=$('plot')
function draw(){
 if(left!=='map')return
 const e=data.evidence[current]
 pressed($('term'),term);pressed($('ideas'),!term);pressed($('pan'),pan)
 $('zoom').value=Math.round(100*zoom)+'%'
 const w=plot.clientWidth,h=plot.clientHeight
 let points=[],edges=[],active=current,caption=''
 if(!term){
  const coords=[[-64,-174,25],[62,-174,-30],[0,-105,0],[-65,-28,-40],[60,-28,50],[0,51,0],[-63,144,36],[62,144,-50]]
  points=coords.map(([x,y,z],i)=>({x,y,z,name:['Rule','Iteration','Induction','Base case','Halving','Conclusion','From 12','Open question'][i],go:()=>jump(i)}))
  edges=[[0,2],[1,2],[2,3],[2,4],[3,5],[4,5],[5,6,true],[5,7,true]]
  const links=edges.filter(([a,b])=>a===current||b===current).map(([a,b])=>{
   const from=b===current,other=from?a:b
   return '<button class="neighbor" data-jump="'+other+'">'+(from?'↑  ':'↓  ')+names[other]+'</button>'
  })
  caption='<b>'+names[current]+'</b><div class="neighbors">'+links.join('')+'</div><small>Editorial outline · dashed lines lead to the discussion.</small>'
 }else if(e){
  const z=data.packets[e.name],path=route||e.route
  function add(p,x,y,depth){
   const id=locate(e,p),i=points.length
   points.push({x,y,z:depth,name:label(z,id),go:()=>{
    route=p;level=2;refresh()
   }})
   return i
  }
  active=add(path,0,-52,0)
  if(path.includes('/'))edges.push([add(path.slice(0,path.lastIndexOf('/')),0,-153,-55),active])
  const id=locate(e,path),ports=data.ports[z.kind[id]]
  ports.forEach((port,i)=>{
   const x=(i-(ports.length-1)/2)*(ports.length===2?120:82)
   edges.push([active,add(path+'/'+port,x,62,45-i*45)])
  })
  caption='<b>'+escapeText(label(z,id))+'</b><p>'+e.name+' · node '+id+'</p><code>'+path+'</code><p class="hint">Parent above, children below in field order at reset.</p><button id="back">Passage root</button><button id="inspect">Trace ↗</button>'
 }else caption='<b>No Lean link</b><p>'+meaning[current]+'</p>'
 const scale=Math.min(w/265,h/410)*zoom,cy=Math.cos(yaw),sy=Math.sin(yaw),cp=Math.cos(pitch),sp=Math.sin(pitch)
 for(const p of points){
  const z=p.z*cy-p.x*sy
  p.u=w/2+dx+scale*(p.x*cy+p.z*sy)
  p.v=h/2+dy+scale*(p.y*cp-z*sp)
  p.depth=p.y*sp+z*cp
 }
 let svg=''
 for(const [a,b,dash] of edges){
  const s=points[a],t=points[b]
  svg+='<path d="M'+s.u+' '+s.v+'L'+t.u+' '+t.v+'" stroke="'+([a,b].includes(active)?'#234c91':'#abb5c2')+'" stroke-width="1.5" '+(dash?'stroke-dasharray="4 5"':'')+'/>'
 }
 const used=[]
 points.forEach((p,i)=>p.i=i)
 for(const p of [...points].sort((a,b)=>Number(b.i===active)-Number(a.i===active)||b.depth-a.depth)){
  const on=p.i===active,color=on?'#234c91':'#354254'
  const name=p.name.length>15?p.name.slice(0,13)+'…':p.name
  const x=Math.min(w-55,Math.max(55,p.u)),y=p.v+24
  const show=on||!used.some(([a,b])=>Math.abs(a-x)<106&&Math.abs(b-y)<19)
  if(show)used.push([x,y])
  svg+='<g tabindex="0" role="button" data-i="'+p.i+'" aria-label="'+escapeText(p.name)+'" aria-current="'+on+'"><title>'+escapeText(p.name)+'</title><circle cx="'+p.u+'" cy="'+p.v+'" r="14" fill="transparent"/><circle cx="'+p.u+'" cy="'+p.v+'" r="'+(on?8:5+p.depth/100)+'" fill="'+(on?color:'white')+'" stroke="'+color+'" stroke-width="2"/>'+(show?'<text x="'+x+'" y="'+y+'" text-anchor="middle" fill="'+color+'">'+escapeText(name)+'</text>':'')+'</g>'
 }
 const focused=document.activeElement.dataset.i
 plot.innerHTML=svg
 plot.querySelectorAll('g').forEach(g=>g.onkeydown=ev=>{
  if(['Enter',' '].includes(ev.key)){ev.preventDefault();points[g.dataset.i].go()}
 })
 if(focused)plot.querySelector('[data-i="'+focused+'"]')?.focus({preventScroll:true})
 plot.actions=points
 if($('caption').innerHTML!==caption){
  $('caption').innerHTML=caption
  for(const b of $('caption').querySelectorAll('[data-jump]'))b.onclick=()=>jump(Number(b.dataset.jump))
  if($('back'))$('back').onclick=()=>{route='';refresh()}
  if($('inspect'))$('inspect').onclick=()=>{level=2;layout(single.matches?'':'map',true,marks)}
 }
}
function reset(){
 yaw=pitch=dx=dy=0;zoom=1;pan=false;draw()
}
function resize(f){zoom=Math.max(.35,Math.min(3,zoom*f));draw()}
$('ideas').onclick=()=>{term=false;route='';reset();refresh()}
$('term').onclick=()=>{term=true;reset()}
$('in').onclick=()=>resize(1.25)
$('out').onclick=()=>resize(.8)
$('reset').onclick=reset
$('pan').onclick=()=>{pan=!pan;draw()}
plot.onwheel=e=>{e.preventDefault();resize(Math.exp(-.002*e.deltaY))}
plot.onpointerdown=e=>{
 const i=e.target.closest('g')?.dataset.i
 drag={x:e.clientX,y:e.clientY,yaw,pitch,dx,dy,i,move:pan||e.shiftKey}
 plot.setPointerCapture(e.pointerId)
}
plot.onpointermove=e=>{
 if(!drag)return
 const x=e.clientX-drag.x,y=e.clientY-drag.y
 if(Math.hypot(x,y)<4)return
 drag.i=undefined
 if(drag.move){dx=drag.dx+x;dy=drag.dy+y}
 else{yaw=drag.yaw+x*.012;pitch=drag.pitch-y*.012}
 draw()
}
plot.onpointerup=()=>{const i=drag?.i;drag=null;if(i!==undefined)plot.actions[i]?.go()}
plot.onpointercancel=()=>{drag=null}
plot.onkeydown=e=>{
 if(e.key==='ArrowRight')yaw+=.18
 else if(e.key==='ArrowLeft')yaw-=.18
 else if(e.key==='ArrowUp')pitch+=.18
 else if(e.key==='ArrowDown')pitch-=.18
 else if(e.key==='+')resize(1.2)
 else if(e.key==='-')resize(.8)
 else return
 e.preventDefault();draw()
}
new ResizeObserver(draw).observe(plot)
const start=body.dataset.start
layout(start==='structure'?'map':'',start==='review'||(start==='structure'&&!single.matches),false)
if(start!=='paper')jump(4)
track()
