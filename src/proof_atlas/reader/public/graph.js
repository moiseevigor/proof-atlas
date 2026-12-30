const FACT='#f49ac2'
export function pyramid(canvas,choose,keys=()=>{}){
 const g=canvas.getContext('2d'),tip=document.querySelector('#tip')
 let layerNames,w,h,nodes=[],lines=[],direct=[],yaw=-.46,pitch=.55,z=1,ox=0,oy=0,drag,spin=false,edges=false,hover,frame,lit=null,focus=2,counts,boxes=[],turning,flat=false,held=false
 const q=id=>document.getElementById(id)
 function size(){let r=devicePixelRatio;w=canvas.clientWidth;h=canvas.clientHeight;canvas.width=w*r;canvas.height=h*r;g.setTransform(r,0,0,r,0,0);draw()}
 function load(book,groups,terms,ci,ti){
  layerNames=book.layerNames
  const before=nodes.find(n=>n.level===2&&n.active)?.claim,first=!nodes.length,same=load.file===book.file
  load.file=book.file
  nodes=[];lines=[];direct=[]
  let map=new Map(),layers=[[],[],[],[]]
  counts=layers
  function add(level,parent,claim,term,label,active){
   let a={level,parent,claim,term,label,active}
   if(parent)lines.push([parent,a])
   layers[level].push(a);nodes.push(a);return a
  }
  let root=add(0,null,0,null,book.label??book.file.split('_')[0],true)
  groups.forEach(([start,title],i)=>{
    let end=groups[i+1]?.[0]??book.claims.length
    let topic=add(1,root,start,null,title,ci>=start&&ci<end)
    for(let k=start;k<end;k++){
      let c=book.claims[k],claim=add(2,topic,k,null,c.number+'  '+c.title,k===ci)
      for(let t of c.ids){
       let n=add(3,claim,k,t,terms[t].scope||terms[t].title,k===ci&&t===ti)
       n.name=terms[t].name.split('.').at(-1)
       map.set(t,n)
      }
    }
  })
  for(let [i,a] of map)for(let k of Object.keys(terms[i].links.value))if(map.has(+k))direct.push([a,map.get(+k)])
  // Children stand around their parent. A statement's share of the circle is half its own, half its Lean results'.
  const [,ideas,claims,leans]=layers,kids=new Map(nodes.map(n=>[n,[]]))
  for(const [a,b] of lines)kids.get(a).push(b)
  let turned=0
  for(const c of claims){
   const own=kids.get(c),share=2*Math.PI*(leans.length?.5/claims.length+.5*own.length/leans.length:1/claims.length)
   own.forEach((n,i)=>n.a=turned+share*(i+.5)/own.length)
   c.a=turned+share/2;turned+=share
  }
  ideas.forEach((n,i)=>{const own=kids.get(n);n.a=own.length?(own[0].a+own.at(-1).a)/2:i/ideas.length*2*Math.PI})
  layers.forEach((ls,l)=>ls.forEach((n,j)=>{
   let a=n.a??0,r=[0,.34,.64,.96][l],bands=l===3?Math.ceil(ls.length/105):1
   let b=j%bands
   r*=1-.38*b/bands
   n.x=Math.sin(a)*r;n.z=Math.cos(a)*r;n.y=[-.94,-.39,.19,.80][l]+.13*b/bands
  }))
  // What the paper takes from outside stands on the ground under the base, each fact below the statements that use it. Drawn only when asked for.
  layers.push([])
  for(const f of load.facts??[]){
   const to=[...new Set(f.at.map(at).filter(Boolean))];if(!to.length)continue
   const n=add(4,null,null,null,f.label,f.id===load.fact);n.fact=f.id;n.hollow=f.kind==='source';n.to=to
   n.a=Math.atan2(to.reduce((a,x)=>a+Math.sin(x.a),0),to.reduce((a,x)=>a+Math.cos(x.a),0))
  }
  const ground=layers[4].sort((a,b)=>a.a-b.a),off=ground.reduce((a,n,i)=>a+n.a-i/ground.length*2*Math.PI,0)/(ground.length||1)
  ground.forEach((n,i)=>{const a=off+i/ground.length*2*Math.PI;n.x=Math.sin(a)*1.2;n.z=Math.cos(a)*1.2;n.y=1.16})
  if(ground.some(n=>n.active))for(const n of nodes)if(n.level<4)n.active=false
  q('edges').title=direct.length+' compiled value references between displayed proof records'
  draw()
  // Turn the current statement to the front right, where its labels have room.
  const here=nodes.find(n=>n.level===2&&n.active)
  if(here&&!spin&&!flat&&!held&&(here.claim!==before||!same))turn(Math.atan2(here.x,here.z)-.6,first)
  // A node chosen in the text beside a zoomed tree comes into view; one clicked in the tree is there already.
  const seen=nodes.findLast(n=>n.active)
  if(z>1&&!held&&(seen.u<20||seen.u>w-20||seen.v<50||seen.v>h-50)){ox+=w/2-seen.u;oy+=h/2-seen.v;draw()}
  held=false
 }
 function turn(to,now){
  cancelAnimationFrame(turning)
  const from=yaw,by=Math.atan2(Math.sin(to-yaw),Math.cos(to-yaw)),start=performance.now()
  if(now||document.hidden||matchMedia('(prefers-reduced-motion:reduce)').matches){yaw=to;return draw()}
  const go=t=>{const k=Math.min(1,Math.max(0,(t-start)/450));yaw=from+by*k*(2-k);draw();if(k<1)turning=requestAnimationFrame(go)}
  turning=requestAnimationFrame(go)
 }
 function draw(){
  if(!w||!nodes.length)return
  g.clearRect(0,0,w,h)
  // Fit the base ring and the top between the title and the buttons, whatever the tilt.
  // In a tall window the layers stand further apart, up to 1.8 times.
  let tall=1
  const raw=(y,b)=>{y*=tall;const p=4/(4-b*Math.cos(pitch)-y*Math.sin(pitch));return [p,(y*Math.cos(pitch)-b*Math.sin(pitch))*p]}
  const wideR=counts[4].length?1.2:.96
  const reach=()=>[raw(-.94,0),raw(.8,.96),raw(.8,-.96),raw(.19,.64),...counts[4].length?[raw(1.16,1.2),raw(1.16,-1.2)]:[]],high=ends=>Math.max(...ends.map(x=>x[1]))-Math.min(...ends.map(x=>x[1]))
  const across=ends=>2*wideR*Math.max(...ends.map(x=>x[0]))
  if(lit)while(tall<1.8&&high(reach())/across(reach())<(h-118)/(w-30))tall+=.05
  const ends=reach(),ys=ends.map(x=>x[1])
  const top=Math.min(...ys),span=high(ends),wide=across(ends)
  const fit=flat?Math.min(w-30,h-118)/(2*wideR):Math.min((w-30)/wide,(h-118)/span),s=fit*z,mid=flat?62+(h-118)/2:62+(h-118-span*fit)/2-top*fit
  function project(x,y,d){
   let a=x*Math.cos(yaw)-d*Math.sin(yaw),b=x*Math.sin(yaw)+d*Math.cos(yaw)
   if(flat)return [w/2+ox+a*s,mid+oy+b*s,-y]
   y*=tall
   let depth=b*Math.cos(pitch)+y*Math.sin(pitch),p=4/(4-depth)
   return [w/2+ox+a*s*p,mid+oy+(y*Math.cos(pitch)-b*Math.sin(pitch))*s*p,depth]
  }
  for(let n of nodes)[n.u,n.v,n.depth]=project(n.x,n.y,n.z)
  for(let [r,y] of [[.34,-.39],[.64,.19],[.96,.8],...counts[4].length?[[1.2,1.16]]:[]]){
   g.beginPath()
   for(let j=0;j<=96;j++){let a=j*Math.PI/48;let [x,v]=project(Math.cos(a)*r,y,Math.sin(a)*r);g.lineTo(x,v)}
   g.strokeStyle='#6f9fa64a';g.lineWidth=.8;g.stroke()
  }
  const link=(a,b)=>{g.moveTo(a.u,a.v);g.lineTo(b.u,b.v)}
  g.beginPath();for(let [a,b] of lines)link(a,b)
  g.lineWidth=.65;g.strokeStyle=nodes.length>500?'#8bbfc322':'#8bbfc360';g.stroke()
  if(lit?.hits)for(const n of nodes)if(lit.hits.has(n.level===2?'s'+n.claim:n.level===3?'t'+n.term:''))n.lit='#ffffff'
  if(lit){
   for(const [way,colour,dash] of [['rests','#8fd3ff',[]],['supports','#d9a6ff',[5,4]]]){
    const pairs=lit[way].map(([a,b])=>[at(a),at(b)]).filter(([a,b])=>a&&b&&a!==b)
    g.beginPath();for(const [a,b] of pairs)link(a,b)
    g.setLineDash(dash);g.strokeStyle=colour;g.globalAlpha=pairs.length>60?.35:.9;g.lineWidth=1.3;g.stroke();g.setLineDash([]);g.globalAlpha=1
    for(const [a,b] of pairs)b.lit??=colour
   }
  }
  // Outside facts: faint until one end is pointed at or chosen.
  for(const hot of [false,true]){
   g.beginPath()
   for(const f of counts[4])for(const n of f.to){
    const on=f===hover||n===hover||f.active||n.active||n.parent?.level===2&&n.parent.active
    if(on===hot){link(f,n);if(on){f.lit=FACT;n.lit??=FACT}}
   }
   g.strokeStyle=FACT;g.globalAlpha=hot?.9:.16;g.lineWidth=hot?1.4:.7;g.stroke();g.globalAlpha=1
  }
  if(edges){g.beginPath();for(let [a,b] of direct)link(a,b);g.strokeStyle='#ac9bff32';g.stroke()}
  for(let [a,b] of (edges?direct:lines))if((edges?(a.active||b.active):b.active)||a===hover||b===hover){
    g.beginPath();link(a,b);g.lineWidth=1.6;g.strokeStyle=edges?'#c4b8ff':'#ffc779';g.stroke()
  }
  for(let n of [...nodes].sort((a,b)=>a.active-b.active||a.depth-b.depth)){
    let hot=n.active||n===hover
    if(n.level===4){      // a square: hollow = said by its source, filled = a library theorem whose use Lean checked
      const r=(hot?5:n.lit?4.4:3.6)*Math.min(1.7,Math.sqrt(z))
      g.globalAlpha=hot||n.lit?1:.85;g.strokeStyle=g.fillStyle=hot?'#ffcd82':FACT;g.lineWidth=1.6
      if(n.hollow){g.fillStyle='#102330';g.fillRect(n.u-r,n.v-r,2*r,2*r);g.strokeRect(n.u-r,n.v-r,2*r,2*r)}else g.fillRect(n.u-r,n.v-r,2*r,2*r)
      continue
    }
    let r=hot?5:n.lit?3.6:[5,4,3,1.9][n.level]*Math.min(1.7,Math.sqrt(z))
    g.fillStyle=hot?'#ffcd82':n.lit?n.lit:['#fff','#e1efed','#80dfcd','#85adc2'][n.level]
    g.globalAlpha=hot||n.lit?1:(.76+n.depth*.19)*(lit&&focus>1?.6:1);g.beginPath();g.arc(n.u,n.v,r,0,7);g.fill()
    if(hot){g.beginPath();g.arc(n.u,n.v,8,0,7);g.strokeStyle='#ffcd8299';g.stroke()}
  }
  g.globalAlpha=1
  boxes=[]
  const clash=(x,y,a,b)=>boxes.some(o=>x<o.x+o.w+3&&x+a+3>o.x&&y<o.y+o.h+2&&y+b+2>o.y)
  const names=[...layerNames??['Question','Ideas','Statements','Lean'],'Outside']
  if(lit&&w>420&&!flat){
   g.font='600 10px system-ui';g.fillStyle='#9fbcc0'
   ;[[0,-.94],[.34,-.39],[.64,.19],[.96,.8],[1.2,1.16]].forEach(([r,y],i)=>i&&counts[i].length&&g.fillText(names[i].toUpperCase()+' · '+counts[i].length,10,project(0,y,0)[1]))
  }
  // The branch says its real names. Neighbours are named while they fit.
  const branch=nodes.filter(n=>n.active),own=branch.slice().reverse()
  const covers=(x,y,a,b,n)=>branch.some(o=>o!==n&&o.u>x-9&&o.u<x+a+9&&o.v>y-9&&o.v<y+b+9)
  const named=own.concat(nodes.filter(n=>n.lit&&!n.active).sort((a,b)=>b.depth-a.depth).slice(0,14),lit&&w>420?nodes.filter(n=>n.level===1&&!n.active&&!n.lit):[])
  for(let n of named){
   const mono=n.level===3,text=mono?n.name:n.active||n.level===4?n.label:n.label.split('  ')[0]
   g.font=(n.active?'600 11.5px ':'11px ')+(mono?'ui-monospace,Menlo,monospace':'system-ui')
   const right=w-n.u-20,left=n.u-20,flip=left>right,room=Math.min(flip?left:right,n.active?Math.min(380,w*.48):130)
   const rows=wrap(text,room,n.active&&!mono?2:1),a=Math.max(...rows.map(t=>g.measureText(t).width)),b=rows.length*14
   let x=flip?n.u-13-a:n.u+13,y=n.v-b/2
   if(n.active){
    const mid=Math.max(8,Math.min(w-a-8,n.u-a/2))
    const spots=[[x,y],[flip?n.u+13:n.u-13-a,y],[mid,n.v+12],[mid,n.v-12-b]]
    for(let d=16;d<h;d+=16)spots.push([mid,y-d],[mid,y+d])
    const fits=([x,y])=>x>4&&x+a<w-4&&y>35&&y+b<h-50&&!clash(x,y,a,b)&&!covers(x,y,a,b,null)
    const spot=spots.find(pos=>fits(pos)&&!nodes.some(o=>o.level<3&&o.u>pos[0]-5&&o.u<pos[0]+a+5&&o.v>pos[1]-5&&o.v<pos[1]+b+5))??spots.find(fits)
    if(!spot)continue
    ;[x,y]=spot
    if(Math.abs(y+b/2-n.v)>b/2+13){
     g.strokeStyle='#ffcd82aa';g.beginPath();g.moveTo(n.u,n.v);g.lineTo(x+a/2,y+b/2);g.stroke()
    }
   }else if(!n.active&&clash(x,y,a,b))continue
   boxes.push({x,y,w:a,h:b,n})
   g.fillStyle='#102330e0';g.fillRect(x-3,y-1,a+6,b+3);g.fillStyle=n.active?'#ffdcaa':n.lit??'#c5dadc'
   rows.forEach((t,i)=>g.fillText(t,x,y+11+i*14))
  }
  // From above, each ring says what it holds, where no name of the branch stands.
  if(lit&&w>420&&flat){
   g.font='600 10px system-ui';g.fillStyle='#9fbcc0'
   ;[.34,.64,.96,1.2].forEach((r,i)=>{
    if(!counts[i+1].length)return
    const text=names[i+1].toUpperCase()+' · '+counts[i+1].length,a=g.measureText(text).width,x=w/2+ox-a/2,y=mid+oy+r*s+6
    if(!clash(x,y,a,12))g.fillText(text,x,y+10)
   })
  }
  for(const n of nodes)delete n.lit
 }
 function wrap(text,room,most){
  const words=text.split(' '),rows=[''];
  for(const word of words){const next=(rows.at(-1)+' '+word).trim();if(!rows.at(-1)||g.measureText(next).width<=room||rows.length===most)rows[rows.length-1]=next;else rows.push(word)}
  return rows.map(t=>{if(g.measureText(t).width<=room)return t;while(t.length>3&&g.measureText(t+'…').width>room)t=t.slice(0,-1);return t.trimEnd()+'…'})
 }
 const at=key=>{const n=+key.slice(1);return key[0]==='s'?nodes.find(x=>x.level===2&&x.claim===n):nodes.find(x=>x.level===3&&x.term===n&&x.active)??nodes.find(x=>x.level===3&&x.term===n)}
 load.camera=()=>({yaw,pitch,z,ox,oy,flat,edges})
 load.restore=c=>{
  cancelAnimationFrame(turning)
  ;({yaw,pitch,z,ox,oy}=c)
  setFlat(c.flat);setEdges(c.edges);draw()
 }
 function describe(n,touch){
  tip.hidden=!n
  if(!n)return
  tip.textContent=['Question','Idea','Statement','Lean','Outside fact'][n.level]+' · '+(n.name?n.name+' · ':'')+n.label+(n.to?' · used in '+n.to.length+(n.to.length===1?' place':' places')+(n.hollow?' · said by its source, not checked here':' · its use checked by Lean'):'')
  Object.assign(tip.style,{right:'auto',left:'8px',top:'40px',width:'max-content',maxWidth:Math.min(w-16,340)+'px',overflowWrap:'anywhere'})
  if(touch)return
  const x=n.u+14+tip.offsetWidth<w?n.u+14:n.u-14-tip.offsetWidth
  tip.style.left=Math.max(8,Math.min(w-tip.offsetWidth-8,x))+'px'
  tip.style.top=Math.max(36,Math.min(h-tip.offsetHeight-8,n.v-tip.offsetHeight-10))+'px'
 }
 function hit(e){const on=boxes.find(b=>e.offsetX>=b.x&&e.offsetX<=b.x+b.w&&e.offsetY>=b.y&&e.offsetY<=b.y+b.h);let dist=e.pointerType==='touch'?22:8,best;for(let n of nodes){let d=Math.hypot(n.u-e.offsetX,n.v-e.offsetY);if(d<dist){dist=d;best=n}}return dist<=4?best:on?.n??best}
 // A tap may close the sidebar on pointerup. Suppress the synthetic click
 // that would otherwise land on the newly exposed manuscript underneath.
 canvas.addEventListener('touchstart',e=>e.preventDefault(),{passive:false})
 canvas.onpointerdown=e=>{canvas.setPointerCapture(e.pointerId);drag=[e.offsetX,e.offsetY,yaw,pitch,ox,oy];describe(e.pointerType==='touch'?hit(e):null,true)}
 canvas.onpointermove=e=>{
   if(drag){let x=e.offsetX-drag[0],y=e.offsetY-drag[1]
    if(e.shiftKey||flat){ox=drag[4]+x;oy=drag[5]+y}else{yaw=drag[2]+x*.012;pitch=drag[3]-y*.012}
   }else{hover=hit(e);describe(hover,false)}
   draw()
 }
 // A click chooses a node and leaves the tree where it is. It never opens or closes the large view: only the button does.
 canvas.onpointerup=e=>{
  if(drag&&Math.hypot(e.offsetX-drag[0],e.offsetY-drag[1])<4){
   const a=hit(e)
   tip.hidden=true
   if(a){held=true;choose(a);held=false}
  }
  drag=null
 }
 canvas.onpointercancel=()=>drag=null
 canvas.onpointerleave=()=>{hover=null;tip.hidden=true;draw()}
 // Zoom about a point: the pointer for the wheel, the middle for the buttons.
 function scale(f,x=w/2,y=h/2){
  const to=Math.max(.4,Math.min(14,z*f)),k=to/z,cy=flat?62+(h-118)/2:h/2
  ox=(x-w/2)*(1-k)+ox*k;oy=(y-cy)*(1-k)+oy*k;z=to;draw()
 }
 // The compact and expanded canvases share the same camera.
 canvas.onwheel=e=>{
  // Leave horizontal trackpad gestures to browser history.
  if(Math.abs(e.deltaX)>=Math.abs(e.deltaY))return
  e.preventDefault()
  scale(Math.exp(-e.deltaY*.002),e.offsetX,e.offsetY)
 }
 canvas.onkeydown=e=>{if(keys(e)||e.defaultPrevented)return;if(!e.key.startsWith('Arrow'))return;e.preventDefault();yaw+=e.key==='ArrowRight'?.2:e.key==='ArrowLeft'?-.2:0;pitch+=e.key==='ArrowUp'?.2:e.key==='ArrowDown'?-.2:0;draw()}
 q('plus').onclick=()=>scale(1.25);q('minus').onclick=()=>scale(.8)
 q('reset').onclick=()=>{
  cancelAnimationFrame(turning)
  const here=nodes.find(n=>n.level===2&&n.active)
  yaw=here?Math.atan2(here.x,here.z)-.6:-.46
  pitch=.55;ox=oy=0;z=1;setSpin(false);setFlat(false);setEdges(false);draw()}
 function setFlat(next){flat=next;q('flat').classList.toggle('on',flat);q('flat').setAttribute('aria-pressed',String(flat))}
 function setEdges(next){edges=next;q('edges').classList.toggle('on',edges);q('edges').setAttribute('aria-pressed',String(edges))}
 q('flat').onclick=()=>{setFlat(!flat);ox=oy=0;z=1;draw()}
 load.light=(next,level)=>{lit=next;focus=level;draw()}
 q('edges').onclick=()=>{setEdges(!edges);draw()}
 function run(){if(!drag)yaw+=.006;draw();frame=requestAnimationFrame(run)}
 function setSpin(next){
  spin=next
  q('spin').textContent=spin?'Ⅱ':'▷'
  if(spin)run()
  else cancelAnimationFrame(frame)
 }
 q('spin').onclick=()=>setSpin(!spin)
 load.pause=()=>{
  if(spin)setSpin(false)
  drag=null
  hover=null
  tip.hidden=true
 }
 new ResizeObserver(()=>{
  if(!canvas.clientWidth||!canvas.clientHeight)load.pause()
  size()
 }).observe(canvas)
 return load
}

// A proof points to each indexed declaration referenced in its compiled value.
// Keep the reader's article selection separate from this local traversal.
export function dependencies(space,terms,claims,visit,openPassage){
 const panel=document.createElement('section')
 panel.id='dependencies'
 panel.setAttribute('aria-label','Direct proof dependencies')
 panel.hidden=true
 space.append(panel)
 const places=new Map(),users=new Map()
 claims.forEach((claim,j)=>{
  for(const id of claim.ids)if(!places.has(id))places.set(id,j)
 })
 const uses=id=>Object.keys(terms[id]?.links?.value??{}).map(Number).filter(n=>terms[n])
 for(const key of Object.keys(terms)){
  for(const id of uses(key)){
   if(!users.has(id))users.set(id,[])
   users.get(id).push(Number(key))
  }
 }
 function add(parent,tag,cls,text){
  const el=document.createElement(tag)
  el.className=cls
  if(text!=null)el.textContent=text
  parent.append(el)
  return el
 }
 function card(parent,id,selected=false){
  const t=terms[id],j=places.get(id)
  const el=add(parent,selected?'div':'button','depCard')
  el.dataset.declaration=id
  const heading=t.title||t.name.split('.').at(-1).replaceAll('_',' ')
  add(el,'strong','',heading)
  const code=add(el,'code','',selected?t.name:t.name.split('.').at(-1))
  if(selected){
   code.replaceChildren()
   for(const part of t.name.split('.')){
    if(code.childNodes.length)code.append('.',document.createElement('wbr'))
    code.append(part)
   }
  }
  code.title=t.name
  if(t.scope&&t.scope!==heading)add(el,'span','depMeaning',t.scope)
  if(j==null)add(el,'span','external','Outside article')
  else if(selected){
   const jump=add(el,'button','depJump','Open '+[claims[j].kind,claims[j].number].filter(Boolean).join(' ')+' ↗')
   jump.onclick=()=>openPassage(j,id)
  }
  if(!selected)el.onclick=()=>visit(id)
  return el
 }
 function group(parent,label,kind,ids){
  const section=add(parent,'section',kind)
  add(section,'h3','',label+' · '+ids.length)
  if(!ids.length)add(section,'p','empty','None in this index')
  for(const id of ids)card(section,id)
 }
 function show(id,root){
  const visible=id!=null
  space.classList.toggle('dependenciesOpen',visible)
  panel.hidden=!visible
  const heading=space.querySelector('.eyebrow')
  heading.textContent='Proof pyramid'
  if(visible){
   heading.replaceChildren()
   add(heading,'span','singleLabel','Dependencies')
   add(heading,'span','splitLabel','Proof pyramid')
  }
  const toggle=space.querySelector('#edges')
  toggle.setAttribute('aria-pressed',String(visible))
  toggle.textContent='Dependencies'
  if(visible){
   toggle.replaceChildren()
   add(toggle,'span','singleLabel','← Pyramid')
   add(toggle,'span','splitLabel','Hide dependencies')
  }
  panel.replaceChildren()
  if(!visible)return
  const flow=add(panel,'div','depFlow')
  const center=add(flow,'div','depCenter')
  add(center,'h3','','Selected result')
  const focus=card(center,id,true)
  focus.tabIndex=-1
  group(flow,'Uses','depUses',uses(id))
  group(flow,'Used by','depUsers',users.get(id)??[])
  const note=add(panel,'div','depNote','Arrows point to results used in the proof. Only direct references in this index are shown.')
  if(root!=null&&root!==id){
   const back=add(note,'button','depHome','Return to '+terms[root].name.split('.').at(-1))
   back.onclick=()=>visit(root)
  }
  panel.scrollTop=0
  focus.focus({preventScroll:true})
 }
 return show
}
