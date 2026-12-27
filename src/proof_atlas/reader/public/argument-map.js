import {composition,stepIndex,preview} from './proof-flow.js'
import {escape as e, follow,ports} from './term.js'

// A small, navigable projection of the same proof composition as the term inspector.
// Full occurrence paths distinguish different uses of a shared packet node.
export function argumentMap(host,inspect){
 const stage=host.querySelector('.argumentStage'),note=host.querySelector('.argumentNote')
 let cached,graph
 let nodes=[],yaw=0,pitch=0,zoom=1,drag,ignore=false
 function draw(){
  const w=stage.clientWidth,h=stage.clientHeight
  if(!w||!h||!nodes.length)return
  const lines=stage.querySelectorAll('line')
  for(const [i,p] of nodes.entries()){
   const z=p.z*Math.cos(yaw)-p.x*Math.sin(yaw)
   const x=p.x*Math.cos(yaw)+p.z*Math.sin(yaw)
   const y=p.y*Math.cos(pitch)-z*Math.sin(pitch)
   p.u=w*(.5+x*zoom);p.v=h*(.5+y*zoom)
   p.button.style.left=p.u+'px';p.button.style.top=p.v+'px'
   p.button.style.zIndex=String(100+Math.round(30*(p.y*Math.sin(pitch)+z*Math.cos(pitch))))
   if(i){
    const l=lines[i-1],a=nodes[p.parent]
    for(const [key,value] of Object.entries({x1:a.u,y1:a.v,x2:p.u,y2:p.v}))l.setAttribute(key,value)
   }
  }
  stage.classList.toggle('compact',zoom<.88)
  host.querySelector('output').value=Math.round(100*zoom)+'%'
 }
 function scale(f){zoom=Math.min(2.5,Math.max(.35,zoom*f));draw()}
 host.querySelector('[data-zoom="out"]').onclick=()=>scale(.8)
 host.querySelector('[data-zoom="in"]').onclick=()=>scale(1.25)
 host.querySelector('[data-zoom="reset"]').onclick=()=>{yaw=pitch=0;zoom=1;draw()}
 stage.onpointerdown=ev=>{
  ignore=false
  drag={x:ev.clientX,y:ev.clientY,yaw,pitch}
  ev.target.setPointerCapture(ev.pointerId)
 }
 stage.onpointermove=ev=>{
  if(!drag)return
  const dx=ev.clientX-drag.x,dy=ev.clientY-drag.y
  if(Math.hypot(dx,dy)<4)return
  ignore=true;yaw=drag.yaw+dx*.012;pitch=drag.pitch-dy*.012;draw()
 }
 stage.onpointerup=stage.onpointercancel=()=>{drag=null}
 stage.onwheel=ev=>{ev.preventDefault();scale(Math.exp(-ev.deltaY*.002))}
 stage.onkeydown=ev=>{
  if(ev.key==='ArrowRight')yaw+=.18
  else if(ev.key==='ArrowLeft')yaw-=.18
  else if(ev.key==='ArrowUp')pitch+=.18
  else if(ev.key==='ArrowDown')pitch-=.18
  else return
  ev.preventDefault();draw()
 }
 new ResizeObserver(draw).observe(stage)
 function clear(text){
  nodes=[];stage.replaceChildren();note.textContent=text
 }
 function show(z,path){
  try{
   if(cached!==z){graph=composition(z,256,stepIndex(z));cached=z}
   const {rows,truncated}=graph
   const byRoute=new Map(rows.map(r=>[r.route,r]))
   function item(route,role){
    const row=byRoute.get(route)
    return {route,role,name:row?.title||row?.opaque||preview(z,route,2)}
   }
   const outline=outlineSteps(z)
   const facts=outline.steps.filter(x=>x.role!=='Definition')
   const useOutline=facts.length>=2&&(rows.length<=3||facts.some(x=>x.role==='Rewrite'))
   const overview=(!path||path==='value')&&useOutline
   const current=overview?'value':path||rows[0].route
   const row=byRoute.get(current)
   const {node}=follow(z,current)
   const up=row?.parent||(!row&&current.includes('/')?current.slice(0,current.lastIndexOf('/')):null)
   const edges=overview?facts.map(step=>{
    const names=step.role==='Rewrite'?rewriteInputs(z,step.route).map(x=>x.name):[]
    return {role:names.length?'Use '+names.join(', '):step.name,target:step.route}
   }).concat({role:'Finish',target:outline.route}):row?.edges.length?row.edges:ports[z.kind[node]].map(port=>({role:port,target:current+'/'+port}))
   nodes=[]
   if(up)nodes.push({...item(up,'Parent'),x:0,y:-.39,z:-.11})
   const center=nodes.length
   nodes.push({...item(current,overview?'Result':row?.role||'Occurrence'),x:0,y:up?-.14:-.32,z:0,parent:0})
   const cols=Math.min(3,edges.length)
   edges.slice(0,6).forEach(({target,role},i)=>{
    const x=(i%cols-(cols-1)/2)*.31
    nodes.push({...item(target,role),parent:center,x,y:(up ? .21 : .06)+Math.floor(i/3)*.17,z:.12+x*.5})
   })
   if(!overview&&!up&&edges.length<=3){
    nodes.slice(1).forEach((p,i)=>{
     const next=byRoute.get(p.route)?.edges
     if(next?.length===1)nodes.push({...item(next[0].target,next[0].role),parent:i+1,x:p.x,y:.365,z:-.12})
    })
   }
   stage.innerHTML='<svg aria-hidden="true">'+nodes.slice(1).map(()=>'<line/>').join('')+'</svg>'
   const nat=row?.name==='Nat.recAux'||row?.name==='Nat.rec'
   const induction={'Split on':'Variable','Zero':'Base case','Successor':'Step'}
   nodes.forEach((p,i)=>{
    const button=document.createElement('button')
    button.textContent=nat&&p.parent===center&&Object.hasOwn(induction,p.role)?induction[p.role]:p.role
    button.dataset.occurrence=p.route
    button.title=p.role+' · '+p.name
    button.setAttribute('aria-label',button.textContent+' · '+p.name)
    button.setAttribute('aria-current',String(i===center))
    button.onclick=ev=>{if(!ignore||!ev.detail)inspect(p.route)}
    stage.append(button);p.button=button
   })
   note.innerHTML='<b>'+e(nodes[center].name)+'</b><p>'+e(row?.edges.length?'Proof inputs':'Local term structure')+' · '+(truncated?'first ':'')+rows.length+' positions in the proof outline'+(edges.length>6?' · first 6 inputs shown':'')+'</p>'
   if(overview)note.innerHTML='<b>Argument</b><p>Branches group steps inside this proof. Select a step to inspect its term.'+(edges.length>6?' First six shown.':'')+'</p>'
   const root=document.createElement('button')
   root.textContent='Back to result';root.onclick=()=>inspect(useOutline?'value':rows[0].route)
   if(!overview&&current!==rows[0].route)note.append(root)
   draw()
  }catch{clear('This occurrence could not be mapped. Inspect the proof term in Lean.')}
 }
 return {show,clear}
}

// Only follow an outer introduction, local definition or a recognized wrapper.
// Each displayed fact points into the original packet, including its scope.
export function outlineSteps(z){
 const steps=[]
 let route='value',node=z.value
 for(let n=0;n<96;n++){
  const kind=z.kind[node],kids=z.children[node]
  if(kind===6||kind===8||kind===10){
   if(kind===8){
    const name=z.payloads[node].declName||'Local'
    const role=z.payloads[node].nondep?'Local':'Definition'
    steps.push({role,name,route:route+'/value',statement:route+'/type',binder:route})
   }
   route+='/'+ports[kind].at(-1)
   node=kids.at(-1)
   continue
  }
  let head=node,arity=0
  while(z.kind[head]===5&&arity<32){head=z.children[head][0];arity++}
  const name=z.kind[head]===4?z.payloads[head].name:''
  if(name==='id'&&arity===2){
   route+='/arg';node=kids[1];continue
  }
  if((name==='Eq.mpr'||name==='Eq.mp')&&arity===4){
   steps.push({role:'Rewrite',name,route:route+'/fn/arg',statement:route+'/fn/fn/arg'})
   route+='/arg';node=kids[1];continue
  }
  break
 }
 return {steps,route}
}
// Identify actual outer variables in small equality witnesses, with full binder scope.
function rewriteInputs(z,route){
 const stack=[route],inputs=new Map()
 for(let n=0;stack.length&&n<2048;n++){
  const path=stack.pop(),{node,scope}=follow(z,path)
  if(z.kind[node]===0){
   const b=scope[z.payloads[node].index]
   if(b&&route.startsWith(b.path+'/')&&z.kind[b.node]===6&&z.kind[z.children[b.node][0]]===5)
    inputs.set(b.path,{name:z.payloads[b.node].binderName,route:b.path})
  }else for(const port of ports[z.kind[node]])stack.push(path+'/'+port)
 }
 return [...inputs.values()]
}
export function mathematicalOutline(z,sha){
 const {steps,route}=outlineSteps(z)
 if(!steps.length)return ''
 const labels=sha==='d6f7c6b3f7367d02828bb47bbf71bdba5bc72d2fee54c1da0f6aa947049764d7'?
  {G:'Express the gap using the lower cut',P:'Prove positivity of the normalized target',D:'Factor the cubic coefficient',E:'Rescale the bound to the normalized target'}:{}
 const projection=sha==='b19c709b5848ce8f9e1c39b55b2b70de7081d5c9f8d2bda11c7ce464b4111613'
 const rows=steps.map(step=>{
  const label=step.role==='Definition'?step.route:step.statement
  const text=labels[step.name]||preview(z,label,4)
  let caption=e(text)
  if(step.role==='Rewrite'){
   const uses=rewriteInputs(z,step.route)
   if(uses.length)caption=uses.map(x=>e(x.name)+' · '+e(preview(z,x.route+'/domain',6))).join(' / ')
  }
  return '<li><button data-route="'+step.route+'"><b>'+e(step.name)+'</b> '+step.role+'<code>'+caption+'</code></button>'+
   (step.binder?'<button data-uses="'+step.binder+'">Uses</button>':'')+'</li>'
 })
 const first=steps.findIndex(x=>x.role!=='Definition')
 const list=first>0?'<details><summary>'+first+' local definitions</summary><ol>'+rows.slice(0,first).join('')+'</ol></details>':''
 return '<details class="mathOutline" open><summary>Argument · '+steps.length+' steps</summary>'+list+'<ol>'+rows.slice(Math.max(first,0)).join('')+
  '<li><button data-route="'+route+'"><b>'+(projection?'Polynomial identity · ring':labels.E?'Conclude positivity':'Remaining term')+'</b> · '+BigInt(z.expanded[follow(z,route).node]).toLocaleString('en-US')+' occurrences</button></li></ol>'+
  '<small>Term order. '+(projection||labels.E?'Descriptions are editorial. ':'')+' Select a step to inspect its evidence. * marks an unchecked operator preview.</small></details>'
}
