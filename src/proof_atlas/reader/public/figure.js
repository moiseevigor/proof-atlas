// Figures are data (figures.json, docs/figures.md). Formulas are parsed here, by the same grammar as figures.py, and never run as JavaScript.
import {digest} from './clauses.js'
import {passagePin} from './editions.js'
const FUNCS = {sqrt:Math.sqrt,sin:Math.sin,cos:Math.cos,tan:Math.tan,exp:Math.exp,log:Math.log,abs:Math.abs}
const LIMIT = {formula:200,functions:12,params:3,steps:400,depth:40}
const PLACES=20
const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k)

export function compile(text,names){
 if(typeof text!=='string'||text.length>LIMIT.formula||!/^[\x00-\x7f]*$/.test(text))throw Error('Formula is too long or not text')
 const tokens=text.match(/[0-9]+(?:\.[0-9]+)?|[A-Za-z][A-Za-z0-9_]*|\S/g)||[]
 let i=0,depth=0
 const next=t=>tokens[i]===t&&++i
 function sum(){
  if(++depth>LIMIT.depth)throw Error('Formula is nested too deeply')
  let a=product()
  for(;;){const l=a
   if(next('+')){const r=product();a=s=>l(s)+r(s)}
   else if(next('-')){const r=product();a=s=>l(s)-r(s)}
   else{depth--;return a}}
 }
 function product(){let a=sign();for(;;){const l=a
  if(next('*')){const r=sign();a=s=>l(s)*r(s)}
  else if(next('/')){const r=sign();a=s=>l(s)/r(s)}
  else return a}}
 function sign(){
  if(!next('-'))return power()
  if(++depth>LIMIT.depth)throw Error('Formula is nested too deeply')
  const a=sign();depth--;return s=>-a(s)
 }
 function power(){
  const a=atom();if(!next('^'))return a
  if(++depth>LIMIT.depth)throw Error('Formula is nested too deeply')
  const b=sign();depth--;return s=>Math.pow(a(s),b(s))
 }
 function atom(){
  const t=tokens[i++]
  if(t==='('){const a=sum();if(!next(')'))throw Error('Missing )');return a}
  if(/^\d/.test(t||'')){const n=Number(t);return ()=>n}
  if(own(FUNCS,t)&&next('(')){const f=FUNCS[t],a=sum();if(!next(')'))throw Error('Missing )');return s=>f(a(s))}
  if(names.includes(t))return s=>s[t]
  throw Error('Unknown word in a formula: '+(t??'end'))
 }
 const f=sum();if(i<tokens.length)throw Error('Unexpected '+tokens[i]);return f
}

const inside=(p,v)=>typeof v==='number'&&Number.isFinite(v)&&v>=p.min&&v<=p.max

// Reads one figure of this edition and returns what can be computed from it, or throws with the reason.
export function prepare(d,edition){
 if(d.renderer!=='curve/1')throw Error('This reader cannot draw '+d.renderer)
 if(d.passage!==edition.passage)throw Error('The text changed after this figure was made')
 if(d.term&&!edition.terms.some(t=>t.name===d.term.name&&t.sha===d.term.sha))throw Error('The Lean result changed after this figure was made')
 const ps=Object.entries(d.params),fs=Object.entries(d.functions),x=d.sample.name,n=d.integral.steps
 if(!ps.length||ps.length>LIMIT.params||fs.length>LIMIT.functions)throw Error('Too many inputs or formulas')
 if(!Number.isInteger(n)||n<2||n%2||n>LIMIT.steps)throw Error('The integral needs an even number of steps up to '+LIMIT.steps)
 for(const [name,p] of [...ps,[x,d.sample]])if(!(p.min<p.max)||!(p.step>0)||!inside(p,p.default))throw Error('Bad range for '+name)
 const names=[x,...ps.map(([k])=>k)]
 if(new Set([...names,...fs.map(([k])=>k)]).size!==names.length+fs.length||!['y','dy','k'].every(k=>own(d.functions,k)))throw Error('Bad names in the formulas')
 const run=[]
 for(const [k,text] of fs){run.push([k,compile(text,names)]);names.push(k)}
 const cost=compile(d.integral.of,names)
 const at=(values,sx)=>{const s={...values,[x]:sx};for(const [k,f] of run)s[k]=f(s);return s}
 const integrate=(values,steps)=>{const {min,max}=d.sample,w=(max-min)/steps;let t=0
  for(let i=0;i<=steps;i++)t+=cost(at(values,min+i*w))*(i===0||i===steps?1:i%2?4:2)
  return t*w/3}
 // The same sampled comparison as figures.py: finite values, and a stated derivative that agrees with the slope of its function.
 const cases=ps.reduce((all,[k,p])=>all.flatMap(v=>[p.min,(p.min+p.max)/2,p.max].map(q=>({...v,[k]:q}))),[{}])
 const {min,max}=d.sample,e=(max-min)*1e-5
 for(const v of cases)for(let i=0;i<=PLACES;i++){
  const u=min+(max-min)*i/PLACES,now=at(v,u)
  if(![...run.map(([k])=>now[k]),cost(now)].every(Number.isFinite))throw Error('A formula has no value at '+x+' = '+short(u))
  if(i&&i<PLACES)for(const [g,f] of Object.entries(d.derivatives)){
   const slope=(at(v,u+e)[f]-at(v,u-e)[f])/(2*e)
   if(!(Math.abs(slope-now[g])<=1e-4*(1+Math.abs(now[g]))))throw Error(g+' is not the derivative of '+f+' at '+x+' = '+short(u))
  }
 }
 return {d,x,at,integrate,inputs:{...d.params,[x]:d.sample},defaults:{...Object.fromEntries(ps.map(([k,p])=>[k,p.default])),[x]:d.sample.default},param:ps[0][0]}
}

// A state is the inputs written as h:0.7,x:0.5. It is read only for the figures file it was made with.
export const write=values=>Object.entries(values).map(([k,v])=>k+':'+v).join(',')
export function restore(m,text){
 const pairs=String(text).split(',').map(p=>p.split(':')),v=Object.fromEntries(pairs.map(([k,q])=>[k,/^-?[0-9]+(\.[0-9]+)?$/.test(q)?Number(q):NaN]))
 if(pairs.length!==Object.keys(m.inputs).length)throw Error('The saved state names other inputs')
 for(const [k,p] of Object.entries(m.inputs))if(!own(v,k)||!inside(p,v[k]))throw Error('The saved '+k+' is outside '+p.min+' to '+p.max)
 return v
}

const NS='http://www.w3.org/2000/svg'
const el=(tag,a={},text)=>{const n=document.createElementNS(NS,tag);for(const k in a)n.setAttribute(k,a[k]);if(text!=null)n.textContent=text;return n}
const html=(tag,a={},text)=>{const n=document.createElement(tag);Object.assign(n,a);if(text!=null)n.textContent=text;return n}
const short=v=>(Math.abs(v)<5e-4?0:v).toLocaleString('en',{maximumSignificantDigits:3,useGrouping:false})

function plot({label,xs,ys,X,Y,same,onPick,H=190}){
 const W=360,L=62,R=14,T=12,B=48
 const pad=(Y[1]-Y[0])*.06||1,lo=Y[0]-pad,hi=Y[1]+pad
 const sx=v=>L+(v-X[0])/(X[1]-X[0])*(W-L-R)
 const sy=same?v=>H-B-(v-Y[0])*(W-L-R)/(X[1]-X[0]):v=>H-B-(v-lo)/(hi-lo)*(H-T-B)
 const s=el('svg',{viewBox:`0 0 ${W} ${H}`,role:'img','aria-label':label})
 const ticks=[Y[0],(Y[0]+Y[1])/2,Y[1]]
 for(const t of ticks){s.append(el('line',{x1:L,x2:W-R,y1:sy(t),y2:sy(t),class:'grid'}),el('text',{x:L-6,y:sy(t)+4,'text-anchor':'end'},short(t)))}
 for(const t of [X[0],(X[0]+X[1])/2,X[1]])s.append(el('text',{x:sx(t),y:H-B+18,'text-anchor':'middle'},short(t)))
 s.append(el('text',{x:(L+W-R)/2,y:H-6,'text-anchor':'middle',class:'axis'},xs),el('text',{x:14,y:(T+H-B)/2,transform:`rotate(-90 14 ${(T+H-B)/2})`,'text-anchor':'middle',class:'axis'},ys))
 const extra=el('g'),line=el('path',{class:'line'}),dot=el('circle',{r:5.5,class:'dot'});s.append(extra,line,dot)
 new ResizeObserver(()=>s.style.setProperty('--text',12*W/(s.clientWidth||W)+'px')).observe(s)      // the same letter size at any width
 let down=false
 const pick=e=>{const r=s.getBoundingClientRect(),v=X[0]+((e.clientX-r.left)/r.width*W-L)/(W-L-R)*(X[1]-X[0]);onPick(Math.min(X[1],Math.max(X[0],v)))}
 s.onpointerdown=e=>{down=true;s.setPointerCapture(e.pointerId);pick(e)}
 s.onpointermove=e=>down&&pick(e);s.onpointerup=s.onpointercancel=()=>{down=false}
 return {s,extra,sx,sy,draw(points,p){line.setAttribute('d','M'+points.map(([a,b])=>sx(a).toFixed(1)+' '+sy(b).toFixed(1)).join('L'));dot.setAttribute('cx',sx(p[0]));dot.setAttribute('cy',sy(p[1]))}}
}

export function draw(host,m,{values,onStep=()=>{},onChange=()=>{}}={}){
 const {d,x,param:h}=m,v={...m.defaults,...values},P=d.params[h],S=d.sample,[ax,ay]=d.axes||[x,'y']
 const named=p=>p.label+(p.unit?' ('+p.unit+')':'')
 const ends=d.ends||[]
 const grid=(p,n)=>Array.from({length:n+1},(_,i)=>p.min+(p.max-p.min)*i/n)
 const set=(n,q,p)=>{v[n]=Number(Math.min(p.max,Math.max(p.min,Math.round(q/p.step)*p.step)).toFixed(6));paint()}
 const kAll=grid(P,8).flatMap(q=>grid(S,60).map(u=>m.at({...v,[h]:q},u).k)),yAll=grid(P,8).flatMap(q=>grid(S,60).map(u=>m.at({...v,[h]:q},u).y))
 const costs=grid(P,50).map(q=>[q,m.integrate({...v,[h]:q},d.integral.steps)])
 host.replaceChildren()
 const curve=plot({label:d.alt,xs:ax,ys:ay,X:[S.min,S.max],Y:[Math.min(...yAll),Math.max(...yAll)],same:true,H:350,onPick:q=>set(x,q,S)})
 const bend=plot({label:'Curvature along x',xs:ax,ys:'curvature',X:[S.min,S.max],Y:[Math.min(...kAll),Math.max(...kAll)],onPick:q=>set(x,q,S)})
 const cost=plot({label:d.integral.label+' against '+P.label,xs:named(P),ys:d.integral.label,X:[P.min,P.max],Y:[0,Math.max(...costs.map(c=>c[1]))],onPick:q=>set(h,q,P)})
 const box=(title,kind,p,cls)=>{const f=html('figure',{className:cls}),c=html('figcaption');c.append(html('b',{},title),html('span',{className:'kind'},kind));f.append(c,p.s);return f}
 const controls=html('div',{className:'controls'}),inputs={}
 for(const [n,p] of Object.entries(m.inputs)){const l=html('label'),o=html('output'),r=html('input',{type:'range',min:p.min,max:p.max,step:p.step});r.oninput=()=>set(n,Number(r.value),p);l.append(html('span',{},named(p)),o,r);inputs[n]={o,r};controls.append(l)}
 const reset=html('button',{type:'button'},'Reset');reset.onclick=()=>{Object.assign(v,m.defaults);paint()};controls.append(reset)
 const steps=html('div',{className:'steps'});for(const q of d.steps||[]){const b=html('button',{type:'button'},q.text);b.onclick=()=>{Object.assign(v,q.at);paint();onStep(q)};steps.append(b)}
 if(d.conditions)host.append(html('p',{className:'conditions'},d.conditions))
 const said=html('p',{className:'readout'});said.setAttribute('role','status')
 const plots=html('div',{className:'plots'});plots.append(box('Curve','exact formula',curve,'main'),box('Curvature','exact formula',bend),box(d.integral.label,'numerical',cost))
 host.append(controls,steps,plots,said)
 function paint(){
  const now=m.at(v,v[x]),pts=grid(S,120).map(u=>m.at(v,u))
  curve.draw(pts.map(q=>[q[x],q.y]),[v[x],now.y]);bend.draw(pts.map(q=>[q[x],q.k]),[v[x],now.k])
  const c=m.integrate(v,d.integral.steps),gap=Math.abs(m.integrate(v,2*d.integral.steps)-c);cost.draw(costs,[v[h],c])
  curve.extra.replaceChildren(...[...ends,v[x]].map((e,i)=>{const p=m.at(v,e),w=.13*(S.max-S.min)/Math.hypot(1,p.dy),a=Math.max(S.min,e-w),b=Math.min(S.max,e+w),Y=q=>curve.sy(p.y+(q-e)*p.dy);return el('line',{x1:curve.sx(a),x2:curve.sx(b),y1:Y(a),y2:Y(b),class:i<ends.length?'pinned':'tangent'})}))
  for(const n in inputs){inputs[n].r.value=v[n];inputs[n].o.textContent=short(v[n])}
  said.textContent=`At ${x} = ${short(v[x])}: y ${short(now.y)}, slope ${short(now.dy)}, curvature ${short(now.k)}. ${d.integral.label} ${short(c)}, by Simpson's rule with ${d.integral.steps} steps; doubling them changes it by ${gap<5e-4?'less than 0.001':'about '+gap.toLocaleString('en',{maximumSignificantDigits:1})}.`
  onChange({...v})
 }
 paint();return {values:()=>({...v}),set:q=>{Object.assign(v,q);paint()}}
}

// The Visual tab beside the proof. It keeps the drawing while the statement stays the same; `address` puts the open figure and its inputs in the page's address, so Back, links and saved reviews carry them.
export function figurePanel({config,books,terms,address,openProof,reveal}){
 const $=id=>document.getElementById(id),pin=config.pins?.figures,tabs=$('figureTabs'),host=$('figure'),evidence=$('evidence')
 const loaded=!pin?Promise.resolve([]):fetch('figures.json').then(r=>r.text()).then(async raw=>{
  const doc=JSON.parse(raw);if(await digest(raw)!==pin||doc.schema!=='AtlasFigures/1')throw Error();return doc.figures})
 loaded.catch(()=>{})      // told below, where a reader sees it
 let offered=()=>{};globalThis.bistro?.on('context',()=>offered())      // the host says whether it keeps figures with comments
 let key='',open=false,view=null,chosen=null,scroll=[0,0]
 const said=html('p',{className:'notice'});said.setAttribute('role','status')
 const tell=()=>{if(open)address({figure:chosen.id,at:view?write(view.values()):'',figpin:pin.slice(0,12)});else address({figure:null})}
 function show(on,quiet){
  if(on!==open){scroll[+open]=evidence.scrollTop;open=on}
  $('content').hidden=on;host.hidden=!on
  for(const [id,here] of [['tabProof',!on],['tabVisual',on]]){$(id).setAttribute('aria-selected',String(here));$(id).tabIndex=here?0:-1}
  if(!quiet){evidence.scrollTop=scroll[+on];tell()}
 }
 $('tabProof').onclick=()=>show(false);$('tabVisual').onclick=()=>show(true)
 tabs.onkeydown=ev=>{if(ev.key==='ArrowLeft'||ev.key==='ArrowRight'){show(!open);$(open?'tabVisual':'tabProof').focus()}}
 async function pick(d,all,book,claim,saved){
  chosen=d;view=null;said.textContent=''
  const title=html('h3',{},d.title),area=html('div'),more=html('div',{className:'figureFoot'})
  host.replaceChildren(title,said,area,more)
  if(all.length>1){const list=html('select',{ariaLabel:'Figure'});all.forEach(o=>list.append(html('option',{value:o.id,selected:o===d},o.title)));list.onchange=()=>pick(all.find(o=>o.id===list.value),all,book,claim).then(tell);title.replaceWith(list)}
  try{
   const passage=await passagePin(book+'-'+claim)
   if(chosen!==d)return
   const m=prepare(d,{passage,terms});let values,timer
   if(saved)try{
    if(saved.pin!==pin.slice(0,12))throw Error('The saved state belongs to another version of this figure')
    values=restore(m,saved.at)
   }catch(error){said.textContent=error.message+'. The figure opens at its usual inputs.'}
   const link=html('button',{type:'button',className:'toProof',hidden:true},'See this place in the proof')
   view=draw(area,m,{values,onStep:q=>{link.hidden=!q.route;link.onclick=()=>openProof(terms.findIndex(t=>t.name===d.term.name),q.route)},
    onChange:()=>{clearTimeout(timer);timer=setTimeout(()=>{if(open&&chosen===d&&view)tell()},250)}})
   more.append(link)
   const attach=html('button',{type:'button',className:'attach',hidden:true},'Attach to a comment')
   const offer=()=>{attach.hidden=!globalThis.bistro?.context?.figures}
   const sent=html('span');sent.setAttribute('role','status')
   attach.onclick=()=>{globalThis.bistro.send('figure',{figure:d.id,at:write(view.values()),pin});sent.textContent='Added to your comment.'}
   offered=offer;offer();more.append(attach,sent)
  }catch(error){
   if(chosen!==d)return
   area.replaceChildren(html('p',{className:'withheld'},(error instanceof TypeError?'This figure cannot be read':error.message)+'. The still picture is shown instead.'))
   if(/^[\w-]+(\/[\w-]+)*\.(svg|png|webp)$/.test(d.fallback))area.append(html('img',{src:d.fallback,alt:d.alt}))
  }
  more.append(html('p',{},'Exploring a figure checks nothing and accepts nothing. The proof is on the Proof tab.'))
 }
 return async function(book,claim,args){
  const now=book+'-'+claim,wanted=args.figure&&{id:args.figure,at:args.at,pin:args.figpin}
  if(now===key&&!wanted){if(open)show(false,true);return}
  if(now===key&&chosen?.id===wanted.id&&view&&wanted.at===write(view.values())){show(true,true);return}
  key=now;chosen=view=null;scroll=[0,0];tabs.hidden=true;show(false,true)
  let all
  try{all=await loaded}catch{tabs.after(said);said.textContent='The figures of this edition could not be verified, so none is shown.';return}
  if(key!==now)return
  const statement=books[book].claims.concat(books[book].passages)[claim]
  all=all.filter(d=>d.article===books[book].file&&d.claim===statement.id)
  if(!all.length)return
  tabs.hidden=false
  const d=all.find(o=>o.id===wanted?.id)||all[0]
  await pick(d,all,book,claim,wanted?.at?wanted:null)
  if(key===now&&wanted){show(true,true);reveal()}
 }
}
