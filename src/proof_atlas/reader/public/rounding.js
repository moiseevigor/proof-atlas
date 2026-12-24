import {digest} from './clauses.js'
import {fetchTerm,follow} from './term.js'
import {markerPositions} from './finder.js'

function add(parent,tag,text=''){
 const el=document.createElement(tag)
 el.textContent=text
 parent.append(el)
 return el
}

function decimal(n,places){
 const digits=(n<0n?-n:n).toString().padStart(places+1,'0')
 return (n<0n?'-':'')+(places?digits.slice(0,-places)+'.'+digits.slice(-places):digits)
}

// One slider step is a hundredth of the last printed unit.
export function compareGrid(text,width,offset){
 if(!/^-?[0-9]+(\.[0-9]+)?$/.test(text)||!Number.isInteger(offset)||Math.abs(offset)>100)throw Error()
 const places=text.split('.')[1]?.length||0
 const n=BigInt(text.replace('.',''))
 if(width&&n<0n)throw Error()
 const y=100n*n+BigInt(offset)
 const format=x=>x%10n===0n?decimal(x/10n,places+1):decimal(x,places+2)
 const points=[n-1n,n,n+1n].map(k=>{
  const delta=y-100n*k
  return {label:decimal(k,places),distance:delta<0n?-delta:delta,even:k%2n===0n}
 })
 const nearest=points.filter(p=>points.every(q=>p.distance<=q.distance))
 const allowed=!width||y>=0n
 return {
  points:points.map(p=>({label:p.label,distance:format(p.distance)})),
  value:format(y),allowed,
  closed:allowed?nearest.map(p=>p.label):[],
  even:allowed?nearest.filter(p=>nearest.length===1||p.even).map(p=>p.label):[]
 }
}

function readings(packet,spec,even){
 const suffix='/fn/fn/fn/arg'
 const found=new Map()
 for(const [route,{span}] of markerPositions(packet)){
  if(!route.startsWith('type/')||!route.endsWith(suffix))continue
  const {node,scope}=follow(packet,route.slice(0,-suffix.length))
  const args=[]
  let head=node
  while(packet.kind[head]===5){
   const [fn,arg]=packet.children[head]
   args.push(arg)
   head=fn
  }
  if(packet.payloads[head].name!=='Printed.reported')continue
  const [variable,role,policy,raw]=args
  if(packet.kind[variable]!==0)throw Error()
  const binder=packet.payloads[scope[packet.payloads[variable].index].node].binderName
  if(!/^([cr])(0|[1-9][0-9]*)$/.test(binder)||found.has(binder))throw Error()
  const width=binder[0]==='r'
  const input=spec.inputs[Number(binder.slice(1))]
  const text=width?input.radius:input.center
  let literal=raw
  if(packet.kind[raw]===8){
   const [,value,body]=packet.children[raw]
   if(packet.kind[body]!==0||packet.payloads[body].index!==0)throw Error()
   literal=value
  }
  if(packet.kind[literal]!==9||packet.payloads[literal].value!==text||
     packet.payloads[role].name!=='Bool.'+width||packet.payloads[policy].name!=='Bool.'+even||
     !span.includes('"'+text+'"'))throw Error()
  found.set(binder,{text,width,route,label:input.label+' · '+(width?'half-width':'center')+' '+text})
 }
 if(found.size!==2*spec.inputs.length)throw Error()
 return spec.inputs.flatMap((_,i)=>[found.get('c'+i),found.get('r'+i)])
}

function draw(host,items,even,claim,id,unit){
 host.replaceChildren()
 add(host,'h3','Which decimal is nearest?')
 const select=add(host,'select')
 select.setAttribute('aria-label','Printed value to inspect')
 for(const item of items)add(select,'option',item.label)
 select.selectedIndex=1
 const value=add(host,'output')
 const scale=add(host,'div')
 scale.className='decimalScale'
 const points=[0,1,2].map(()=>add(scale,'span'))
 const slider=add(host,'input')
 Object.assign(slider,{type:'range',min:-100,max:100,step:1,value:50})
 slider.setAttribute('aria-label','Underlying value')
 const controls=add(host,'div')
 controls.className='decimalStops'
 for(const [label,x] of [['Lower tie',-50],['Printed',0],['Upper tie',50]]){
  const button=add(controls,'button',label)
  button.type='button'
  button.onclick=()=>{slider.value=x;update()}
 }
 const result=add(host,'div')
 result.setAttribute('role','status')
 const explanation=add(result,'p')
 const rules=add(result,'dl')
 const outputs=['Both ties allowed','Ties to even'].map((label,i)=>{
  add(rules,'dt',label+(Number(even)===i?' · linked proof':''))
  return add(rules,'dd')
 })
 const link=add(host,'a')
 add(host,'small','The slider explores the rounding rule only. The proof uses the printed input and its stated policy. Moving the slider does not rerun Lean.')
 function update(){
  const item=items[select.selectedIndex]
  const grid=compareGrid(item.text,item.width,Number(slider.value))
  value.textContent='Underlying value '+grid.value+' '+unit
  slider.setAttribute('aria-valuetext',grid.value+' '+unit)
  for(const [i,p] of grid.points.entries()){
   points[i].textContent=p.label
   points[i].toggleAttribute('data-nearest',grid.closed.includes(p.label))
  }
  const [left,center,right]=grid.points
  const neighbor=Number(slider.value)<0?left:right
  explanation.textContent=grid.allowed?
   'Distance to '+center.label+' is '+center.distance+'. Distance to '+neighbor.label+' is '+neighbor.distance+'. '+
   (grid.closed.length===2?'The distances tie. The last digit of '+grid.even[0]+' is even.':
   grid.closed[0]+' is closer.'):'A half-width cannot be negative. Neither rule accepts this value.'
  outputs[0].textContent=grid.closed.join(' or ')||'Excluded'
  outputs[1].textContent=grid.even.join(' or ')||'Excluded'
  link.href='#book=0&claim='+claim+'&mode=lean&id='+id+'&view=tree&route='+item.route
  link.textContent='Inspect '+item.text+' in the Lean statement →'
 }
 if(document.documentElement.dataset.roundingStudy==='reference'){
  slider.disabled=true
  for(const button of controls.children)button.disabled=true
 }
 select.onchange=update
 slider.oninput=update
 update()
 host.dataset.rounding='ready'
}

async function prepare(host,pin,terms,book,index){
 const response=await fetch('bounds.json')
 const raw=await response.text()
 if(!response.ok||await digest(raw)!==pin)throw Error()
 const spec=JSON.parse(raw)
 if(spec.nearest_grid!==true||book.claims[spec.inputs.length].id!=='reportingRule')throw Error()
 const first=spec.tests.findIndex(t=>t.rounding==='nearest-even')
 const id=index===0?1+Math.max(first,0):index
 const test=spec.tests[id-1]
 const claim=spec.inputs.length+id
 const term=terms[id]
 if(!test.decode||!['closed','nearest-even'].includes(test.rounding)||
    book.claims[claim].ids[0]!==id||term.dep!=='reportingRule'||
    term.path!=='value'+term.links.value['0'])throw Error()
 const packet=await fetchTerm(id,term)
 const even=test.rounding==='nearest-even'
 draw(host,readings(packet,spec,even),even,claim,id,spec.unit)
}

export function attachRounding(root,config,terms,book,claim){
 if(!config.pins?.bounds||terms[0]?.name!=='reportingRule'||claim.ids.length!==1)return
 const table=root.querySelector('.prose table')
 if(!table)return
 const host=document.createElement('section')
 host.dataset.rounding='pending'
 host.textContent='Checking the printed inputs against the Lean statement…'
 table.after(host)
 prepare(host,config.pins.bounds,terms,book,claim.ids[0]).catch(()=>{
  host.dataset.rounding='failed'
  host.textContent='Rounding comparison unavailable. Check the input records and proof positions.'
  host.setAttribute('role','alert')
 })
}
