function add(parent,tag,text=''){
 const el=document.createElement(tag)
 el.textContent=text
 parent.append(el)
 return el
}

async function display(host,claim,terms){
 const {id,claim:index,labels,rows,first,reverse,paths,allocations}=JSON.parse(host.dataset.detections)
 if(!claim.ids.includes(id)||terms[id]?.name!=='missedDetections'+index)throw Error()
 const {fetchTerm}=await import('./term.js')
 const {markerPositions}=await import('./finder.js')
 const markers=markerPositions(await fetchTerm(id,terms[id]))
 const cols=[0,1,2,3].map(i=>rows.map(([,counts])=>counts[i]))
 if(cols.flat().some(n=>!Number.isSafeInteger(n)||n<0))throw Error()
 const totals=cols.map(col=>col.reduce((a,b)=>a+b,0))
 const [a,b,c,d]=totals
 if(b>2147483647||d>2147483647||rows.some(([,v])=>v[0]>v[1]||v[2]>v[3]||!v[1]||!v[3]))throw Error()
 const sums=cols.map((col,i)=>'('+col.join(' + ')+' : Nat) = '+totals[i]).join(' ∧ ')
 const spans=[
  '('+sums+')',
  `((${a} : Nat) * ${d} < ${c} * ${b})`,
  `(∀ m : Nat, (∀ x y : Nat, x ≤ ${b-a} → y ≤ ${d-c} → x ≤ m → (${a}+x)*${d} < (${c}+y)*${b}) ↔ m < ${first})`,
  `((${first} : Nat) ≤ ${b-a} ∧ (${a}+${first})*${d} ${first===reverse?'>':'='} ${c}*${b})`,
  `((${reverse} : Nat) ≤ ${b-a} ∧ (${a}+${reverse})*${d} > (${c}+0)*${b})`,
  `(∀ x y : Nat, x ≤ ${b-a} → y ≤ ${d-c} → (${a}+x)*${d} > (${c}+y)*${b} → ${reverse} ≤ x)`
 ]
 if(allocations){
  for(const col of [0,2]){
   const cells=rows.map(([,v])=>'('+v[col+1]+'-'+v[col]+')')
   rows.forEach(([,v],j)=>{
    const i=2*j+col/2
    const others='['+cells.filter((_,k)=>j!==k).join(', ')+']'
    const capacity=v[col+1]-v[col]
    const rest=totals[col+1]-totals[col]-capacity
    spans.push(`(∀ n${i} k${i} : Nat, canAssign ${others} ${cells[j]} n${i} k${i} ↔ n${i} - ${rest} ≤ k${i} ∧ k${i} ≤ min n${i} ${capacity})`)
   })
  }
 }
 if(paths.length!==spans.length)throw Error()
 if(spans.some((span,i)=>markers.get(paths[i])?.span!==span))throw Error()
 host.replaceChildren()
 add(host,'h3','Keep the observations fixed')
 add(host,'p','Assume every detection is genuine. How many other plots were occupied?')
 const controls=[b-a,d-c].map((max,i)=>{
  const label=add(add(host,'p'),'label',labels[i]+' · missed plots ')
  const count=add(label,'strong')
  label.append(document.createElement('br'))
  const slider=add(label,'input')
  Object.assign(slider,{type:'range',min:0,max,value:0,oninput:update})
  return {slider,count}
 })
 const buttons=add(host,'p')
 for(const [x,title] of [[0,'No misses'],[first-1,'Last guaranteed lead'],[first,'First counterexample'],[reverse,'Reverse order']]){
  if((x===0&&title!=='No misses')||(first===reverse&&title==='Reverse order'))continue
  add(buttons,'button',title).onclick=()=>{
   controls[0].slider.value=x
   controls[1].slider.value=0
   update()
  }
  buttons.append(' ')
 }
 const result=add(host,'p')
 result.setAttribute('role','status')
 function proofLink(parent,text){
  const link=add(parent,'a',text+' ↗')
  link.target='_blank'
  link.rel='noopener'
  return link
 }
 function destination(route){
  return '#'+new URLSearchParams({book:0,claim:index,id,mode:'lean',view:'tree',route})
 }
 const choices=[]
 let select
 if(allocations){
  add(host,'h4','Where could the misses be?')
  add(host,'p','Keep both totals fixed. Choose one row and move its misses within the feasible range. The remaining rows fill in table order.')
  select=add(add(host,'label','Row '),'select')
  rows.forEach(([row],j)=>add(select,'option',row).value=j)
  select.onchange=()=>update()
  labels.forEach(label=>{
   const line=add(host,'p')
   const caption=add(line,'label',label+' · ')
   const value=add(caption,'strong')
   caption.append(document.createElement('br'))
   const slider=add(caption,'input')
   slider.type='range'
   slider.oninput=()=>update(true)
   line.append(' ')
   choices.push({value,slider,link:proofLink(line,'Why these bounds?')})
  })
 }
 const details=add(host,'details')
 details.open=Boolean(allocations)
 add(details,'summary','One possible allocation of misses by row')
 const allocation=add(details,'ul')
 function update(keep=false){
  const remaining=controls.map(({slider,count})=>{
   count.textContent=slider.value+' of '+slider.max
   return Number(slider.value)
  })
  const left=a+remaining[0],right=c+remaining[1]
  const diff=BigInt(left)*BigInt(d)-BigInt(right)*BigInt(b)
  result.textContent='Occupied plots · '+labels[0]+' '+left+'/'+b+(diff<0?' < ':diff>0?' > ':' = ')+labels[1]+' '+right+'/'+d
  allocation.replaceChildren()
  const selected=select?Number(select.value):-1
  choices.forEach(({slider,value,link},i)=>{
   const n=remaining[i]
   const v=rows[selected][1]
   const capacity=v[2*i+1]-v[2*i]
   const rest=totals[2*i+1]-totals[2*i]-capacity
   const low=Math.max(0,n-rest),high=Math.min(n,capacity)
   slider.min=low
   slider.max=high
   if(keep!==true)slider.value=high
   slider.disabled=low===high
   remaining[i]-=Number(slider.value)
   value.textContent=low===high?low+' required':slider.value+' (range '+low+'–'+high+')'
   link.href=destination(paths[6+i*rows.length+selected])
  })
  for(const [j,[row,v]] of rows.entries()){
   const parts=labels.map((label,i)=>{
    const capacity=v[2*i+1]-v[2*i]
    if(j===selected)return label+' '+choices[i].slider.value+' of '+capacity
    const n=Math.min(remaining[i],capacity)
    remaining[i]-=n
    return label+' '+n+' of '+capacity
   })
   add(allocation,'li',row+' · '+parts.join(', '))
  }
 }
 update()
 add(host,'h4','Inspect the aggregate argument in Lean')
 const list=add(host,'ul')
 const titles=['Recorded totals','Observed ordering','Exact guarantee for any cap','First counterexample','Strict reversal','Minimum misses for reversal']
 titles.forEach((text,i)=>{
  proofLink(add(list,'li'),text).href=destination(paths[i])
 })
}

export function attachDetections(root,claim,terms){
 const panel=root.querySelector('[data-paired]')
 if(panel)paired(panel,claim,terms).catch(()=>{
  panel.textContent='Paired survey unavailable. Check the counts and Lean positions.'
  panel.setAttribute('role','alert')
 })
 const host=root.querySelector('[data-detections]')
 if(host)display(host,claim,terms).catch(()=>{
  host.textContent='Survey review unavailable. Check the counts and archived theorem links.'
  host.setAttribute('role','alert')
 })
}

async function paired(host,claim,terms){
 const {id,claim:index,counts,offsets,paths,replacements}=JSON.parse(host.dataset.paired)
 if(!claim.ids.includes(id)||terms[id]?.name!==(replacements?'replacementCounts':'pairedCounts')+index||
    counts.length!==3||counts.some(n=>!Number.isInteger(n)||n<0||n>=2**31))throw Error()
 const [n,a,b]=counts,lo=Math.max(0,a-b),hi=Math.min(a,n-b)
 if(!n||lo>hi||Math.max(a,b)>n)throw Error()
 const {fetchTerm}=await import('./term.js')
 const {markerPositions}=await import('./finder.js')
 const markers=markerPositions(await fetchTerm(id,terms[id]))
 const eq='p + l + g + z = '+n+' ∧ p + l = '+a+' ∧ p + g = '+b
 const tokens=counts.map((v,i)=>'get '+i+' '+offsets[i]+' '+String(v).length).join(', ')
 if(replacements){
  const conditions='p+l+g+z+r='+n+' ∧ p+l+x='+a+' ∧ p+g+y='+b+' ∧ x≤r ∧ y≤r'
  const spans=[
   '(['+tokens+'] = [some '+n+', some '+a+', some '+b+'])',
   `(∀ r t : Nat, r ≤ ${n} → ((∃ p l g z x y : Nat, ${conditions} ∧ l+g=t) ↔ ${a} ≤ ${b}+t+r ∧ ${b} ≤ ${a}+t+r ∧ t+r ≤ ${n} ∧ t ≤ ${a}+${b} ∧ t+${a}+${b} ≤ 2*${n} ∧ (r > 0 ∨ t%2=(${a}+${b})%2)))`,
   `(∀ r : Nat, ∀ d : Int, r ≤ ${n} → ((∃ p l g z x y : Nat, ${conditions} ∧ (g:Int)-l=d) ↔ (↑(${b}-r) : Int) - ↑(min ${a} (${n}-r)) ≤ d ∧ d ≤ (↑(min ${b} (${n}-r)) : Int) - ↑(${a}-r)))`,
   `(∀ r : Nat, r ≤ ${n} → ((∃ p z x y : Nat, p+z+r=${n} ∧ p+x=${a} ∧ p+y=${b} ∧ x≤r ∧ y≤r) ↔ ${Math.abs(a-b)} ≤ r))`,
   `(∀ r l g : Nat, (∃ p z x y : Nat, ${conditions}) ↔ l+g+r ≤ ${n} ∧ l ≤ ${a} ∧ g ≤ ${b} ∧ l+${b} ≤ ${n} ∧ g+${a} ≤ ${n} ∧ ${a}+g ≤ ${b}+l+r ∧ ${b}+l ≤ ${a}+g+r)`
  ]
  if(paths.length!==5||spans.some((s,i)=>markers.get(paths[i])?.span!==s))throw Error()
  return overlapView(host,n,a,b,paths,id,index)
 }
 const t0=b+2*lo-a,t1=b+2*hi-a
 const spans=[
  '(['+tokens+'] = [some '+n+', some '+a+', some '+b+'])',
  '(∀ p l g z : Nat, '+eq+' ↔ '+lo+' ≤ l ∧ l ≤ '+hi+' ∧ p = '+a+' - l ∧ g = '+b+' + l - '+a+' ∧ z = '+(n-b)+' - l)',
  '(∀ g : Nat, (∃ p l z : Nat, '+eq+') ↔ '+(b+lo-a)+' ≤ g ∧ g ≤ '+(b+hi-a)+')',
  '(∀ t : Nat, (∃ p l g z : Nat, '+eq+' ∧ t = l + g) ↔ '+t0+' ≤ t ∧ t ≤ '+t1+' ∧ t % 2 = '+t0%2+')'
 ]
 if(paths.length!==4||spans.some((s,i)=>markers.get(paths[i])?.span!==s))throw Error()
 host.replaceChildren()
 add(host,'h3','Reconstruct a possible survey')
 add(host,'p','Keep both visit totals fixed. '+(lo===hi?'Only one table fits.':'Choose among '+(hi-lo+1)+' possible tables.'))
 const label=add(host,'label','Lost positive status ')
 const slider=add(label,'input')
 Object.assign(slider,{type:'range',min:lo,max:hi,step:1,value:lo,disabled:lo===hi})
 const number=add(add(host,'label',' Exact losses '),'input')
 Object.assign(number,{type:'number',min:lo,max:hi,step:1,value:lo,disabled:lo===hi})
 const table=add(host,'table')
 const header=add(add(table,'thead'),'tr')
 for(const text of ['First visit','Then positive','Then negative','Total'])add(header,'th',text).scope='col'
 const body=add(table,'tbody')
 const status=add(host,'p')
 status.setAttribute('role','status')
 function update(lost){
  body.replaceChildren()
  if(!Number.isInteger(lost)||lost<lo||lost>hi){
   status.textContent='Enter a whole number from '+lo+' to '+hi+'.'
   return
  }
  slider.value=number.value=String(lost)
  const both=a-lost,gained=b-both
  for(const [text,...cells] of [['Positive',both,lost,a],['Negative',gained,n-b-lost,n-a],['Total',b,n-b,n]]){
   const tr=add(body,'tr')
   add(tr,'th',text).scope='row'
   for(const v of cells)add(tr,'td',v)
  }
  status.textContent=gained+' gained, '+lost+' lost, '+(gained+lost)+' changed status.'
 }
 slider.oninput=()=>update(slider.valueAsNumber)
 number.oninput=()=>update(number.valueAsNumber)
 update(lo)
 const list=add(host,'ul')
 ;['Read the three counts in Lean','Check all possible tables','Check the gain range','Check the step of two'].forEach((title,i)=>{
  const link=add(add(list,'li'),'a',title+' →')
  link.href='#'+new URLSearchParams({book:0,claim:index,id,mode:'lean',view:'tree',route:paths[i]})
 })
}

// Construct one joint table for one selected marginal quantity.
export function overlap(n,a,b,r,net){
 if(![n,a,b,r].every(x=>Number.isSafeInteger(x)&&x>=0&&x<2**31)||n===0||Math.max(a,b,r)>n)throw Error()
 const m=n-r
 const low=net?Math.max(0,b-r)-Math.min(a,m):Math.max(0,Math.abs(a-b)-r)
 const high=net?Math.min(b,m)-Math.max(0,a-r):Math.min(m,a+b,2*n-a-b)
 const step=net||r>0?1:2
 function witness(value){
  if(!Number.isInteger(value)||value<low||value>high||(value-low)%step)return null
  let p,l,g
  if(net){
   const u=Math.max(0,a-r,Math.max(0,b-r)-value),v=u+value
   p=Math.min(u,v)
   l=u-p
   g=v-p
  }else{
   p=Math.min(a,b,m-value,Math.floor((a+b-value)/2))
   l=Math.min(value,a-p,value+p+r-b)
   g=value-l
  }
  const z=m-p-l-g,x=a-p-l,y=b-p-g
  if(Math.min(p,l,g,z,x,y)<0||Math.max(x,y)>r||(net?g-l:g+l)!==value)throw Error()
  return {p,l,g,z,x,y}
 }
 function joint(l,g){
  if(![l,g].every(v=>Number.isSafeInteger(v)&&v>=0&&v<=n))return {error:'Use whole counts from 0 to '+n+'.'}
  if(l+g>m)return {error:'Losses and gains exceed the '+m+' matched units.'}
  if(l>a||g>b)return {error:'The proposed changes require more positives than recorded.'}
  if(l+b>n||g+a>n)return {error:'The proposed changes require more negatives than recorded.'}
  const needed=Math.abs((b-a)-(g-l))
  if(needed>r)return {error:'This net change needs at least '+needed+' replacements to explain the totals.'}
  const p=Math.min(a-l,b-g,m-l-g)
  return {p,l,g,z:m-l-g-p,x:a-l-p,y:b-g-p}
 }
 return {low,high,step,witness,joint}
}

function overlapView(host,n,a,b,paths,id,claim){
 host.replaceChildren()
 add(host,'h3','Who was seen twice?')
 add(host,'p','Keep the two positive counts fixed at '+a+' and '+b+'. Each replacement removes one unit and adds another.')
 const slider=add(add(host,'label','Replacements '),'input')
 Object.assign(slider,{type:'range',min:0,max:n,value:0})
 const count=add(add(host,'label',' Exact replacements '),'input')
 Object.assign(count,{type:'number',min:0,max:n,value:0})
 const shortcuts=add(host,'p')
 const gap=Math.abs(a-b)
 for(const r of new Set([0,gap-1,gap,gap+1,n])){
  if(r<0||r>n)continue
  add(shortcuts,'button',String(r)).onclick=()=>update(r)
  shortcuts.append(' ')
 }
 const summary=add(host,'p')
 summary.setAttribute('role','status')
 const controls=add(host,'div')
 const mode=add(add(controls,'label','Choose an outcome '),'select')
 mode.add(new Option('Net change','net'))
 mode.add(new Option('Number changing status','total'))
 mode.add(new Option('Gains and losses together','joint'))
 const single=add(controls,'div')
 const value=add(add(single,'label',' Value '),'input')
 value.type='number'
 const ends=add(single,'p')
 const low=add(ends,'button','Minimum')
 ends.append(' ')
 const high=add(ends,'button','Maximum')
 const pair=add(controls,'div')
 const inputs=['Gains','Losses'].map(label=>{
  const field=add(add(pair,'label',label+' '),'input')
  Object.assign(field,{type:'number',min:0,max:n,step:1})
  return field
 })
 const result=add(controls,'div')
 result.setAttribute('role','status')
 function update(r){
  controls.hidden=!Number.isInteger(r)||r<0||r>n
  if(controls.hidden){
   summary.textContent='Enter a whole number from 0 to '+n+'.'
   return
  }
  slider.value=count.value=String(r)
  const net=overlap(n,a,b,r,true),changes=overlap(n,a,b,r,false)
  const selected=mode.value==='net'?net:changes
  summary.textContent=(n-r)+' matched. Net change (gains minus losses) ranges from '+net.low+' to '+net.high+
   '. The number changing ranges from '+changes.low+' to '+changes.high+
   (changes.step===2?' in steps of two.':' in steps of one.')+
   (r===n?' No units remain for comparison.':r>=gap?' All matched units could have stayed unchanged.':' At least '+changes.low+' must change.')
  Object.assign(value,{min:selected.low,max:selected.high,step:selected.step})
  const draw=row=>{
   result.replaceChildren()
   if(row?.error){add(result,'p',row.error);return}
   if(!row){
    add(result,'p','Choose a whole number from '+selected.low+' to '+selected.high+' in steps of '+selected.step+'.')
    return
   }
   const {p,l,g,z,x,y}=row
   add(result,'strong','One compatible table for the matched units')
   const table=add(result,'table')
   const head=add(add(table,'thead'),'tr')
   for(const text of ['First visit','Then positive','Then negative','Total'])add(head,'th',text).scope='col'
   const body=add(table,'tbody')
   for(const [text,...cells] of [['Positive',p,l,p+l],['Negative',g,z,g+z],['Total',p+g,l+z,n-r]]){
    const tr=add(body,'tr')
    add(tr,'th',text).scope='row'
    for(const cell of cells)add(tr,'td',cell)
   }
   add(result,'p','Matched units · '+g+' gained, '+l+' lost. Net change '+(g-l)+'. Number changing '+(g+l)+'.')
   add(result,'p','First visit only · '+x+' of '+r+' positive. Second visit only · '+y+' of '+r+' positive.')
   add(result,'p','Positive counts · '+(p+l)+' + '+x+' = '+a+' and '+(p+g)+' + '+y+' = '+b+'.')
  }
  pair.hidden=mode.value!=='joint'
  single.hidden=!pair.hidden
  if(!pair.hidden){
   const initial=changes.witness(changes.low)
   inputs[0].value=initial.g
   inputs[1].value=initial.l
   const check=()=>draw(changes.joint(inputs[1].valueAsNumber,inputs[0].valueAsNumber))
   for(const input of inputs)input.oninput=check
   check()
   return
  }
  const choose=v=>{value.value=String(v);draw(selected.witness(v))}
  low.onclick=()=>choose(selected.low)
  high.onclick=()=>choose(selected.high)
  value.oninput=()=>draw(selected.witness(value.valueAsNumber))
  choose(mode.value==='net'&&a>b?net.high:selected.low)
 }
 slider.oninput=()=>update(slider.valueAsNumber)
 count.oninput=mode.onchange=()=>update(count.valueAsNumber)
 const study=document.documentElement.dataset.overlapStudy
 if(study&&n===250&&a===191&&b===104){
  mode.value='joint'
  update(gap)
  const note=add(host,'p','The drop of 87 can come entirely from the ponds seen once. With 86 replacements, at least one matched pond must lose ice. With 88, one could even gain ice while none lose it. Each extra replacement also leaves one fewer pond available to change.')
  slider.parentElement.before(note)
  if(study==='reference'){
   for(const field of host.querySelectorAll('input,button,select'))field.disabled=true
  }
 }else update(0)
 const list=add(host,'ul')
 ;['Source counts','All possible change counts','Net change bounds','When can all matched units stay unchanged?','Which gains and losses can coexist?'].forEach((label,i)=>{
  add(add(list,'li'),'a',label+' →').href='#'+new URLSearchParams({book:0,claim,id,mode:'lean',view:'tree',route:paths[i]})
 })
}
