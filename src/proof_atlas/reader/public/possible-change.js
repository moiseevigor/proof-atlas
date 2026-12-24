// Integer units of 10^-12. Only addition, subtraction and comparisons are needed.
const scale=1000000000000n
function parse(text){
 const raw=text.trim().replace('−','-').replace(',','.')
 if(!/^-?[0-9]{1,18}(?:\.[0-9]{1,12})?$/.test(raw))return null
 const [whole,fraction='']=raw.replace('-','').split('.')
 const value=BigInt(whole)*scale+BigInt(fraction.padEnd(12,'0'))
 return raw.startsWith('-')?-value:value
}
function decimal(n){
 const abs=n<0n?-n:n
 const fraction=String(abs%scale).padStart(12,'0').replace(/0+$/,'')
 return (n<0n?'-':'')+String(abs/scale)+(fraction?'.'+fraction:'')
}
export function possibleChange({a,b,l,u,m,v,s,t,q}){
 const z=b-a-q
 const low=s>m-u?s:m-u
 const high=t<v-l?t:v-l
 const tests=[l<=u,m<=v,s<=z,z<=t,m-u<=z,z<=v-l]
 const range=l<=u&&m<=v&&low<=high?[b-a-high,b-a-low]:null
 if(!tests.every(Boolean))return {tests,z,range}
 const e=l>=m-z?l:m-z
 const f=e+z
 return {tests,z,range,witness:{e,f,x:a-e,y:b-f,branch:e===l?6:7}}
}
function exportRecord(data,{z,range,witness}){
 const strings=(obj,keys)=>Object.fromEntries(Array.from(keys,k=>[k,decimal(obj[k])]))
 return {schema:'calibration/1',inputs:strings(data,'ablumvstq'),z:decimal(z),
   interval:range?.map(decimal)??null,witness:witness?strings(witness,'xyef'):null}
}
function add(parent,tag,text=''){
 const el=document.createElement(tag)
 el.textContent=text
 parent.append(el)
 return el
}
export function attachChange(root,claim,terms){
 const host=root.querySelector('[data-change]')
 if(!host)return
 const {paths,values,id,claim:index}=JSON.parse(host.dataset.change)
 if(!claim.ids.includes(id)||terms[id]?.name!=='possibleChange')return
 add(host,'h3','Test a proposed change')
 add(host,'p','Edit the simulated values in one common unit. This calculation runs locally. The links open the general Lean proof. Your edits are not compiled or saved.')
 const fields={}
 for(const [group,keys,labels] of [
  ['Readings','ab',['First','Second']],
  ['First error','lu',['Lower','Upper']],
  ['Second error','mv',['Lower','Upper']],
  ['Change in error','st',['Lower','Upper']],
  ['True change','q',['Proposed']]
 ]){
  const line=add(host,'div')
  line.className='errorRow'
  add(line,'span',group)
  Array.from(keys,(k,i)=>{
   const label=add(line,'label',labels[i]+' · '+k)
   const input=add(label,'input')
   input.setAttribute('aria-label',group+' · '+labels[i]+' · '+k)
   Object.assign(input,{value:values[k],name:k,autocomplete:'off',spellcheck:false})
   fields[k]=input
  })
 }
 const reset=add(host,'button','Reset example')
 const result=add(host,'div')
 result.setAttribute('role','status')
 const checks=add(host,'details')
 add(checks,'summary','Inspect all six inequalities')
 const list=add(checks,'ol')
 const download=add(host,'button','Save inputs and result for Lean')
 const instructions=add(host,'details')
 add(instructions,'summary','Verify these values locally')
 add(instructions,'p','The JSON file records all nine entries, the required error difference, the range and any witness. With Proof Atlas and Lean 4.33.1 installed, run these commands in the download folder.')
 add(instructions,'pre','proof-atlas certify-change calibration.json checked-case\nproof-atlas serve checked-case')
 add(instructions,'p','Choose a fresh output directory for each case. The first command recomputes the numbers and compiles a standalone proof in checked-case/lean/Scenario.lean. The browser does not run Lean.')
 const reasons=['First error range is reversed','Second error range is reversed','Required difference is below the stability floor','Required difference exceeds the stability ceiling','Required difference is too small for the individual limits','Required difference is too large for the individual limits']
 const names=['l ≤ u','m ≤ v','s ≤ z','z ≤ t','m − u ≤ z','z ≤ v − l']
 function link(parent,text,i){
  const a=add(parent,'a',text+' ↗')
  a.href='#'+new URLSearchParams({book:0,claim:index,id,mode:'lean',view:'tree',route:paths[i]})
 }
 function update(){
  result.replaceChildren()
  list.replaceChildren()
  const data={}
  for(const [key,input] of Object.entries(fields)){
   data[key]=parse(input.value)
   input.setAttribute('aria-invalid',String(data[key]===null))
  }
  download.disabled=checks.hidden=Object.values(data).includes(null)
  download.onclick=null
  if(checks.hidden){
   add(result,'p','Enter signed decimals with up to 18 digits before the decimal point and 12 after it.')
   return
  }
  const answer=possibleChange(data)
  const {tests,range,z,witness}=answer
  download.onclick=()=>{
   const blob=new Blob([JSON.stringify(exportRecord(data,answer),null,2)],{type:'application/json'})
   const file=document.createElement('a')
   file.download='calibration.json'
   file.href=URL.createObjectURL(blob)
   file.click()
   setTimeout(()=>URL.revokeObjectURL(file.href),1000)
  }
  add(result,'strong',!range?'Inconsistent limits':witness?'Possible change':'Excluded change')
  if(range){
   const [low,high]=range.map(decimal)
   add(result,'p','Feasible true change · ['+low+', '+high+']. Required error difference z = '+decimal(z)+'.')
  }else add(result,'p','No pair of errors satisfies these limits for any proposed change.')
  if(witness){
   const {e,f,x,y,branch}=witness
   add(result,'p','Choose e = '+decimal(e)+' and f = '+decimal(f)+'. Then x = '+decimal(x)+' and y = '+decimal(y)+'. Their difference y − x is '+decimal(y-x)+'.')
   link(result,branch===6?'Inspect the witness for e = l':'Inspect the witness for e = m − z',branch)
  }
  tests.forEach((pass,i)=>{
   link(add(list,'li'),(pass?'Holds · ':'Fails · ')+names[i],i)
   if(!pass)link(result,reasons[i]+' · '+names[i],i)
  })
 }
 reset.onclick=()=>{for(const key in fields)fields[key].value=values[key];update()}
 host.oninput=update
 update()
}
