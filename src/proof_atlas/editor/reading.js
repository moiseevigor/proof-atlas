'use strict'
const $=id=>document.getElementById(id)
const {edition,schema,prompts}=JSON.parse($('data').textContent)
function add(parent,tag,text=''){
 const el=document.createElement(tag)
 el.textContent=text
 parent.append(el)
 return el
}
const items=prompts.map((p,i)=>{
 const box=add($('items'),'section')
 add(box,'h2','Passage '+(i+1)+' · line '+p.at)
 const excerpt=add(add(box,'label','Select the words that guided you'),'textarea')
 excerpt.readOnly=true
 excerpt.rows=4
 excerpt.value=p.excerpt
 const use=add(box,'button','Use selected words')
 const phrase=add(add(box,'label','Exact words'),'textarea')
 use.onclick=()=>{phrase.value=excerpt.value.slice(excerpt.selectionStart,excerpt.selectionEnd)}
 const target=add(add(box,'label','Comparison'),'select')
 for(const [key,label] of [['','Choose a reading'],['pooled','Pooled'],['common','Common weights'],['each','Every row'],
  ...p.rows.map((row,j)=>[j,p.headers[0]+' · '+row]),['ambiguous','Ambiguous wording'],['other','No suitable formula']]){
  add(target,'option',label).value=key
 }
 const sign=add(add(box,'label','Order'),'select')
 add(sign,'option','Choose the order').value=''
 for(const op of ['<','=','>'])add(sign,'option',p.headers[1]+' '+op+' '+p.headers[2]).value=op
 target.onchange=()=>{
  sign.disabled=['','ambiguous','other'].includes(target.value)
  if(sign.disabled)sign.value=''
 }
 target.onchange()
 const reason=add(add(box,'label','Why did you choose this reading?'),'textarea')
 return ()=>{
  if(!phrase.value.trim()||!p.excerpt.includes(phrase.value))return phrase
  if(!target.value)return target
  if(!sign.disabled&&!sign.value)return sign
  if(!reason.value.trim())return reason
  const key=target.value
  const reading=sign.disabled?key:{target:/^\d+$/.test(key)?Number(key):key,sign:sign.value}
  return {item:p.item,reading,phrase:phrase.value,reason:reason.value.trim()}
 }
})
$('save').onclick=()=>{
 const reviewer=$('code').value.trim()
 if(!reviewer){$('code').focus();$('status').textContent='Enter a reviewer code.';return}
 const answers=items.map(read=>read())
 const index=answers.findIndex(a=>a instanceof HTMLElement)
 if(index>=0){
  const field=answers[index]
  field.focus()
  field.setCustomValidity('Complete passage '+(index+1)+' using an exact excerpt, a reading and a reason.')
  field.reportValidity()
  field.setCustomValidity('')
  return
 }
 const a=document.createElement('a')
 a.href=URL.createObjectURL(new Blob([JSON.stringify({schema,edition,reviewer,answers},null,2)],{type:'application/json'}))
 a.download='readings.json'
 a.click()
 setTimeout(()=>URL.revokeObjectURL(a.href),30000)
 $('status').textContent='Download requested. Keep the file for comparison.'
}
