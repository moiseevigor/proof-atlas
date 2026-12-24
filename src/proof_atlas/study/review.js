const byId=id=>document.getElementById(id)
const {items,sheet}=JSON.parse(byId('data').textContent)
const form=document.querySelector('form')
const fields={
  reasoning:'Does the explanation give a valid chain of reasoning?',
  assumption:'Does it identify the decisive premise or distinction?',
  scope:'Does it state what follows and where the evidence ends?',
  condition_disclosed:'Does the answer disclose the reading condition?'
}
for(const [name,label] of Object.entries(fields)){
  const group=document.createElement('fieldset')
  const title=document.createElement('legend')
  title.textContent=label
  group.append(title)
  for(const answer of ['Yes','No']){
    const option=document.createElement('label')
    const radio=document.createElement('input')
    Object.assign(radio,{type:'radio',name,value:answer,required:true})
    option.append(radio,answer)
    group.append(option)
  }
  byId('fields').append(group)
}
const judgments=items.map(item=>({question:item.question,note:''}))
let index=0
function show(){
  const item=items[index],saved=judgments[index]
  byId('count').textContent='Explanation '+(index+1)+' of '+items.length
  for(const field of ['claim','explanation','rubric'])byId(field).textContent=item[field]
  for(const name of Object.keys(fields)){
    for(const radio of form.elements[name])radio.checked=saved[name]===(radio.value==='Yes')
  }
  byId('note').value=saved.note
  byId('back').disabled=index===0
  byId('next').textContent=index===items.length-1?'Lock review':'Next explanation'
  byId('status').textContent=''
}
function save(){
  const answer=judgments[index]
  for(const key of Object.keys(fields)){
    const value=form.elements[key].value
    if(value)answer[key]=value==='Yes'
  }
  answer.note=byId('note').value.trim()
}
byId('back').onclick=()=>{
  save()
  index--
  show()
  byId('claim').focus()
}
form.onsubmit=event=>{
  event.preventDefault()
  save()
  if(!judgments[index].note){
    byId('status').textContent='Explain the assessment before continuing.'
    return
  }
  if(index+1<items.length){
    index++
    show()
    byId('claim').focus()
    return
  }
  const content=JSON.stringify({sheet,judgments},null,2)
  byId('download').href=URL.createObjectURL(new Blob([content],{type:'application/json'}))
  form.hidden=true
  byId('done').hidden=false
  byId('download').focus()
}
show()
