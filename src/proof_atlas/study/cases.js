const byId=id=>document.getElementById(id)
const data=JSON.parse(byId('data').textContent)
const form=document.querySelector('form')
const answers=data.cards.map(card=>({inputs:card.inputs,initial:['',''],revised:['',''],reasons:{initial:'',revised:''}}))
const labels=['Original','Candidate']
let current=0
let phase='initial'
function add(parent,tag,text){
  const element=document.createElement(tag)
  element.textContent=text
  parent.append(element)
  return element
}
byId('title').textContent=data.title
for(const [i,label] of labels.entries()){
  const group=add(byId('choices'),'fieldset','')
  add(group,'legend',label)
  for(const choice of ['Yes','No','Unsure']){
    const option=add(group,'label','')
    const radio=add(option,'input','')
    Object.assign(radio,{type:'radio',name:'side'+i,value:choice.toLowerCase(),required:true})
    option.append(choice)
  }
}
function show(){
  const revised=phase==='revised'
  const card=data.cards[current]
  const answer=answers[current]
  byId('phase').textContent=revised?'Pass 2 of 2 · Equivalence':'Pass 1 of 2 · Prediction'
  byId('context').textContent=revised
    ?'Lean establishes that each proposition holds exactly when its test passes. Decide again, then explain.'
    :'Use the excerpts and propositions. Choose Unsure if evidence is missing. Lock all predictions before seeing the equivalent tests.'
  byId('count').textContent='Case '+(current+1)+' of '+answers.length
  byId('question').textContent='Input ('+card.inputs.join(', ')+')'
  const evidence=byId('evidence')
  evidence.replaceChildren()
  for(const [i,label] of labels.entries()){
    add(evidence,'h2',label)
    add(evidence,'p',data.passages[i])
    add(evidence,'small','Proposition')
    add(evidence,'pre',card.propositions[i])
    if(revised){
      add(evidence,'small','Equivalent test')
      add(evidence,'pre',card.tests[i])
    }
    for(const radio of form.elements['side'+i])radio.checked=radio.value===answer[phase][i]
  }
  byId('prompt').textContent=revised
    ?'Which condition decides each answer? Explain how the equivalence justifies your decisions and what this case leaves open.'
    :'Explain your predictions. Which facts settle the question, or what information is missing?'
  byId('reason').value=answer.reasons[phase]
  byId('back').disabled=current===0
  byId('next').textContent=current+1<answers.length?'Next case':revised?'Lock answers':'Lock predictions'
  byId('status').textContent=''
}
function save(){
  const answer=answers[current]
  answer[phase]=labels.map((_,i)=>form.elements['side'+i].value)
  answer.reasons[phase]=byId('reason').value.trim()
}
function move(index){
  current=index
  show()
  byId('question').focus({preventScroll:true})
  window.scrollTo(0,0)
}
byId('back').onclick=()=>{save();move(current-1)}
form.onsubmit=event=>{
  event.preventDefault()
  save()
  if(!answers[current].reasons[phase]){
    byId('status').textContent='Explain your decisions before continuing.'
    byId('reason').focus()
    return
  }
  if(current+1<answers.length)return move(current+1)
  if(phase==='initial'){
    phase='revised'
    return move(0)
  }
  const file=JSON.stringify({study:data.study,answers},null,2)
  byId('download').href=URL.createObjectURL(new Blob([file],{type:'application/json'}))
  form.hidden=true
  byId('done').hidden=false
  byId('finished').focus()
}
show()
