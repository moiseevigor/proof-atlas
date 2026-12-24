const byId=id=>document.getElementById(id)
const data=JSON.parse(byId('data').textContent)
const form=document.querySelector('form')
const blank=()=>({verdict:'',entries:['','']})
const answers=data.pairs.map(pair=>({routes:pair.map(item=>item.route),initial:blank(),final:blank(),explanation:''}))
let current=0
let phase='initial'
function add(parent,tag,text){
  const element=document.createElement(tag)
  element.textContent=text
  parent.append(element)
  return element
}
byId('title').textContent=data.title
byId('source').textContent=data.lean
byId('pin').textContent=data.binding.name+' · SHA-256 '+data.binding.sha
function show(){
  const final=phase==='final'
  const nested=final&&data.mode==='nested'
  const answer=answers[current]
  byId('phase').textContent=final?'Pass 2 of 2 · Review':'Pass 1 of 2 · Prediction'
  byId('context').textContent=data.context
  byId('count').textContent='Pair '+(current+1)+' of '+answers.length
  byId('question').textContent=final?'Review the two positions':'Compare the two positions'
  byId('evidence').replaceChildren()
  byId('choices').replaceChildren()
  for(const [i,item] of data.pairs[current].entries()){
    const letter=i===0?'A':'B'
    const card=add(byId('evidence'),'section','')
    add(card,'h2',letter+' · Node '+item.node+' · #'+item.index)
    add(card,'code',item.route)
    const list=add(card,'ol','')
    const label=add(byId('choices'),'label',letter+' · Scope entry')
    const select=add(byId('choices'),'select','')
    select.id=label.htmlFor='entry'+i
    select.required=true
    select.add(new Option('Choose a field',''))
    let depth=0
    for(const [j,c] of item.candidates.entries()){
      const name=c.kind+' '+(c.name||'_')
      const row=add(list,'li','')
      add(row,'span',name)
      add(row,'code',' → '+c.field)
      if(nested){
        const active=c.field==='body'
        row.dataset.scope=active?'inside':'outside'
        row.style.setProperty('--level',Math.min(depth,8))
        add(row,'span',active?' · enters':' · outside')
        if(active)depth++
      }
      select.add(new Option((j+1)+' · '+name+' → '+c.field,c.path+'/'+c.field))
    }
    select.add(new Option('Unsure','?'))
    select.value=answer[phase].entries[i]
  }
  for(const radio of form.elements.verdict)radio.checked=radio.value===answer[phase].verdict
  byId('explain').hidden=!final
  byId('reason').required=final
  byId('reason').value=answer.explanation
  byId('back').disabled=current===0
  byId('next').textContent=current+1<answers.length?'Next pair':final?'Lock answers':'Lock predictions'
  byId('status').textContent=''
}
function save(){
  const answer=answers[current]
  answer[phase]={verdict:form.elements.verdict.value,entries:[byId('entry0').value,byId('entry1').value]}
  if(phase==='final')answer.explanation=byId('reason').value.trim()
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
  if(phase==='final'&&!answers[current].explanation){
    byId('status').textContent='Explain how you reached the decision.'
    byId('reason').focus()
    return
  }
  if(current+1<answers.length)return move(current+1)
  if(phase==='initial'){
    phase='final'
    return move(0)
  }
  const file=JSON.stringify({study:data.study,mode:data.mode,answers},null,2)
  byId('download').href=URL.createObjectURL(new Blob([file],{type:'application/json'}))
  form.hidden=true
  byId('done').hidden=false
  byId('finished').focus()
}
show()
