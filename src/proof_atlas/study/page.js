const byId = id => document.getElementById(id)
const data = JSON.parse(byId('data').textContent)
const form = document.querySelector('form')
const answers = data.questions.map(() => ({citation:null, verdict:'', explanation:''}))
let current = 0

byId('title').textContent = data.title
byId('context').textContent = data.context
byId('condition').textContent = {article:'Article',lean:'Article and Lean',geometry:'Article, Lean and geometry'}[data.mode]
function add(parent,tag,text){
  const element = document.createElement(tag)
  element.textContent = text
  parent.append(element)
  return element
}
/*SELECTOR*/for(const term of data.formal){
  byId('formal').hidden=false
  const host=add(byId('terms'),'section','')
  add(host,'h3',term.name)
  const source=add(host,'pre',term.lean)
  if(term.packet){
    add(host,'p',term.traced
      ? 'Select a source fragment to see its traced position in the compiled expression. The prose still needs review.'
      : 'Select a Lean fragment to explore its proposed position in the compiled expression.')
    const controls=add(host,'div','')
    const context=add(host,'div','')
    context.className='context'
    const diagram=add(host,'div','')
    diagram.className='diagram'
    function inspect(route){
      const target=term.focus.find(f=>f.route===route)
      context.replaceChildren()
      source.textContent=term.lean
      if(target){
        const [before,after]=term.lean.split(target.span)
        source.textContent=before
        add(source,'mark',target.span)
        source.append(after)
        const summary=add(context,'p','')
        summary.setAttribute('role','status')
        const labels=target.frames.map(frame=>frame.label)
        summary.textContent=labels.length
          ? 'Enclosing expressions, outside in. Select one to inspect it.'
          : 'Selected expression at the statement root or under implicit binders.'
        for(const frame of target.frames){
          const button=add(context,'button',frame.label)
          button.dataset.route=frame.route
          button.dataset.kind=frame.kind
        }
      }
      for(const btn of controls.children)btn.setAttribute('aria-pressed',String(btn.dataset.route===route))
      diagram.innerHTML=geometry(term.packet,term,route)
    }
    for(const f of term.focus)add(controls,'button',f.span).dataset.route=f.route
    host.onclick=event=>{
      const btn=event.target.closest('button[data-route]')
      if(!btn)return
      const fromTree=diagram.contains(btn)||context.contains(btn)
      inspect(btn.dataset.route)
      if(fromTree)diagram.querySelector('.active')?.focus()
    }
    inspect('type')
  }
  const info=add(host,'details','')
  add(info,'summary','Packet SHA-256')
  add(info,'code',term.sha)
}
function showQuestion(){
  const answer=answers[current]
  byId('count').textContent='Question '+(current+1)+' of '+answers.length
  byId('question').textContent=data.questions[current]
  for(const radio of form.elements.verdict)radio.checked=radio.value===answer.verdict
/*QUANTITY*/  byId('reason').value=answer.explanation
  byId('back').disabled=current===0
  byId('next').textContent=current===answers.length-1?'Lock answers':'Next question →'
  byId('status').textContent=''
  showCitation()
}
function save(){
  answers[current].verdict=form.elements.verdict.value
  answers[current].explanation=byId('reason').value.trim()
}
byId('back').onclick=()=>{
  save()
  current--
  showQuestion()
  byId('question').focus()
}
form.onsubmit=event=>{
  event.preventDefault()
  save()
  if(answers[current].citation===null){
    byId('status').textContent='Select a passage to cite before continuing.'
    byId('citation').focus()
    return
  }
  if(!answers[current].explanation){
    byId('status').textContent='Add your explanation before continuing.'
    byId('reason').focus()
    return
  }
  if(current+1<answers.length){
    current++
    showQuestion()
    byId('question').focus()
    return
  }
  const file=JSON.stringify({study:data.study,mode:data.mode,answers},null,2)
  byId('download').href=URL.createObjectURL(new Blob([file],{type:'application/json'}))
  for(const el of byId('passages').children)el.disabled=true
  form.hidden=true
  byId('done').hidden=false
  byId('finished').focus()
}
showQuestion()
