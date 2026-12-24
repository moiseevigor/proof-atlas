function enableStepCitations(){
  document.body.classList.add('study_steps')
  const field=add(form,'fieldset','')
  field.id='steps'
  byId('citation').after(field)
  add(field,'legend','Which Lean steps settle the question?')
  const summary=add(field,'p','')
  summary.setAttribute('role','status')
  const choices=[]
  function action(parent,label,handler){
    const button=add(parent,'button',label)
    button.type='button'
    button.onclick=handler
    return button
  }
  const browse=action(field,'Inspect steps',()=>choices[0].button.focus())
  function choose(value){
    answers[current].steps=value
    byId('status').textContent=''
    refreshSteps()
  }
  const none=action(field,'None apply',()=>choose([]))
  const unsure=action(field,'Unsure',()=>choose('?'))
  function refreshSteps(){
    const selected=answers[current].steps
    const numbers=[]
    for(const item of choices){
      const active=Array.isArray(selected)&&selected.includes(item.position)
      if(active)numbers.push(item.number)
      item.cite.textContent=(active?'Remove step ':'Cite step ')+item.number
      item.cite.setAttribute('aria-pressed',String(active))
      item.cite.disabled=form.hidden
    }
    none.setAttribute('aria-pressed',String(selected?.length===0))
    unsure.setAttribute('aria-pressed',String(selected==='?'))
    summary.textContent=numbers.length?'Citing '+numbers.join(', '):selected==='?'?'Unsure':
      selected?.length===0?'None apply':'Select all decisive steps, or choose an alternative.'
  }
  for(const [i,term] of data.formal.entries()){
    const host=byId('terms').children[i]
    const source=host.querySelector('pre')
    const controls=host.querySelector('div')
    source.before(controls)
    const panel=add(host,'section','')
    source.before(panel)
    action(panel,'Return to question',()=>byId("question").focus())
    const local=[]
    for(const [j,focus] of term.focus.entries()){
      const button=controls.children[j]
      const position={sha:term.sha,route:focus.route}
      const number=choices.length+1
      const text=focus.span.replace(/\s+/g,' ')
      button.textContent=number+' · '+(text.length>52?text.slice(0,51)+'…':text)
      const cite=action(panel,'',()=>{
        const selected=answers[current].steps
        const previous=Array.isArray(selected)?selected:[]
        const next=previous.includes(position)?previous.filter(p=>p!==position):[...previous,position]
        choose(next.length?next:undefined)
      })
      cite.dataset.cite=String(number)
      cite.hidden=true
      const item={button,number,position,cite}
      choices.push(item)
      local.push(item)
    }
    host.addEventListener('click',event=>{
      const target=event.target.closest('button[data-route]')
      if(!target)return
      for(const item of local)item.cite.hidden=item.position.route!==target.dataset.route
      const mark=source.querySelector('mark')
      if(mark)source.scrollTop=mark.getBoundingClientRect().top-source.getBoundingClientRect().top+source.scrollTop-12
    })
  }
  form.addEventListener('submit',event=>{
    if(answers[current].steps===undefined){
      event.preventDefault()
      event.stopImmediatePropagation()
      byId('status').textContent='Cite the decisive steps, select None apply or choose Unsure.'
      browse.focus()
    }
  },true)
  form.addEventListener('submit',refreshSteps)
  byId('back').addEventListener('click',refreshSteps)
  refreshSteps()
}
enableStepCitations()
