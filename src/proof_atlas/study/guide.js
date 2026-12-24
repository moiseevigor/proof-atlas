byId('condition').textContent='Article, Lean and geometry'
const notes=add(byId('formal'),'section','')
byId('terms').before(notes)
add(notes,'h3','Manuscript lines and formal assumptions')
add(notes,'p','Use these links to inspect each assumption. Check which assumptions apply to the new cases.')
for(const card of data.notes){
  const block=add(notes,'section','')
  add(block,'small',card.article+' · lines '+card.start+'–'+card.end)
  add(block,'pre',card.quote)
  if(card.explanation){
    add(block,'p','Editorial reading · '+card.explanation)
    add(block,'p',card.question)
  }
  const jump=add(block,'button','Inspect '+card.span+' →')
  jump.dataset.note=card.route
  const host=byId('terms').children[card.term]
  const source=host.querySelector('pre')
  const target=[...host.querySelectorAll('button[data-route]')].find(btn=>btn.dataset.route===card.route)
  jump.onclick=()=>{
    target.click()
    let back=host.querySelector('[data-return]')
    if(!back){
      back=add(host,'button','Return to manuscript lines')
      back.dataset.return=''
      source.before(back)
    }
    back.onclick=()=>jump.focus()
    const mark=source.querySelector('mark')
    mark.tabIndex=-1
    mark.focus()
    mark.scrollIntoView({block:'center'})
  }
}
