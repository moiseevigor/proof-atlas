byId('condition').textContent='Article'
document.querySelector('main .hint').textContent='Select all passages needed for your answer. Select again to remove.'
function showCitation(){
  const selected=answers[current].citation??[]
  for(const [i,el] of [...byId('passages').children].entries()){
    el.setAttribute('aria-pressed',String(selected.includes(i)))
  }
  byId('citation').textContent=selected.length?'Citing '+selected.map(i=>i+1).join(', ')+' · View':'Select passages ↑'
}
data.passages.forEach(({quote},i)=>{
  const el=add(byId('passages'),'button','')
  add(el,'span',String(i+1).padStart(2,'0'))
  add(el,'span',quote)
  el.onclick=()=>{
    const chosen=new Set(answers[current].citation)
    if(chosen.has(i))chosen.delete(i)
    else chosen.add(i)
    answers[current].citation=chosen.size?[...chosen].sort((a,b)=>a-b):null
    showCitation()
    byId('status').textContent=''
  }
})
byId('citation').onclick=()=>byId('passages').children[answers[current].citation?.[0]??0].focus()
if(data.edges){
  const nav=document.createElement('nav')
  nav.setAttribute('aria-label','Citation paths')
  byId('passages').after(nav)
  add(nav,'h2','Citation paths')
  add(nav,'p','Follow a citation to read its source. Select the passage itself to cite it.').className='hint'
  const sources=new Map()
  for(const [from,to] of data.edges){
    const link=add(nav,'button',(from+1)+' → '+(to+1))
    link.setAttribute('aria-label','Passage '+(from+1)+' cites '+(to+1))
    link.onclick=()=>byId('passages').children[to].focus()
    if(!sources.has(to))sources.set(to,[])
    sources.get(to).push(from+1)
  }
  if(data.mode==='shared'){
    for(const [to,origins] of sources){
      if(origins.length>1)add(nav,'p','Shared citation · '+origins.join(', ')+' cite passage '+(to+1)+'.')
    }
  }
}

