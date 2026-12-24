function showCitation(){
  const index = answers[current].citation
  for(const [i,el] of [...byId('passages').children].entries()){
    el.setAttribute('aria-pressed',String(i===index))
  }
  byId('citation').textContent = index===null?'Select a passage ↑':'Citing passage '+(index+1)+' · View'
}
data.passages.forEach(({quote},i)=>{
  const el=add(byId('passages'),'button','')
  add(el,'span',String(i+1).padStart(2,'0'))
  add(el,'span',quote)
  el.onclick=()=>{
    answers[current].citation=i
    showCitation()
    byId('status').textContent=''
    if(matchMedia('(max-width: 800px)').matches)byId('citation').focus()
  }
})
byId('citation').onclick=()=>byId('passages').children[answers[current].citation??0].focus()

