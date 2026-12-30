// Display the precomputed exact selections only after checking the archived CSV.
function add(parent,tag,text=''){
 const node=document.createElement(tag)
 node.textContent=text
 parent.append(node)
 return node
}
const percent=n=>Math.floor(n/100)+'.'+String(n%100).padStart(2,'0')+'%'
const opposite=signs=>signs[0]!==signs[1]&&!signs.includes('=')

const list=items=>'['+items.join(', ')+']'

async function verifyCoverage({id,coverage,results,labels},terms){
 const {fetchTerm}=await import('./term.js')
 const {markerPositions}=await import('./finder.js')
 const markers=markerPositions(await fetchTerm(id,terms[id]))
 const full=results.at(-1),n=labels.length
 const order={'<':'.lt','>':'.gt','=':'.eq'}
 const swaps=[]
 let unchanged=0,opposing=0
 for(const [i,row] of results.entries()){
  const indices=labels.flatMap((_,j)=>((i+1)&(1<<j))?[j]:[])
  if(list(indices)!==list(row.indices))throw Error()
  const args=[...row.totals,...row.rates,...row.signs.map(s=>order[s])].join(' ')
  const expected='(cases['+i+']? = some '+list(indices)+' ∧ review '+list(indices)+' '+args+' = true)'
  if(markers.get(row.route)?.span!==expected)throw Error()
  if(opposite(row.signs))opposing++
  if(indices.length===n-1&&list(row.signs)===list(full.signs))unchanged++
  if(row.signs.every((s,j)=>opposite([s,full.signs[j]])))swaps.push(i+1)
 }
 const min=swaps.length?Math.min(...swaps.map(m=>n-results[m-1].indices.length)):null
 const best=swaps.filter(m=>n-results[m-1].indices.length===min)
 if(coverage.swaps!==swaps.length||min!==coverage.minimum||list(best)!==list(coverage.witnesses)||
    unchanged!==coverage.unchanged||opposing!==coverage.opposite)throw Error()
 const spans={
  all:'(∀ s, s ∈ cases ↔ s.Sublist full ∧ s ≠ [])',
  list:'(cases.all (fun s => s != [] && s.all (fun i => i < data.length)) = true)',
  unique:'(cases.Nodup ∧ cases.length = '+results.length+')',
  opposite:'((cases.filter (fun s => opposite (orders s).1 (orders s).2)).length = '+opposing+')',
  unchanged:'(single.length = full.length ∧ (single.filter (fun s => orders s == orders full)).length = '+unchanged+')',
  swaps:'((cases.filter swap).length = '+swaps.length+')',
  bound:'(∀ s, s.Sublist full → s ≠ [] → swap s = true → '+(min??n)+' ≤ full.length - s.length)'
 }
 if(best.length)spans.witnesses='(cases.filter (fun s => swap s && full.length - s.length == '+min+') = '+list(best.map(m=>list(results[m-1].indices)))+')'
 for(const [key,span] of Object.entries(spans)){
  if(markers.get(coverage.proof[key])?.span!==span)throw Error()
 }
}

function overview(host,data,choose){
 const {id,labels,coverage,claim}=data
 const {minimum,unchanged,swaps,witnesses,proof}=coverage
 const section=add(host,'details')
 section.dataset.coverage=''
 add(section,'summary','How many omissions flip both comparisons?')
 add(section,'p','Compare each selection with the full table. Both the pooled order and the common-weight order must switch direction. A tie does not count as a flip.')
 add(section,'p',unchanged+' of '+labels.length+' single omissions preserve both orderings. '+swaps+' selections flip both.')
 if(minimum===null)add(section,'p','No nonempty selection flips both orderings.')
 else{
  add(section,'h4','Fewest rows to remove · '+minimum)
  add(section,'p','Try each minimum removal below. The remaining rows determine the new weights.')
  for(const mask of witnesses){
   const omitted=labels.filter((_,i)=>!(mask&(1<<i)))
   const button=add(section,'button','Remove '+omitted.join(', '))
   button.type='button'
   button.dataset.omit=String(mask)
   button.onclick=()=>choose(mask)
  }
 }
 const checks=add(section,'details')
 add(checks,'summary','Inspect the Lean checks')
 add(checks,'p','A selection lists the retained row indices in table order, starting at zero. The coverage proof includes every nonempty selection. The lower bound rules out fewer omissions.')
 const titles={all:'Every nonempty selection',list:'All row indices are in range',unique:'Count and uniqueness',opposite:'Opposite orders within a selection',unchanged:'Single omissions',swaps:'Flips relative to all rows',bound:'Lower bound on omissions',witnesses:'All minimum removals'}
 for(const key of Object.keys(titles)){
  if(!proof[key])continue
  const link=add(add(checks,'p'),'a',titles[key]+' ↗')
  link.href='#'+new URLSearchParams({book:0,claim,id,mode:'lean',view:'tree',route:proof[key]})
  link.target='_blank'
  link.rel='noopener'
  link.dataset.coverageRoute=key
 }
}

async function display(host,claim,terms){
 const data=JSON.parse(host.dataset.subsets)
 const {headers,labels,records,file,sha,results,id,lines}=data
 if(!/^[a-zA-Z0-9_][a-zA-Z0-9_.-]*\.csv$/.test(file))throw Error()
 if(id!==undefined&&(!claim.ids.includes(id)||terms[id]?.name!=='subsetRates'+data.claim))throw Error()
 const res=await fetch('datasets/'+file)
 if(!res.ok)throw Error()
 const bytes=await res.arrayBuffer()
 const actual=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),b=>b.toString(16).padStart(2,'0')).join('')
 if(sha!==actual)throw Error()
 const full=results.length
 if(full!==2**labels.length-1)throw Error()
 if(data.coverage)await verifyCoverage(data,terms)
 host.replaceChildren()
 add(host,'h3','Which rows should count?')
 add(host,'p','Pooled rates use each group’s own mix. Common weights give both groups the same mix, based on the combined totals of the selected rows.')
 const choices=add(host,'fieldset')
 add(choices,'legend','Include rows from '+headers[0])
 const boxes=labels.map((label,i)=>{
  const item=add(choices,'label')
  const box=add(item,'input')
  box.type='checkbox'
  box.checked=true
  box.value=String(i)
  item.append(label)
  return box
 })
 const reset=add(choices,'button','All rows')
 reset.type='button'
 const output=add(host,'div')
 output.setAttribute('role','status')
 output.setAttribute('aria-live','polite')
 const detail=add(host,'details')
 const summary=add(detail,'summary')
 const rows=add(detail,'div')
 if(data.coverage)overview(host,data,mask=>{
  boxes.forEach((box,i)=>box.checked=Boolean(mask&(1<<i)))
  update()
  output.tabIndex=-1
  output.focus()
  output.scrollIntoView({block:'center'})
 })
 const survey=add(host,'details')
 add(survey,'summary','Across all '+full+' nonempty selections')
 add(survey,'p','The two orderings are strictly opposite in '+results.filter(x=>opposite(x.signs)).length+' selections. Each selection counts once. This count describes the table and has no probability interpretation.')
 const note=id===undefined?'Python computed these comparisons with exact fractions. There is no Lean proof in this edition.':'The link opens the selected comparison in the archived Lean statement. This browser did not recompile it.'
 add(host,'p',note)
 function update(){
  const mask=boxes.reduce((n,box,i)=>n+(box.checked?2**i:0),0)
  output.replaceChildren()
  rows.replaceChildren()
  detail.hidden=!mask
  reset.disabled=mask===full
  if(!mask){
   add(output,'p','Select at least one row to compare rates.')
   return
  }
  const {indices,totals,rates,signs,route}=results[mask-1]
  const [a,b,c,d]=totals
  const total=BigInt(b)+BigInt(d)
  const title=opposite(signs)?'The ordering reverses':signs.includes('=')?'At least one comparison is tied':'The ordering stays the same'
  add(output,'h4',title)
  add(output,'p',indices.map(i=>labels[i]).join(', ')+' · '+total+' observations')
  const table=add(output,'table')
  const head=add(add(table,'thead'),'tr')
  for(const name of ['Mix',headers[1],'Order',headers[2]])add(head,'th',name).scope='col'
  const body=add(table,'tbody')
  for(const [j,label] of ['Pooled','Common'].entries()){
   const row=add(body,'tr')
   add(row,'th',label).scope='row'
   for(const value of [percent(rates[2*j]),signs[j],percent(rates[2*j+1])])add(row,'td',value)
  }
  add(output,'p','Pooled fractions · '+a+'/'+b+' and '+c+'/'+d+'. Order uses exact fractions before rounding.')
  if(id!==undefined){
   const link=add(output,'a','Inspect this selection in Lean ↗')
   link.href='#'+new URLSearchParams({book:0,claim:data.claim,id,mode:'lean',view:'tree',route})
   link.target='_blank'
   link.rel='noopener'
   link.dataset.subsetRoute=route
  }
  summary.textContent='Check weights and '+indices.length*4+' CSV records'
  add(rows,'p','Header · '+lines[0])
  for(const i of indices){
   const [,left,,right]=results[2**i-1].totals
   add(rows,'h4',labels[i]+' · common weight '+(BigInt(left)+BigInt(right))+'/'+total)
   for(const j of records[2*i].concat(records[2*i+1])){
    const line=add(rows,'code',j+' · '+lines[j])
    line.dataset.record=String(j)
   }
  }
 }
 reset.onclick=()=>{for(const box of boxes)box.checked=true;update()}
 choices.onchange=update
 update()
}
export function attachSubsets(root,claim,terms){
 const host=root.querySelector('[data-subsets]')
 if(host)display(host,claim,terms).catch(()=>{
  host.textContent='Selection review unavailable. Check the archived CSV, proof and edition.'
  host.setAttribute('role','alert')
 })
}
