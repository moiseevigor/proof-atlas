'use strict'
const $=id=>document.getElementById(id)
const {paper,source,modules,archive,generated,tables}=JSON.parse($('payload').textContent)
const claims=paper.statements
const calculations=new Map(Object.entries(generated))
const computed=(c,key)=>calculations.get(c.id)?.keys.includes(key)??false
function inputPlan(){
 const statements=claims.map(c=>{
  const input={...c}
  for(const key of calculations.get(c.id)?.keys||[])delete input[key]
  return input
 })
 return {...paper,statements}
}
const statusText=text=>{$('status').textContent=text}
function add(parent,tag,text=''){
 const el=document.createElement(tag)
 el.textContent=text
 parent.append(el)
 return el
}
function button(parent,text,action){
 const el=add(parent,'button',text)
 el.onclick=action
 return el
}
function bind(el,obj,key,change=()=>{}){
 el.value=obj[key]??''
 el.oninput=()=>{obj[key]=el.value;change()}
 return el
}
function field(parent,obj,key,title,tag='input',change){
 return bind(add(add(parent,'label',title),tag),obj,key,change)
}
function check(parent,other,active,change){
 const title=other.number+' · '+(other.title||'Line '+other.at)
 const label=add(parent,'label')
 label.dataset.ref=other.id
 const box=add(label,'input')
 box.type='checkbox'
 box.checked=active
 box.onchange=()=>change(box.checked)
 label.append(' '+title)
}
function toggle(values,key,enabled){
 return enabled?[...values,key]:values.filter(v=>v!==key)
}
$('source').value=source
$('file').textContent=paper.file+' · SHA-256 '+paper.sha256.slice(0,16)+'…'
for(const key of ['name','question','lead'])bind($(key),paper,key)
const files=new Map(modules.map(m=>[m.module,m]))
let lean
function showFile(name){
 lean=files.get(name)
 $('files').value=name
 $('leanLabel').textContent=name+'.lean · Select a formal passage'
 $('lean').value=lean.text
 $('lean').setSelectionRange(0,0)
 const indirect=lean.imports.filter(key=>!lean.direct.includes(key))
 $('imports').textContent='Direct imports · '+(lean.direct.join(', ')||'none')+
  (indirect.length?' · Through imports · '+indirect.join(', '):'')
}
if(modules.length){
 $('module').hidden=false
 for(const m of modules)add($('files'),'option',m.module+'.lean').value=m.module
 $('files').onchange=()=>showFile($('files').value)
 showFile(claims.filter(c=>c.formal&&!computed(c,'formal')).at(-1)?.formal.module||modules[0].module)
}
function modulePins(){
 const indexed=new Set(claims.flatMap(c=>c.formal&&!computed(c,'formal')?[c.formal.module]:[]))
 const support=new Set([...indexed].flatMap(name=>files.get(name).imports).filter(name=>!indexed.has(name)))
 if(support.size)paper.lean_support=Object.fromEntries([...support].sort().map(key=>[key,files.get(key).sha256]))
 else delete paper.lean_support
 if(modules.length)$('included').textContent='Linked modules · '+([...indexed].join(', ')||'none')+
  ' · Imported helpers included in the plan · '+([...support].join(', ')||'none')
}
const original=claims.slice()
function archiveReferences(card,c){
 if(!archive||!c.formal||!c.rests_on?.length)return
 const panel=add(card,'aside')
 panel.dataset.references=''
 add(panel,'strong','Citations in the archived edition')
 if(archive.terms.length!==claims.filter(s=>s.formal).length||archive.terms.some(t=>{
  const current=claims.find(s=>s.id===t.claim)?.formal
  return current?.name!==t.name||current.module!==t.module
 })){
  add(panel,'p','The theorem selection changed. Rebuild to inspect references.')
  return
 }
 add(panel,'p','Archived occurrences show which declarations appear. Check separately whether they justify the wording. No Lean compilation runs here.')
 for(const id of c.rests_on){
  const target=claims.find(s=>s.id===id)
  const edge=archive.citations.find(e=>original[e.origin]===c&&original[e.target]===target)
  const title=target.number+' · '+(target.formal?.name||target.title)
  if(!edge){
   add(panel,'p',title+' · New citation. Rebuild to inspect it.')
   continue
  }
  const descriptions={direct:'Direct proof reference',indirect:'Indirect proof reference',
   statement:'Statement reference only',absent:'No indexed proof path',unlinked:'Missing formal endpoint',shared:'Same declaration'}
  const steps=[...edge.proof,...edge.statements]
  if(!steps.length){add(panel,'p',title+' · '+descriptions[edge.status]);continue}
  const group=add(panel,'details')
  add(group,'summary',title+' · '+descriptions[edge.status])
  for(const step of steps){
   const from=archive.terms[step.origin],to=archive.terms[step.target]
   add(group,'p',from.name+' → '+to.name)
   add(group,'code',step.route)
   add(group,'p','Packet SHA-256 · '+from.sha)
   button(group,'View '+from.module+'.lean',()=>{showFile(from.module);$('lean').focus()})
  }
 }
 add(panel,'small','Archived index SHA-256 · '+archive.index)
}
const lineAt=offset=>source.slice(0,offset).split('\n').length
$('source').onselect=()=>{
 $('lines').textContent='Lines '+lineAt($('source').selectionStart)+'–'+lineAt(Math.max(0,$('source').selectionEnd-1))
}
function selected(el){
 return el.value.slice(el.selectionStart,el.selectionEnd)
}
function selection(){
 const excerpt=selected($('source'))
 if(!excerpt.trim())return statusText('Select a nonempty passage first.')
 const pos=$('source').selectionStart
 const start=pos===0?0:source.lastIndexOf('\n',pos-1)+1
 const stop=source.indexOf('\n',pos)
 const second=source.indexOf(excerpt,source.indexOf(excerpt,start)+1)
 if(second>=0&&second<(stop<0?source.length:stop))return statusText('This passage repeats on one line. Select more context.')
 return {at:lineAt(pos),excerpt}
}
function nextId(){
 let id=1
 while(claims.some(c=>c.id==='claim-'+id))id++
 return 'claim-'+id
}
function capture(){
 const picked=selection()
 if(!picked)return
 const {at,excerpt}=picked
 const claim={id:nextId(),number:String(claims.length+1),at,excerpt,kind:'observation',title:'',text:'',rests_on:[]}
 claims.push(claim)
 render(claim,true)
 statusText('Captured line '+at+'. Describe what this passage establishes.')
}
$('add').onclick=capture
const picks=new Map()
const roles=[['total','Cohort size'],['first','Positive on first visit'],['second','Positive on second visit']]
for(const [key,title] of roles){
 const row=add($('picks'),'p')
 const pick=button(row,title,()=>{
  const el=$('source'),pos=el.selectionStart,digits=selected(el)
  const start=pos===0?0:source.lastIndexOf('\n',pos-1)+1
  const excerpt=source.slice(start).split('\n')[0]
  if(!/^(0|[1-9][0-9]{0,9})$/.test(digits)||/[\p{L}\p{N}_+−-]$|[0-9][.,/]$/u.test(source.slice(start,pos))||
     /^[\p{L}\p{N}_%]|^[.,/][0-9]/u.test(source.slice(el.selectionEnd))){
   picks.delete(key)
   value.textContent=''
   $('pairPreview').textContent=''
   pairPreview()
   return statusText('Select one whole unsigned integer.')
  }
  const at=lineAt(pos),offset=Array.from(source.slice(start,pos)).length
  picks.set(key,{at,excerpt,offset,digits})
  value.textContent=' '+digits+' · line '+at
  pairPreview()
 })
 pick.dataset.pick=key
 const value=add(row,'span')
}
function pairPreview(){
 $('pairAdd').disabled=true
 const info=$('pairPreview')
 if(picks.size!==3)return
 const selected=roles.map(([role])=>picks.get(role))
 if(new Set(selected.map(p=>p.at+'-'+p.offset)).size<3){
  info.textContent='Choose three separate count locations.'
  return
 }
 const [n,a,b]=selected.map(p=>Number(p.digits))
 if(!n||n>=2**31||Math.max(a,b)>n){
  info.textContent='Both counts must fit a positive cohort smaller than 2³¹.'
  return
 }
 const lo=Math.max(0,a-b),hi=Math.min(a,n-b)
 info.textContent='Arithmetic preview · gains '+(b+lo-a)+'–'+(b+hi-a)+', losses '+lo+'–'+hi+'. Lean has not run.'
 if($('replacements').checked)info.textContent='Arithmetic preview · minimum replacements allowing every matched unit to stay unchanged · '+Math.abs(a-b)+'. Lean has not run.'
 $('pairAdd').disabled=false
}
$('replacements').onchange=pairPreview
$('pairAdd').onclick=()=>{
 const picked=selection()
 if(!picked||$('pairAdd').disabled)return
 const refs=[],paired_counts={}
 for(const [role,title] of roles){
  const {at,excerpt,digits,offset}=picks.get(role)
  let c=claims.find(s=>s.at===at&&s.excerpt===excerpt)
  if(!c){
   c={id:nextId(),number:String(claims.length+1),at,excerpt,title,kind:'observation',text:excerpt,rests_on:[]}
   claims.push(c)
  }
  if(!refs.includes(c.id))refs.push(c.id)
  paired_counts[role]={source:c.id,offset,digits}
 }
 const c={id:nextId(),number:String(claims.length+1),...picked,paired_counts,rests_on:refs,
   kind:'inference',title:'Which changes are possible?',text:$('pairPreview').textContent}
 if($('replacements').checked)c.replacement_sensitivity=true
 claims.push(c)
 calculations.set(c.id,{kind:'preview',keys:['text','proof','limit'],message:c.text})
 render(c)
 $('entry-'+c.id).scrollIntoView({block:'center'})
 statusText('Paired comparison added. Review the passages and compile the exported plan.')
}
function orderPreview(){
 const table=tables[Number($('table').value)]
 const value=$('target').value
 const target=/^[0-9]+$/.test(value)?Number(value):value
 const sign=$('sign').value
 const rows=table.results.slice(0,-2)
 const selected=target==='each'?rows:[target==='pooled'?table.results.at(-2):target==='common'?table.results.at(-1):rows[target]]
 const mismatch=selected.find(row=>row.sign!==sign)
 const witness=mismatch||selected[0]
 const result=mismatch?'Refuted':'Confirmed'
 const detail=!mismatch&&target==='each'?'Every row agrees.':witness.label+' · '+witness.left+' '+witness.sign+' '+witness.right+'.'
 const proposed=$('target').selectedOptions[0].textContent+' · '+$('sign').selectedOptions[0].textContent
 $('preview').textContent=sign?'Arithmetic preview · '+result+'. '+detail+' Lean has not run.':'Choose an ordering to see the exact comparison.'
 $('create').disabled=!sign
 return {table,target,sign,result,detail,proposed}
}
function tableOptions(){
 const table=tables[Number($('table').value)]
 const [,left,right]=table.headers
 const target=$('target'),sign=$('sign')
 target.replaceChildren()
 sign.replaceChildren()
 add(target,'option','Pooled').value='pooled'
 add(target,'option','Every row').value='each'
 add(target,'option','Common weights').value='common'
 table.results.slice(0,-2).forEach((row,i)=>add(target,'option','Row '+(i+1)+' · '+row.label).value=i)
 add(sign,'option','Choose an ordering').value=''
 for(const op of ['<','=','>'])add(sign,'option',left+' '+op+' '+right).value=op
 orderPreview()
}
function createComparison(){
 const picked=selection()
 if(!picked)return
 const {table,target,sign,result,detail,proposed}=orderPreview()
 if(!sign)return
 if(picked.at===table.at&&picked.excerpt===table.excerpt)return statusText('Select the sentence that interprets the table.')
 let reference=claims.find(c=>c.at===table.at&&c.excerpt===table.excerpt)
 if(!reference){
  reference={id:nextId(),number:String(claims.length+1),kind:'observation',at:table.at,excerpt:table.excerpt,
   title:'Counts by '+table.headers[0],text:'Each cell gives a count divided by its total. The columns compare '+table.headers[1]+' and '+table.headers[2]+'.',rests_on:[]}
  claims.push(reference)
 }
 const c={id:nextId(),number:String(claims.length+1),...picked,strata:reference.id,order_claim:{target,sign},
  title:proposed,kind:'inference',text:detail,rests_on:[reference.id]}
 if(target==='common')c.standardize=true
 if(reference.frequencies)c.from_records=true
 calculations.set(c.id,{kind:'preview',keys:['title','kind','text','rests_on'],message:proposed+' · '+result+'. '+detail})
 claims.push(c)
 render(c)
 $('entry-'+c.id).scrollIntoView({block:'center'})
 statusText('Comparison added. Compile the exported plan to check the selected formula in Lean.')
}
if(tables.length){
 $('compare').hidden=false
 tables.forEach((table,i)=>add($('table'),'option','Line '+table.at+' · '+table.headers.join(' / ')).value=i)
 $('table').onchange=tableOptions
 $('target').onchange=orderPreview
 $('sign').onchange=orderPreview
 $('create').onclick=createComparison
 tableOptions()
}
function addSpan(c){
 if(c.formal.module!==lean.module)return statusText('Select a term in '+c.formal.module+'.lean for this claim.')
 const span=selected($('lean'))
 const start=lean.text.indexOf(span)
 if(!span.trim()||start<0||lean.text.indexOf(span,start+1)>=0)return statusText('Select a unique Lean term or binder.')
 for(const item of c.alignment||[]){
  const pos=lean.text.indexOf(item.lean)
  if(start<pos+item.lean.length&&pos<start+span.length)return statusText('Select a term outside the other linked spans.')
 }
 c.alignment??=[]
 c.alignment.push({lean:span,meaning:''})
 render(c)
 statusText('Describe the link. For an outer input type, identify its cited premises.')
}
function formalFields(card,c){
 if(!lean)return
 if(!c.formal){
  button(card,'Link Lean theorem',()=>{
   c.formal={module:lean.module,sha256:lean.sha256,name:'',dependency:''}
   c.alignment=[]
   render(c)
  })
  return
 }
 const box=add(card,'fieldset')
 add(box,'legend',c.formal.module+'.lean')
 button(box,'Show linked source',()=>{showFile(c.formal.module);$('lean').focus()})
 field(box,c.formal,'name','Theorem name','input',()=>{
  for(const panel of document.querySelectorAll('[data-references]'))panel.textContent='The theorem selection changed. Rebuild to inspect references.'
 })
 field(box,c.formal,'dependency','Dependency used in the proof')
 field(box,c,'scope','What Lean proves and assumes','textarea')
 for(const item of c.alignment||[]){
  add(box,'pre',item.lean)
  field(box,item,'meaning','Meaning of this term','textarea')
  const cited=claims.filter(other=>c.rests_on?.includes(other.id))
  if(cited.length)add(box,'small','Only for a complete outer input type, mark the passages that supply it.')
  for(const other of cited){
   check(box,other,item.premises?.includes(other.id)??false,on=>{
    const ids=toggle(item.premises||[],other.id,on)
    if(ids.length)item.premises=ids
    else delete item.premises
   })
  }
  button(box,'Remove term',()=>{c.alignment=c.alignment.filter(i=>i!==item);render(c)})
 }
 button(box,'Add selected Lean term',()=>addSpan(c))
 box.append(' ')
 button(box,'Unlink theorem',()=>{
  if(!confirm('Remove this theorem, scope and all term links from the draft?'))return
  delete c.formal
  delete c.scope
  delete c.alignment
  render(c)
 })
}
function analysisPanel(card,c){
 const derived=calculations.get(c.id)
 if(c.frequencies){
  const csv=add(card,'details')
  add(csv,'summary','Frequency data · '+c.frequencies.file)
  add(csv,'p','SHA-256 · '+c.frequencies.sha256)
  add(csv,'p',c.table.caption)
  add(csv,'pre',[c.table.columns,...c.table.rows].map(row=>row.join(' · ')).join('\n'))
 }
 if(derived?.kind==='preview'){
  add(card,'p',derived.message)
  add(card,'small','Arithmetic preview only. The build will generate the proof and links. Review whether the selected sentence really states this comparison.')
  return
 }
 if(!derived?.source)return
 const panel=add(card,'fieldset')
 panel.dataset.analysis=derived.kind
 add(panel,'legend','Generated result · '+c.formal.name)
 if(c.order_result)add(panel,'p',c.order_result.proposed+' · '+c.order_result.verdict+'. '+c.order_result.detail)
 add(panel,'p','These fields are calculated from the source. The build regenerates them. This preview does not run Lean.')
 for(const [key,title] of [['text','Reading'],['proof','Argument'],['assumptions','Assumptions'],['limit','Limit'],['scope','Formal scope'],['challenge','Question'],['answer','Answer'],['evidence','Evidence']]){
  if(computed(c,key))add(panel,'p',title+' · '+c[key])
 }
 if(computed(c,'rests_on'))add(panel,'p','Uses · '+c.rests_on.map(id=>claims.find(item=>item.id===id).title).join(', '))
 const code=add(panel,'details')
 add(code,'summary','Inspect generated '+c.formal.module+'.lean')
 add(code,'pre',derived.source)
 const links=add(panel,'details')
 add(links,'summary',c.alignment.length+' links to Lean')
 for(const item of c.alignment){
  add(links,'p',item.meaning)
  add(links,'pre',item.lean)
 }
}
function readingOrder(){
 const start=$('start')
 start.replaceChildren()
 add(start,'option','Last passage (automatic)').value=''
 claims.forEach((c,i)=>add(start,'option',c.number+' · '+(c.title||'Line '+c.at)).value=i)
 start.value=paper.start??''
 start.onchange=()=>{
  if(start.value==='')delete paper.start
  else paper.start=Number(start.value)
  render(claims[paper.start??claims.length-1])
 }
}
function render(active,focus=false){
 modulePins()
 readingOrder()
 const cards=$('cards')
 const open=new Set([...cards.querySelectorAll(':scope > details[open]')].map(d=>d.id))
 cards.replaceChildren()
 $('count').textContent=claims.length?claims.length+' passages':'Add observations and premises before the conclusion.'
 for(const [index,c] of claims.entries()){
  const group=paper.groups.find(g=>g[0]===index)
  if(group&&paper.groups.length>1){
   const section=add(cards,'fieldset')
   add(section,'legend','Section starting at passage '+c.number)
   field(section,group,1,'Section title')
   field(section,group,2,'Section introduction','textarea')
  }
  const card=add(cards,'details')
  card.id='entry-'+c.id
  card.open=active===c||open.has(card.id)
  const title=add(card,'summary')
  const update=()=>{title.textContent=c.number+' · '+(c.title||'New passage')+' · line '+c.at}
  update()
  add(card,'pre',c.excerpt)
  const kind=add(add(card,'label','Role'),'select')
  for(const value of new Set(['observation','method','assumption','inference','interpretation','theorem',c.kind]))add(kind,'option',value).value=value
  bind(kind,c,'kind')
  kind.disabled=computed(c,'kind')
  const name=field(card,c,'title','Heading','input',update)
  name.readOnly=computed(c,'title')
  name.onchange=()=>{
   readingOrder()
   for(const label of cards.querySelectorAll('label[data-ref]')){
    if(label.dataset.ref===c.id)label.lastChild.textContent=' '+c.number+' · '+(c.title||'Line '+c.at)
   }
  }
  analysisPanel(card,c)
  for(const [key,label] of [['text','Your reading'],['proof','Argument (optional)'],['limit','What remains open (optional)'],['assumptions','Assumptions'],['evidence','Evidence'],['challenge','Question for the reader'],['answer','Answer']]){
   if(!computed(c,key)&&(['text','proof','limit'].includes(key)||key in c))field(card,c,key,label,'textarea')
  }
  if(claims.length>1&&!computed(c,'rests_on')){
   const cites=add(card,'fieldset')
   add(cites,'legend','Uses these passages')
   for(const other of claims){
    if(c===other)continue
    check(cites,other,c.rests_on?.includes(other.id),on=>{
     if(!on&&Object.values(c.paired_counts||{}).some(p=>p.source===other.id)){
      statusText('Keep the passage supplying this count.')
     }else if(!on&&[c.subsets,c.missed_detections].includes(other.id)){
      statusText('This table supplies the calculation. Keep its citation.')
     }else if(!on&&c.alignment?.some(a=>a.premises?.includes(other.id))){
      statusText('Remove this passage from the linked Lean inputs first.')
     }else c.rests_on=toggle(c.rests_on||[],other.id,on)
     render(c)
    })
   }
  }
  archiveReferences(card,c)
  if(!computed(c,'formal')&&!c.order_claim&&!c.paired_counts)formalFields(card,c)
  card.append(' ')
  button(card,'Remove passage',()=>{
   if(claims.slice(index).some(s=>calculations.has(s.id)&&calculations.get(s.id).kind!=='preview'))return statusText('This position is needed to reproduce a generated result. Keep the passage in this edition.')
   if(paper.groups.length>1&&paper.groups.some((g,j)=>g[0]===index&&(paper.groups[j+1]?.[0]??claims.length)===index+1))return statusText('Keep at least one passage in each section.')
   if(claims.some(other=>other.rests_on?.includes(c.id)))return statusText('Remove citations to this passage first.')
   if(!confirm('Remove this passage and its annotations?'))return
   calculations.delete(c.id)
   claims.splice(index,1)
   for(const g of paper.groups)if(g[0]>index)g[0]--
   if(paper.start===index)delete paper.start
   else if(paper.start>index)paper.start--
   claims.forEach((s,i)=>s.number=String(i+1))
   render()
  })
  if(focus&&c===active)name.focus()
 }
}
function exportFile(filename){
 const link=document.createElement('a')
 link.href=URL.createObjectURL(new Blob([JSON.stringify(inputPlan(),null,2)+'\n'],{type:'application/json'}))
 link.download=filename
 link.click()
 setTimeout(()=>URL.revokeObjectURL(link.href),30000)
}
$('progress').onclick=()=>{
 exportFile('draft.json')
 statusText('Draft exported. Resume with --resume draft.json and the same sources.')
}
function download(){
 if(!paper.name.trim()||!paper.question.trim()||!paper.lead.trim()||!claims.length)return statusText('Supply a title, question, introduction and at least one passage.')
 if(paper.groups.some(g=>!g[1].trim()))return statusText('Supply each section title.')
 const names=new Set()
 for(const c of claims){
  if(!c.title?.trim()||!c.text?.trim())return statusText('Add a heading and reading for passage '+c.number+'.')
  if(c.formal){
   if(!c.formal.name.trim()||!c.formal.dependency.trim()||!c.scope?.trim()||c.alignment?.some(a=>!a.meaning.trim()))return statusText('Complete the Lean fields for passage '+c.number+'.')
   if(names.has(c.formal.name))return statusText('Link each theorem only once.')
   names.add(c.formal.name)
  }
 }
 exportFile('plan.json')
 statusText(names.size||claims.some(c=>c.order_claim||c.paired_counts)?'Plan exported. Keep the original inputs together and rebuild with --compile for trusted sources.':'Plan exported. Use annotate with the original manuscript.')
}
$('save').onclick=download
render(claims[paper.start??claims.length-1])
