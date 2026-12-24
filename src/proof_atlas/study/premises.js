const el=id=>document.getElementById(id)
const data=JSON.parse(el('data').textContent)
const {rows,counts}=data
function add(parent,tag,text){
 const node=document.createElement(tag)
 node.textContent=text
 parent.append(node)
 return node
}
el('overview').textContent=counts.placements+' article placements of '+counts.distinct_inputs+' distinct inputs. '+counts.unreviewed+' placements have no exported review.'
if(counts.guided)add(el('scope'),'p',counts.guided+' guided placements cover '+counts.guided_inputs+' distinct inputs and '+counts.guided_ranges+' manuscript ranges. '+counts.guided_elsewhere+' links refer to another statement.')
el('digest').textContent='Classified report SHA-256 · '+data.report+' · Other review records skipped · '+data.skipped
for(const [i,a] of data.articles.entries()){
 el('article').add(new Option(a.file,String(i)))
 add(el('scope'),'p',a.file+' · '+a.statements+' indexed statements, '+a.unlinked+' without a linked declaration.')
}
const filters=[
 ['All placements',()=>true],
 ['No exported review',r=>!r.selections.length],
 ['Has a review',r=>r.selections.length>0],
 ['Verdicts differ on identical lines',r=>r.disagreement],
 ['Different excerpts',r=>r.different_excerpts],
 ['No passage located',r=>r.missing_search],
 ['No proposed source in report',r=>!r.proposed.length],
 ['Input used in several statements',r=>r.placements.length>1],
 ['Conflict reported',r=>r.selections.some(s=>s.notes.some(n=>n.status==='Conflict'))],
 ['Reading guide',r=>!!r.guide]
]
const size=15
let start=0
function reviewLink(parent,row,text){
 const params=new URLSearchParams({book:row.book,claim:row.claim,id:row.id,mode:'lean',view:'tree',route:row.route,reviewInput:data.report})
 if(row.guide){
  const {key,passage,start,end}=row.guide
  for(const [k,v] of Object.entries({guideKey:key,passage,start,end}))params.set(k,v)
 }
 const link=add(parent,'a',text)
 link.href='reader/#'+params
 link.target='_blank'
 link.rel='noopener'
}
function render(row){
 const card=add(el('list'),'article','')
 add(card,'small',data.articles[row.book].file+' · '+row.number)
 add(card,'h2',row.title)
 add(card,'p',row.declaration)
 const branch=[...row.branch].map(c=>c==='L'?'left':'right')
 if(branch.length)add(card,'small','Conjunct · '+branch.join(' → '))
 if(row.guide){
  const g=row.guide
  add(card,'small','Reading guide · editorial interpretation · '+g.source+' · lines '+g.start+'–'+g.end)
  add(card,'p',g.explanation)
  add(card,'pre',g.quote)
  add(card,'p',g.question)
 }
 add(card,'pre',row.domain).className='domain'
 add(card,'p',row.proposed.length?'Proposed source · '+row.proposed.join(', '):'No proposed source in report')
 const flags=[]
 if(!row.selections.length)flags.push('No exported review')
 if(row.disagreement)flags.push('Verdicts differ on identical lines')
 if(row.different_excerpts)flags.push('Different excerpts')
 if(row.missing_search)flags.push('No passage located in at least one review')
 if(flags.length)add(card,'strong',flags.join(' · '))
 for(const s of row.selections){
  const block=add(card,'details','')
  const label=s.passage===-1?'Search without a match':s.passageId+' · lines '+s.start+'–'+s.end
  add(block,'summary',label+' · '+[...new Set(s.notes.map(n=>n.status))].join(' / '))
  if(s.quote)add(block,'pre',s.quote)
  for(const n of s.notes){
   add(block,'strong',n.status+' · '+n.reviewer)
   add(block,'p',n.reason)
  }
 }
 if(row.placements.length>1){
  const block=add(card,'details','')
  add(block,'summary','Same input in other statements · '+(row.placements.length-1))
  for(const index of row.placements){
   const other=rows[index]
   if(other===row)continue
   const item=data.articles[other.book].file+' · '+other.number+' · '+other.title
   reviewLink(block,other,item+' ↗')
   add(block,'small',other.selections.length?'Exported selections · '+other.selections.length:'No exported review')
  }
 }
 reviewLink(card,row,'Review hypothesis ↗')
}
function update(){
 const b=el('article').value,q=el('query').value.trim().toLowerCase()
 const hits=rows.filter(r=>(!b||String(r.book)===b)&&(!q||[r.number,r.title,r.declaration,r.domain,r.guide?.explanation,r.guide?.question,...r.proposed].join(' ').toLowerCase().includes(q)))
 const filter=Number(el('filter').value)
 for(const [i,[name,test]] of filters.entries()){
  el('filter').options[i].text=name+' ('+hits.filter(test).length+')'
 }
 const matches=hits.filter(filters[filter][1])
 el('prev').disabled=start===0
 el('next').disabled=start+size>=matches.length
 el('status').textContent=matches.length?(start+1)+'–'+Math.min(start+size,matches.length)+' of '+matches.length:'No matching hypotheses'
 el('list').replaceChildren()
 for(const row of matches.slice(start,start+size))render(row)
}
for(const [i,[name]] of filters.entries())el('filter').add(new Option(name,String(i)))
for(const field of ['article','filter','query'])el(field).oninput=()=>{start=0;update()}
if(counts.guided)el('filter').value=String(filters.length-1)
el('prev').onclick=()=>{start-=size;update()}
el('next').onclick=()=>{start+=size;update()}
update()
