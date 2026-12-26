// A packet can serve several article claims. Its editorial fields belong to the edge.
export function forClaim(book,claim,term,id){
 const edge=claim.correspondences?.find(r=>r.term===id)
 if(!edge)return term
 return {...term,title:edge.title,scope:edge.scope,source:book.file,claim:claim.id,
  quote:edge.quote??'No exact range recorded.',at:edge.first??claim.line,spot:edge.spot??claim.spot,
  fingerprint:edge.fingerprint}
}

export function coverageReport(book,current,{modal,e,action}){
 const levels=['statement','part','ingredient','none']
 const totals=book.coverage
 const edition=book.edition||book.sha
 const claims=book.claims
 const byLabel=new Map(claims.map((x,i)=>[x.id,i]))
 const strongest=(x,item)=>{
  let rank=3
  for(const r of x.correspondences){
   if(r.scopeTypeHash!==r.typeHash||item&&!r.clauses?.includes(item))continue
   const partial=!item&&r.clauses?.length&&r.relation==='statement'
   rank=Math.min(rank,partial?1:levels.indexOf(r.relation))
  }
  return levels[rank]
 }
 const jump=(i,id='')=>action(e(claims[i].number+' · '+claims[i].title)+' →',
  'data-claim-link="'+i+'" data-result="'+id+'"')
 const state=i=>'<b>'+strongest(claims[i])+'</b> '+jump(i)
 const edge=(r,i)=>{
  const review=r.review
  const stale=review&&(review.edition!==edition||review.fingerprint!==r.fingerprint)
  const status=!r.scopeTypeHash?'Unpinned type':r.scopeTypeHash===r.typeHash?'':'Type changed'
  return '<section>'+action(e(r.name),'data-claim-link="'+i+'" data-result="'+r.term+'"')+
   '<p><b>'+e(r.relation)+'</b> · '+(r.first?'L'+r.first+'–'+r.last:'No exact range')+
   (status?' · <b>'+status+'</b>':'')+' · '+e(r.scope)+'</p>'+
   (r.clauses?.length?'<p>Items '+e(r.clauses.join(', '))+'</p>':'')+
   '<p>Assumptions · '+e(r.assumptions?r.assumptions.join(' · ')||'None recorded':'Unassessed')+'</p>'+
   (r.alternatives?.length?'<p>Alternative argument for this claim only (editorial)</p>'+r.alternatives.map(k=>jump(byLabel.get(k))).join(''):'')+
   '<small>'+(review?e([stale?'Stale review':'Review',review.verdict,review.reviewer,review.date,review.edition].join(' · ')):'Unreviewed')+'</small></section>'
 }
 const row=x=>{
  const i=byLabel.get(x.id),target=x.target
  const items=Object.entries(x.clauses||{}).map(([k,[a,b]])=>e(k)+' (L'+a+'–'+b+') '+strongest(x,k))
  return '<details><summary>'+e(x.number+' · '+x.title)+' — '+strongest(x)+' ('+x.ids.length+')</summary>'+
   jump(i)+(target?'<p>Priority '+target.priority+' · target '+e(target.relation+' · '+target.note)+'</p>':'')+
   (items.length?'<p>Items · '+items.join(' / ')+'</p>':'')+
   x.correspondences.map(r=>edge(r,i)).join('')+'</details>'
 }
 const groups=new Map()
 claims.forEach((x,i)=>x.correspondences.forEach(r=>{
  if(!groups.has(r.name))groups.set(r.name,[])
  groups.get(r.name).push([i,r])
 }))
 const views={
  Statements:()=>claims.map(row).join(''),
  Frontier:()=>claims.filter(x=>x.target&&levels.indexOf(strongest(x))>levels.indexOf(x.target.relation))
   .sort((a,b)=>a.target.priority-b.target.priority).map(row).join('')||'No unmet targets.',
  'By theorem':()=>[...groups].sort(([a,x],[b,y])=>y.length-x.length||a.localeCompare(b))
   .map(([name,rows])=>'<details><summary>'+e(name)+' · '+rows.length+'</summary>'+
    rows.map(([i,r])=>jump(i,r.term)+edge(r,i)).join('')+'</details>').join(''),
  Dependencies:()=>claims.map((x,i)=>{
   const direct=Object.keys(x.cites||{}).map(Number)
   const seen=new Set([i,...direct])
   for(const j of seen)for(const k of Object.keys(claims[j].cites||{}))seen.add(+k)
   const gaps=[...seen].filter(j=>j!==i&&strongest(claims[j])!=='statement')
   return '<details '+(i===current?'open':'')+'><summary>'+e(x.number+' · '+x.title)+' — '+gaps.length+' gaps</summary>'+
    '<p>Direct article references</p>'+ (direct.map(state).join('<br>')||'None indexed')+
    '<p>Direct or indirect references without a statement link</p>'+(gaps.map(state).join('<br>')||'None indexed')+'</details>'
  }).join(''),
  'Needs attention':()=>claims.flatMap((x,i)=>x.correspondences.filter(r=>!r.first||r.scopeTypeHash!==r.typeHash||
   r.review&&(r.review.verdict!=='agree'||r.review.fingerprint!==r.fingerprint||r.review.edition!==edition))
   .map(r=>jump(i)+edge(r,i))).join('')||'No flagged links.'
 }
 modal('Article coverage','<div class="coverageReport"><b>'+claims.length+' statements · '+totals.links+' links</b><p>'+
  levels.map(k=>(totals[k]||0)+' '+k).join(' · ')+'</p><p>'+totals.frontier+' of '+totals.selected+' targets unmet · '+
  totals.linkedClauses+'/'+totals.clauses+' items linked · '+totals.missingRange+' missing ranges</p><p>'+
  totals.conditional+' conditional · '+totals.conditionsUnknown+' unassessed · '+(totals['reviews:unreviewed']||0)+' unreviewed</p>'+
  '<small>Edition '+e(edition.slice(0,12))+'. Strongest editorial relation per statement with a matching type. References are citations. Neither measure establishes logical necessity or equivalence.</small>'+
  '<p><label>Show <select id="reportView">'+Object.keys(views).map(k=>'<option>'+k+'</option>').join('')+'</select></label></p>'+
  '<div id="reportRows">'+views.Statements()+'</div></div>')
 const select=document.getElementById('reportView')
 select.onchange=()=>{document.getElementById('reportRows').innerHTML=views[select.value]()}
}

