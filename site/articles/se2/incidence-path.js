import {pairDigest} from './pair-steps.js'
import {binderUses} from './locate.js'
import {follow,escape as e} from './term.js'
import {positionReview,positionVerdict} from './position-reviews.js'

// Consecutive reading stops in paper II. These are editorial connections.
export const stops=[
 {claim:'cor:verified-counts',id:355,sha:'ad22dd7a611a34970fa4cd50cedb6b94410cabbb2c71b479a2de1cbbf36cc6f5',
  uses:[
   ['Interior minimum','Or.inl supplies localMin. Negative curvature would contradict a local minimum, leaving the low-level alternative.'],
   ['High stationary point','Or.inr supplies the height bound and zero derivative. The low-level alternative is impossible, leaving negative curvature.']
  ],
  title:'Start with the sign test',name:'test',depth:2,
  reason:'Assume the sign test at every required point of one maximal component. A dip between two high points would force an interior minimum. The test constrains such minima and gives negative curvature at high stationary points. The count argument uses these restrictions to keep each superlevel set at height ≥ 1 connected.',
  role:'The local minimum and curvature conclusions both use test. This lemma takes the sign test as an input.'},
 {claim:'conj:two-maxima',id:356,sha:'d8c2b445ff29cf79a78a24783b3c1dd6bc0f5c0c30833c570b21eaac462b2d65',
  uses:[['Conditional count','Passing test to component_sign_consequences gives the minimum and curvature conditions used in the count argument.']],
  title:'Keep the conjecture open',name:'test',depth:2,
  reason:'The conditional count starts at level 1. The conjecture also covers level 0 and compares the types and heights of maxima on two intervals. A bound on the number of roots on one interval cannot order the two maxima.',
  role:'The proof passes test to component_sign_consequences. The resulting count and monotonicity cover levels ≥ 1.'},
 {claim:'cor:incidence',id:1638,sha:'89f5a384c0de316a6467d736c8947ae143bb9566d95a15b300fb1fe4f65a5cd3',
  uses:[['Index comparison','Rewriting the peak heights in ordered turns a strict comparison of real levels into an inequality of cell indices.']],
  title:'Use the order of the maxima',name:'ordered',depth:13,
  reason:'At a double hit, substitute M<sub>L</sub> = n − 1 and M<sub>R</sub> = j into M<sub>L</sub> &lt; M<sub>R</sub>. Then j &gt; n − 1 gives j ≥ n because the indices are integers. Lean labels the left level itself n, so its conclusion reads n + 1 ≤ j.',
  role:'The strict comparison enters as ordered. Inspect its use in the index calculation. The proof does not derive the order from the counts.'},
 {claim:'prop:far-incidence',id:567,sha:'5cdb23a6c6179fde02032cc470955d6c4b2a63de5c96e119c67e79563a1acf0d',
  uses:[
   ['Nonzero heading','If the two angles were equal, their squared sines would agree. Applying generic rules this out.'],
   ['Eventual gap','The call to far_peak_index_gap takes generic directly. The resulting bound is only eventual along this ray.']
  ],
  title:'Check the range of the far-field result',name:'generic',depth:4,
  reason:'Fix a direction and heading satisfying the proposition’s restrictions. The far-field argument applies only for sufficiently large radius along this ray. The linked cell-gap bound concerns hits at the two stationary branches. It leaves the general two-maxima problem open.',
  role:'The proof uses generic, the inequality of the two squared sines. The radius is quantified eventually along the chosen ray.'}
]
export function incidenceGuide(book,claim,books,terms){
 const index=claim-31
 if(book!==1||!stops[index]||books[1].sha!=='e9065a352b303960117241373817571653b7a00011860aa3004d1e1c8b164405')return ''
 if(stops.some((stop,k)=>{
  const c=books[1].claims[31+k]
  return c?.id!==stop.claim||!c.ids.includes(stop.id)||terms[stop.id]?.sha!==stop.sha
 }))return ''
 const rows=stops.map((stop,k)=>{
  const title=books[1].claims[31+k].number+' · '+stop.title
  const label=k===index?'<b aria-current="step">'+title+' · Here</b>':
   '<button data-fold="1,'+(31+k)+'">'+title+' →</button>'
  return '<li>'+label+'<p>'+stop.reason+'</p>'+(k===index?
   '<button data-premise>Trace '+stop.name+' in Lean →</button>':'')+'</li>'
 })
 const chart=index===0&&books[1].claims[31].ids.includes(273)&&
  terms[273]?.sha==='3e568de0379b6f753057a1033f134cb902d442249dc29f2aa7eaab6c48825a19'&&
  terms[847]?.sha==='5a17c062fc367ac114d83792a2fda88717a114593d202598a131e211a8ce3e21'&&
  terms[273].links?.value?.[847]==='/body'.repeat(9)+'/fn'.repeat(10)?
  '<p>Where do the two conditions come from? The chart theorem proves the modulus bound using another lemma. It takes the minimum test as an input. Compare arguments 5 and 6 of the count theorem.</p>'+
  '<button data-count-call>Compare the two inputs in Lean →</button>':''
 const pair=index===0&&books[1].claims[31].ids.includes(842)&&terms[842]?.sha===pairDigest?
  '<details><summary>Why does finding two crossings leave a gap?</summary>'+
  '<p>Continuity gives a crossing on either side of a high point. A curve could cross again. The minimum test and modulus bound force every point strictly between two roots above the level for levels ≥ 1. Of three roots, the middle one would violate that inequality.</p>'+
  '<button data-pair>Inspect the three orderings in Lean →</button>'+chart+'</details>':''
 return '<details class="foldPath incidence"><summary>Why the two-maxima conjecture stays open · '+(index+1)+' of 4</summary>'+
  '<small>Editorial reading path · Paper II</small><ol>'+rows.join('')+'</ol>'+pair+
  '<details><summary>Would two roots per level imply the right peak is higher?</summary>'+
  '<p>On two copies of the real line, compare 3 − x² on the left with 2 − x² on the right. Each count drops from two to one to zero as the level rises. The left peak is higher. This tests the counting implication alone. These parabolas are not proposed as endpoint maps.</p></details>'+
  '<details><summary>What does the manuscript report about certification?</summary>'+
  '<p>Lines 2753–2756 report no residual boxes but 15,777 deferred leaves. Lines 2780–2783 still question certification of the assumption. Read the exclusions at lines 2548–2551 alongside those claims. This guide has not replayed the interval certificates. Neither passage supplies the sign test everywhere.</p></details></details>'
}
export function premise(claim){
 const stop=stops[claim-31]
 return {id:stop.id,route:'value'+'/body'.repeat(stop.depth)}
}
export function incidenceLocation(target){
 const index=stops.findIndex(stop=>stop.claim===target.claim&&stop.sha===target.sha)
 if(index<0||typeof target.path!=='string'||!/^value(\/(body|arg|fn|value|expr|domain|type))+$/.test(target.path))return
 return {book:1,claim:index+31,id:stops[index].id,view:'tree',route:target.path}
}

export function premisePositions(z,term,book,lines){
 const index=stops.findIndex(stop=>stop.sha===term.sha)
 if(index<0)return
 const stop=stops[index],binder=premise(index+31).route
 const {node}=follow(z,binder)
 if(z.kind[node]!==6||z.payloads[node].binderName!==stop.name)return
 const hits=binderUses(z,binder)
 const paths=Array.from({length:hits.total},(_,k)=>hits.at(k+1))
 const excerpt=lines.slice(term.at-1,term.at-1+term.quote.split('\n').length).join('\n')
 if(hits.total!==stop.uses.length||excerpt!==term.quote)return
 const targets=paths.map((path,i)=>{
  const [label,explanation]=stop.uses[i]
  return {guide:'incidence',position:stop.claim+'/'+(i+1),claim:stop.claim,
   label:book.claims[index+31].number+' · '+label,explanation:stop.role+' '+explanation,
   reference:stop.name,declaration:z.name,sha:term.sha,manuscript:book.sha,scope:'Packet',clause:'incidence',title:stop.title,
   line:term.at,excerpt,binder,path,node:follow(z,path).node}
 })
 return {stop,binder,paths,targets}
}

export function explainPremise(context,positions,route,requested){
 const {stop,binder,paths,targets}=positions
 if(route!==binder&&!paths.includes(route))return
 const selected=paths.indexOf(route)
 const links=[binder,...paths].map((path,k)=>{
  const label=k?'Use '+k:'Assumption'
  return path===route?'<b aria-current="step">'+label+'</b>':'<button data-route="'+path+'">'+label+'</button>'
 })
 const why=document.createElement('div')
 why.className='why'
 why.innerHTML='<small>Editorial reading · '+stop.name+'</small><p>'+stop.role+'</p>'+links.join(' · ')+
  '<div class="inspection"></div><p><button data-show-premise>Show this assumption in the argument →</button></p>'
 context.append(why)
 const detail=why.querySelector('.inspection')
 if(selected<0){
  detail.innerHTML=targets.map((target,i)=>'<p>Use '+(i+1)+' · '+e(stop.uses[i][0])+
   '<br><small>'+e(positionVerdict(target))+'</small></p>').join('')
 }else{
  const [label,explanation]=stop.uses[selected]
  detail.innerHTML='<p><b>'+e(label)+'</b> · '+e(explanation)+'</p>'
  positionReview(why,targets[selected],requested)
 }
}
