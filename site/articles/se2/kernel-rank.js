import {follow} from './term.js'

// Each path is relative to the body of the indicated pinned declaration.
const line='value'+'/body'.repeat(16)
const rank='value'+'/body'.repeat(10)
const sign='value'+'/body'.repeat(15)+'/value/arg/arg'
const chart='JacobiConcrete.AmplitudeChart.'
const packets={
 580:[chart+'first_sheet_kernel_line','41b59ba9fd8ec1232c2e1ea1264213beb731bde4f9284e90a75aefc6ef09cbfb'],
 581:[chart+'first_sheet_rank','b536b8b43ad3772a06fdad9a2a7d28c2a3538ad86e1cce908c722914998242f1']
}
const steps=[
 [580,line+'/arg/body/body/fn/arg/body/fn/arg/body/value/body/body/value'+'/fn'.repeat(7),chart+'paper_kernel_time',
  'Remove time','First variation forces the time component v 0 to vanish. The two angular components are v 1 and v 2.'],
 [580,line+'/fn/arg'+'/fn'.repeat(5),chart+'paper_heading_columns',
  'Read the heading row','Evaluate the derivative on the two angular unit vectors and take the heading component. Their values are the partial derivatives A and B.'],
 [580,sign+'/fn'.repeat(6),'JacobiConcrete.PhysicalFold.signed_first_sheet',
  'Find a nonzero row','On the open first sheet the sign estimate implies BC − AE ≠ 0, where C and E are the two angular derivatives of the reduced equation. Thus the heading row (A, B) is nonzero. This argument alone leaves open whether A itself vanishes. For example, s = −1, A = E = 0 and B = C = 1 give (−s)(BC − AE) = 1. These are scalar values only. The article uses a separate identity to show A ≠ 0.'],
 [580,line+'/arg/body/body/fn/arg/body/fn/arg/body/body/body/fn/arg/fn/arg'+'/fn'.repeat(5),chart+'paper_fixed_time_kernel_iff',
  'Find a nonzero witness','The reduced root gives a Jacobian zero. The reverse implication supplies a nonzero kernel vector w. Containment then gives w = r g with r ≠ 0.'],
 [581,rank+'/arg/body/body/body/body/value'+'/fn'.repeat(10),'LinearMap.finrank_range_add_finrank_ker',
  'Count dimensions','The kernel is the span of one nonzero vector. Rank plus nullity is three, so the range has dimension two.']
]
export function rankStep(index,terms){
 const step=steps[index]
 if(!step)return
 const [id,route,name,title,reason]=step
 const [owner,sha]=packets[id]
 if(terms[id]?.name===owner&&terms[id].sha===sha)return {id,route,name,title,reason}
}
const conditions=[
 [580,sign+'/fn/arg','root','Use the reduced root',
  'The next-to-last argument says the reduced equation vanishes. That places the point on the critical set. It gives no strict bounds on the half-time.'],
 [580,sign+'/arg','interior','Check the open interval',
  'The last argument requires p₀ < t/(2k) < p₁. Neither endpoint satisfies it. Extending the conclusion to a boundary root would require separate evidence.']
]

// Source ranges identify the prose being assessed, including stronger claims.
const time=[344,345,null,';']
const heading=[349,350,'Any row','  The heading']
const signText=[334,338,'On the open first sheet']
const existence=[345,349,'so the kernel','  Any row']
const ranges=[time,heading,signText,existence,[339,341],existence,signText]
export function rankExcerpt(lines,[start,end,from,until]){
 const text=lines.slice(start-1,end).join('\n')
 const left=from?text.indexOf(from):0
 const right=until?text.indexOf(until):text.length
 if(left<0||right<=left)throw Error('Missing kernel passage')
 return text.slice(left,right)
}
export function rankEvidence(z,t){
 const id=Object.keys(packets).find(i=>packets[i][1]===t.sha)
 if(!id||z.name!==packets[id][0]||t.name!==z.name)return
 const selected=[]
 for(const [index,[owner,path,name,title,reason]] of [...steps,...conditions].entries()){
  if(owner!==Number(id))continue
  const {node,scope}=follow(z,path)
  if(index<steps.length){
   if(z.kind[node]!==4||z.payloads[node].name!==name)return
  }else{
   if(z.kind[node]!==0)return
   const binder=scope[z.payloads[node].index]
   if(binder?.path!=='value'+'/body'.repeat(name==='root'?6:7)||z.payloads[binder.node].binderName!==name)return
  }
  selected.push([title,reason,[[name.split('.').at(-1),path]],ranges[index],index<steps.length?index:2])
 }
 return {rank:true,title:'Why is the kernel a line?',
  intro:'The proof uses a nonzero heading row and a nonzero kernel vector. Check which assumptions supply each.',
  note:'Editorial reading of the open first sheet. The sign argument here concerns a determinant. The paper also evaluates a particular heading derivative.',
  steps:selected}
}

export function rankNote(context,caller,evidence,path,guide){
 if(!evidence?.rank||!guide)return
 const current=evidence.steps.find(step=>step[2][0][1]===path)
 if(!current)return
 const box=context.querySelector('.inputTrace .inspection')?.parentElement
 if(!box)return
 const index=current[4]
 if(index===2){
  for(const [title,,[[,route]],,step] of evidence.steps){
   if(step!==index||route===path)continue
   const link=document.createElement('button')
   link.dataset.route=route
   link.textContent=title+' →'
   box.append(link)
  }
 }
 const back=document.createElement('button')
 if(caller?.rankStep===String(index)){
  back.dataset.caller=''
  back.textContent='Return to the kernel line →'
 }else{
  back.dataset.showRank=index
  back.textContent='Show kernel example →'
 }
 box.querySelector('.inspection').after(back)
}

const examples=[
 ['Dependent rows',[2,1],[4,2],'A line','Both rows impose 2x + y = 0. Every multiple of (1, −2) works.'],
 ['Independent rows',[2,1],[1,0],'Only the origin','The second row forces x = 0, then y = 0. The proposed vector (1, −2) passes the first test but fails the second. This map is nonsingular.'],
 ['First row vanishes',[0,0],[2,1],'A line','The first row gives the zero candidate. Use the other coordinate instead. Its row gives (1, −2).'],
 ['Both rows vanish',[0,0],[0,0],'The whole plane','Time still vanishes, but every angular vector works. A nonzero witness alone cannot establish a line.']
]
function plot(rows){
 // A row (a,b) annihilates the direction (b,−a). SVG y increases downward.
 const lines=rows.map(([a,b],i)=>{
  if(!a&&!b)return ''
  const scale=68/Math.max(Math.abs(a),Math.abs(b))
  return '<line x1="'+(-b*scale)+'" y1="'+(-a*scale)+'" x2="'+b*scale+'" y2="'+a*scale+'" stroke="'+(i?'#963e14':'#006859')+'" stroke-width="'+(i?3:6)+'" '+(i?'stroke-dasharray="6 5"':'')+'/>'
 }).join('')
 const [[a,b],[c,d]]=rows
 const intersection=a*d!==b*c?'<circle r="6" fill="#162e39"/>':!lines?'<rect x="-78" y="-70" width="156" height="140" fill="#007462" opacity=".16"/>':''
 return '<svg viewBox="-94 -82 188 164" aria-hidden="true"><path stroke="#92aea7" d="M-78 0H78M0 -70V70"/><text x="81" y="4">x</text><text x="6" y="-68">y</text>'+lines+intersection+'</svg>'
}

// The caller has already checked the proposition and fragment edition.
export function rankGuide(claim,terms){
 const guide=document.createElement('details')
 guide.className='rankGuide'
 guide.innerHTML='<summary>Why is the kernel a line?</summary>'+
  '<p>After removing time, write the angular variation as (x, y). Take A and B to be the derivatives of the heading with respect to ψ and k. The heading row gives Ax + By = 0. If that row is nonzero, every kernel vector lies along (B, −A). Could another coordinate rule out that whole direction?</p>'+
  '<p>Try two angular rows. A row (a, b) imposes ax + by = 0. The kernel consists of the points satisfying both equations.</p>'+
  '<label>Try a linear example<select>'+examples.map(([title],i)=>'<option value="'+i+'">'+title+'</option>').join('')+'</select></label>'+
  '<output aria-live="polite"></output>'+
  '<p><b>What supplies the missing direction?</b> At a conjugate point there is a nonzero kernel vector w. When (A, B) ≠ (0, 0), it lies on the candidate line with direction g = (B, −A), so w = r g for some nonzero r. Linearity gives Dg = 0. Now the entire line belongs to the kernel.</p>'+
  '<p>The article writes g = (B, −A, 0) in angular, angular, time order. Lean puts time first and writes (0, B, −A). The domain has dimension three, so a one-dimensional kernel leaves rank two.</p>'+
  '<p><b>Which derivative is nonzero?</b> A nonzero determinant rules out A = B = 0. It still permits A = 0 with B ≠ 0. The paper goes further by evaluating A directly in equation (12).</p>'+
  '<p><a href="lean/KernelChecks.lean" target="_blank">Separate Lean arguments · angularKernel and rowOfSign ↗</a></p>'
 const select=guide.querySelector('select')
 select.onchange=()=>{
  const [,first,second,result,reason]=examples[select.selectedIndex]
  guide.querySelector('output').innerHTML='<strong>'+result+'</strong>Solid row ('+first.join(', ')+') · dashed row ('+second.join(', ')+')'+plot([first,second])+
   '<span>'+reason+'</span><small>Each line shows the solutions for one row. A zero row allows the entire plane.</small>'
 }
 select.onchange()
 const links=steps.map((_,i)=>rankStep(i,terms))
 if(links.every(step=>step&&claim.ids.includes(step.id))){
  guide.insertAdjacentHTML('beforeend','<p><b>Archived first-sheet argument.</b> These results assume σ² = 1, 0 &lt; k &lt; 1, a root of the reduced equation and p₀ &lt; t/(2k) &lt; p₁. The strict bounds leave the endpoints outside this argument.</p>'+
   links.map(({title},i)=>'<button data-rank-step="'+i+'">'+(i+1)+'. '+title+' →</button>').join(' '))
 }
 return guide
}
