import {bracketRoutes} from './bracket-routes.js'
import {crossingExample,crossingEvidence} from './crossing.js'
import {attachPositions,positionButtons} from './positions.js'

export const sha='1563f1ed6866a846125ce3f96ec60ee98c77ce940c0eb18c5848c8f0c24e5f6f'
const combined='AtlasRoots.root_claim'
const bracket='JacobiFull.exact_first_time'
const product='JacobiFull.β_pos_before_p0'
const positive='JacobiFull.J2_pos_before_p0'
const complete='JacobiFull.first_time_complete'
const concrete='JacobiConcrete.first_time_unique'
const stationary='JacobiConcrete.AmplitudeChart.first_stationary_time_unique'
const scale='JacobiConcrete.AmplitudeChart.stationaryVariation_scaled'
const least='JacobiConcrete.FirstRoot.least_stationary_time'

export const steps=[
 ['Locate a root in [p₀, p₁]',
  'Fix 0 < k < 1 and a real phase ψ. The equation J₂(ψ + p, p, k) = 0 has exactly one solution in the closed bracket. Lean applies the left-bracket theorem to cell zero. Both endpoints count.',
  [['First bracket',bracket,'JacobiFull.left_exact_time']]],
 ['Exclude the open interval (0, p₀)',
  'Before p₀, both f₁ and β₁ are negative. Their product β is positive. Together with p > 0 this gives J₂(τ, p, k) > 0 for every phase τ, including τ = ψ + p. This rules out every earlier positive root.',
  [['Sign of f₁',product,'JacobiFull.f1_neg_first'],['Sign of β₁',product,'JacobiFull.β1_neg_Ioc'],
   ['Positive product',positive,product],['Positive determinant',positive,'JacobiFull.J2_pos_of_β_pos']]],
 ['Combine the two intervals',
  'Take any root x in (0, p₁]. If x < p₀, positivity contradicts the equation. Otherwise x lies in the bracket, where uniqueness identifies it with the chosen root. Equality x = p₀ belongs to this second case.',
  [['Bracket root',complete,bracket],['Split at p₀',complete,'lt_or_ge'],['Exclude x < p₀',complete,positive],['Apply to modulus k',concrete,complete]]],
 ['Change from p to physical time',
  'For either rotation sign σ with σ² = 1, the normalized endpoint has a stationary variation at t = 2kp exactly when the scalar equation holds. The proof uses this equivalence in both directions. Since 2k > 0, dividing a candidate time by 2k preserves the interval bounds.',
  [['Scalar uniqueness',stationary,concrete],['Root to variation',stationary,scale,1,2],['Variation to root',stationary,scale,2,2]]],
 ['Why is this the least positive time?',
  'The chosen time is attained in (0, 2kp₁]. Any smaller positive stationary time would lie in this same interval and contradict uniqueness there. This argument allows later stationary times outside the interval.',
  [['Chosen root',least,'JacobiFull.firstRoot_spec'],['Attainment',least,scale],['Unique in the window',least,stationary],['Compare candidates',least,'ExistsUnique.unique']]],
 ['Check the two scalar claims together',
  'New Atlas lemma · For a real phase lift, root_claim pairs the unique bracket root with nonvanishing before p₀. It uses the two original lemmas directly. It makes no claim about cut time.',
  [['Unique in bracket',combined,bracket],['None before',combined,positive]]]
]
export const rootButton='<button class="strategy" data-roots>Why is this the first root? →</button>'

async function packets(){
 const response=await fetch('terms/first-roots.gz')
 if(!response.ok)throw Error('Missing proof bundle')
 const bytes=await new Response(response.body.pipeThrough(new DecompressionStream('gzip'))).arrayBuffer()
 const hash=await crypto.subtle.digest('SHA-256',bytes)
 if(Array.from(new Uint8Array(hash),n=>n.toString(16).padStart(2,'0')).join('')!==sha)
  throw Error('Proof bundle changed')
 return JSON.parse(new TextDecoder().decode(bytes))
}

export function roots(modal,showClause,requested){
 modal('First root · 3.4','<section id="roots"><small>Editorial reading · manuscript lines 483–488 and 506–511 · Human review pending</small>'+
  steps.map(([title,text,links],i)=>'<h3>'+(i+1)+'. '+title+'</h3><p>'+text+'</p>'+
   positionButtons(links,i)+(i===0?
    '<section class="challenge"><b>Does uniqueness inside the bracket alone rule out an earlier root?</b><div><button data-answer="yes">Yes</button> <button data-answer="no">No</button></div><p role="status"></p></section>':'')).join('')+
  '<p><a href="lean/RootControl.lean" target="_blank" rel="noopener">New Lean statement and counterexample ↗</a></p></section>')
 const root=document.getElementById('roots')
 root.onclick=ev=>ev.stopPropagation()
 const example=crossingExample('root-')
 example.querySelector('summary').textContent='Why is there only one root in the bracket?'
 example.querySelector('summary').insertAdjacentHTML('afterend',
  '<p><b>Lemma 3.3 applied here.</b> Fold ψ + p to its distance f(p) from the nearest multiple of 2K. The two signs in ψ + p ≡ ±u(p) give the same test, f(p) = u(p). At p₀ the branch starts at 0, below or on f. At p₁ it reaches K, above or on f. Continuity gives a meeting.</p>'+
  '<p><b>Why only one?</b> For p &lt; q the folded phase gains at most q − p. The branch gains strictly more. Its slope is at least 1, and analyticity and the unbounded slope near p₀ prevent it from staying at 1 on any open interval. So u − f increases strictly and cannot be zero twice. Equal slopes at a single point are harmless.</p>'+
  '<p class="crossingAssumption"><b>What Lean assumes.</b> In <a href="lean/ArticleBridges.lean" target="_blank" rel="noopener">folded_crossing ↗</a>, the strict growth of u − p is supplied by CrossingData.plus_mono. The proof combines it with the phase bound hs. The analytic argument above explains where the paper gets strict growth.</p>'+
  '<p><b>Try a model.</b> Move the phase, then weaken the growth condition. Watch what happens to the set of meetings. The model uses a different bracket from the manuscript.</p>')
 example.querySelector('.crossingAssumption').after(crossingEvidence())
 root.querySelector('.positions').before(bracketRoutes(sha),example)
 for(const b of root.querySelectorAll('[data-answer]'))b.onclick=()=>{
  root.querySelector('.challenge [role=status]').textContent=(b.dataset.answer==='no'?'Correct. ':'Check the interval. ')+
   'The polynomial (x − 1)(x − 2) has exactly one zero in [2, 3], at 2. It also vanishes at 1. This separate Lean example shows why the proof needs another argument before the bracket.'
 }
 let bundle
 attachPositions(root,steps,i=>i===3||i===4?'time':'root',showClause,requested,async(i,j)=>{
  const [,source,name,rank,count]=steps[i][2][j]
  bundle??=packets()
  const z=(await bundle)[source]
  if(z.name!==source)throw Error('Wrong theorem')
  return {z,name,rank,count,sha,scope:'Bundle'}
 })
}
