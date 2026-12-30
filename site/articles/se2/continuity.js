import {fetchTerm} from './term.js'
import {attachPositions,positionButtons} from './positions.js'

const scaled={
 name:'JacobiConcrete.FirstRoot.continuous_scaled',
 sha:'21d7366827540bfdf4cf0bd983ecaee28b496ee4b73fffb282a01720481374d9',
 dep:'isClosedMap_fst_of_compactSpace',
 path:'value/body/body/body/body/body/body/arg/body/body/arg/body/body/arg/body/body/arg/body/body/arg/body/body/arg/body/body/body/body/body/body/body/body/body/body/value/arg/body/body/value/fn/fn/fn/fn/fn/fn/fn'
}
export const circle={
 name:'JacobiConcrete.FirstRoot.continuous_rootOnTurns',
 sha:'281f89b537e86cf73fdd6f57d0d2a2808e676ebe651cbca97a28bbf6fd4e4081',
 dep:scaled.name,path:'value/body/arg/body/arg/fn/arg'
}
export const continuityButton='<button class="strategy" data-continuity>Why is the first root continuous? →</button>'

export const steps=[
 ['Put every root in the same interval',
  'The bracket moves with k. Divide the root p by K(k) to place y = p/K(k) in [1, 2]. Within that window, two weak inequalities, f₁(p) ≥ 0 and α₁(p) ≥ 0, pick out the bracket.',
  [['Identify the bracket','JacobiFull.firstBracket_iff']]],
 ['Identify the graph',
  'Add the equation J₂(ψ + p, p, k) = 0. The chosen root satisfies all three tests. Conversely, uniqueness makes every point passing the tests the chosen root. This is where uniqueness matters.',
  [['Root satisfies the tests','JacobiFull.firstRoot_spec'],['Converse','JacobiFull.firstRoot_eq_iff']]],
 ['Pass to the limit',
  'The three tests are closed conditions because their functions are continuous. In the paper, every convergent subsequence of normalized roots therefore has the same limit. Compactness supplies a convergent subsequence even if we start with a subsequence staying away from that limit. This rules out failure of convergence.',
  [['First inequality','isClosed_le',1],['Second inequality','isClosed_le',2],['Equation','isClosed_eq']]],
 ['See how Lean uses compactness',
  'Lean proves continuity by testing closed sets S of possible normalized values. Intersect the graph with y ∈ S. Its projection onto the parameters is closed because the discarded coordinate lies in the compact interval [1, 2]. That projection is exactly the preimage of S. Multiply by K(k) to recover p.',
  [['Project the closed set',scaled.dep],['Recover the root','div_mul_cancel₀']]],
 ['Translate real phase into turns',
  'The preceding proof already covers the paper’s real phase ψ. The linked theorem goes further. Write ψ = 2K(k)x and identify x with x + 1. Periodicity makes the value independent of the representative. The quotient map transfers continuity to the circle. To return to a real phase, take x = ψ/(2K(k)).',
  [['Use real-phase continuity',scaled.name],['Vary K with k','JacobiConcrete.hasDerivAt_K'],['Pass to the circle','Topology.IsQuotientMap.continuous_iff']]]
]

export function continuity(modal,showClause,requested){
 modal('Joint continuity · 3.4','<section id="continuity"><small>Editorial reading · manuscript lines 516–524 · Human review pending</small>'+
  steps.map(([title,text,links],i)=>'<h3>'+(i+1)+'. '+title+'</h3><p>'+text+'</p>'+
   positionButtons(links,i)).join('')+
  '<h3>Would a closed graph alone suffice?</h3><button data-response="yes">Yes</button> <button data-response="no">No</button>'+
  '<p role="status"></p><a href="lean/ContinuityControl.lean" target="_blank" rel="noopener">Lean checks for the coordinate change and counterexample ↗</a></section>')
 const root=document.getElementById('continuity')
 root.onclick=ev=>ev.stopPropagation()
 for(const b of root.querySelectorAll('[data-response]'))b.onclick=()=>{
  root.querySelector('[role=status]').textContent=(b.dataset.response==='no'?'Correct. ':'Consider unbounded values. ')+
   'Take f(0) = 0 and f(x) = 1/x elsewhere. Its graph is the union of xy = 1 and the origin, both closed. Yet f(1/n) = n for positive n. No bounded window contains these values as the inputs approach zero.'
 }
 attachPositions(root,steps,()=>'continuity',showClause,requested,async(i,j)=>{
  const turns=i===4
  const term=turns?circle:scaled
  const z=await fetchTerm(turns?590:'continuous-scaled',term)
  const [,name,rank=1]=steps[i][2][j]
  return {z,name,rank,count:name==='isClosed_le'?2:1,sha:term.sha}
 })
}
