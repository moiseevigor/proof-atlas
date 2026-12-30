import {attachPacketPositions,positionButtons} from './positions.js'

const lower='JacobiFull.firstRoot_lower_iff'
const upper='JacobiFull.firstRoot_upper_iff'
const phase='_private.SE2Conjugate.FirstRootDependence.0.JacobiFull.left_phase'
const range='JacobiFull.first_root_range'
const physical='JacobiConcrete.FirstRoot.physical_extreme_phases'
const times='JacobiConcrete.FirstRoot.physical_range'
const endpoints='e20597e916203c7f8f6f34acea5e5536230ec3d70bc49d4ae5601d56b7dbc008'
export const packets=[
 [598,'db9909d480086fecae78cb0d79bc17ef957205d27cadefee5a13b3b376330fcd',range],
 ['extrema',endpoints,lower],
 ['extrema',endpoints,upper],
 [592,'adc19eb62890cfd84a39322945fed06bdc47a94c03a4e9f22549390dd5fbc77a',physical],
 [593,'5e5c9c7e830b6058d53e2166f5c826b9d608fffe29bea7707becb98cb1d16da4',times]
]
export const steps=[
 ['Which values occur?',
  'Fix k and write K = K(k). Every first root lies in [p₀, p₁]. Conversely, choose any p in that interval. Taking ψ = u(p) − p on the positive branch gives p as the first root. This proves both bounds and attainment. To justify “only”, fix an endpoint and find every phase that produces it.',
  [['Stay in the bracket','JacobiFull.firstRoot_spec'],['Choose a phase','JacobiFull.first_branch_inverse']]],
 ['Minimum · the signs agree',
  'At p₀ the endpoint identity gives u(p₀) = 0. Both branches of ψ + p₀ ≡ ±u(p₀) therefore give ψ ≡ −p₀ modulo 2K. Conversely, every representative −p₀ + 2Kn satisfies the positive branch and gives this root.',
  [['Identify the root','JacobiFull.firstRoot_eq_iff'],['Use both signs',phase],['Evaluate at p₀','SBracket.uu_p0']]],
 ['Maximum · the signs differ by one turn',
  'Here u(p₁) = K. The positive branch gives ψ = K − p₁ + 2Kn. The negative branch gives −K − p₁ + 2Kn = K − p₁ + 2K(n − 1). The two real representatives differ, but define one phase class. Every representative of that class satisfies the positive branch.',
  [['Identify the root','JacobiFull.firstRoot_eq_iff'],['Use both signs',phase],['Evaluate at p₁','SBracket.uu_p1'],['Cast the shift n − 1','Int.cast_sub']]],
 ['Why does the same phase give the extreme time?',
  'Since 0 < k < 1, the multiplier 2k is positive. Equality of times allows cancellation of 2k, reducing each endpoint test to its own root equivalence. The two cancellations have different positions in the proof.',
  [['Nonzero factor','mul_ne_zero'],['Cancel at p₀',"mul_right_inj'",1,2],['Minimum phase',lower],['Cancel at p₁',"mul_right_inj'",2,2],['Maximum phase',upper]]],
 ['What does the time range add?',
  'A time between 2kp₀ and 2kp₁ can be divided by 2k to recover a value in the root interval. The range theorem supplies a phase for that value. This argument alone gives no count of phases.',
  [['Bound a given time','JacobiFull.firstRoot_spec'],['Recover a phase',range]]]
]

export const extremaButton='<button class="strategy" data-extrema>Why only one phase at each end? →</button>'
export function extrema(modal,showClause,requested){
 modal('Extremal phases · 3.4','<section id="extrema"><small>Editorial reading · manuscript lines 491–493 and 512–514</small>'+
  steps.map(([title,text,links],i)=>'<h3>'+(i+1)+'. '+title+'</h3><p>'+text+'</p>'+
   positionButtons(links,i)+(i===0?
    '<section class="challenge"><b>If the range and period 2K are known, must the minimum occur in just one phase class?</b><div><button data-answer="yes">Yes</button> <button data-answer="no">No</button></div><p role="status"></p></section>':'')).join('')+
  '<p><a href="lean/ExtremaControl.lean" target="_blank" rel="noopener">Lean proof of the doubled-phase example ↗</a></p></section>')
 const root=document.getElementById('extrema')
 root.onclick=ev=>ev.stopPropagation()
 for(const b of root.querySelectorAll('[data-answer]'))b.onclick=()=>{
  root.querySelector('.challenge p').textContent=(b.dataset.answer==='no'?'Correct. ':'Try traversing the profile twice. ')+
   'Take g(ψ) = p*(2ψ). Doubling runs through every real argument. The range is unchanged and 2K is still a period, though K is also a period. Both −p₀/2 and −p₀/2 + K give the minimum. Their difference K is not a multiple of 2K because K > 0. This example tests the inference from range and periodicity alone.'
 }
 attachPacketPositions(root,steps,packets,showClause,requested)
}
