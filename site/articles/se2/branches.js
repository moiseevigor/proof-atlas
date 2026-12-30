import {attachPacketPositions,positionButtons} from './positions.js'

const inverse='JacobiFull.first_branch_inverse'
const pair='JacobiFull.first_phase_pair'
const phasePair=[596,'5f4a908efc519e947e69e2c7d1e1b5331a9c5ba832ec293b4a8fbc506bfd135a',pair]
export const packets=[
 [594,'3dd61feec53209af95dde66db3bef10561e958d27badb0298bee2342a94ef166',inverse],
 phasePair,phasePair,
 [595,'54a0ed011eba09600d219fb377e0f92ec1b4c2fda93193c910e92987ba375c6e','JacobiFull.first_phase_count']
]

export const steps=[
 ['Fix the root and ask for its phases',
  'For a fixed modulus 0 < k < 1, each phase ψ has one first root. Now reverse the question. Fix p in [p₀, p₁]. Which phases give that p? On this bracket the first-root test reduces to the determinant equation. Inverting the squared elliptic sine gives ψ + p ≡ ±u(p) modulo 2K.',
  [['First-root test','JacobiFull.firstRoot_eq_iff'],['Zero determinant','SBracket.J2_eq_zero_iff'],['Invert the integral','SBracket.Finv_spec'],['Recover both signs','SBracket.sn_sq_eq_iff']]],
 ['Forward · exclude every other phase',
  'Start with p*(ψ) = p. The forward implication gives an integer n and one of two formulas for ψ. The term 2Kn vanishes on the phase circle. Every possible phase therefore belongs to the pair u(p) − p and −u(p) − p, taken modulo 2K.',
  [['Root → one of two signs',inverse,1,3],['Remove whole turns','AddCircle.coe_eq_zero_iff']]],
 ['Reverse · supply each phase',
  'Start with either formula and choose n = 0. Lean uses the reverse implication twice, once with the left alternative for +u and once with the right alternative for −u. Each representative has first root p. Together with the forward step this gives the entire set of phase classes.',
  [['Positive branch → root',inverse,2,3],['Negative branch → root',inverse,3,3]]],
 ['When do two signs give two classes?',
  'At p₀ the two values agree since u = 0. At p₁ their difference is 2K, one turn. In the interior, strict increase of the positive branch from each end gives 0 < u < K. Both representatives lie in [−K − p, K − p), an interval of one turn. Equality on the circle would force equality there, contradicting u > 0.',
  [['Start with the pair',pair],['One full turn','AddCircle.coe_period'],['Compare with p₀','SBracket.psiP_strictMono',1,2],['Compare with p₁','SBracket.psiP_strictMono',2,2],['One representative per class','AddCircle.coe_eq_coe_iff_of_mem_Ico'],['Count two','Set.ncard_pair']]]
]

function phaseDiagram(){
 return '<figure class="phaseCircle"><figcaption>Translate by p so the two phases become +u and −u. One turn is 2K. The slider varies u/K directly, without estimating u from p.</figcaption>'+
  '<svg viewBox="0 0 280 178" aria-hidden="true"><circle cx="140" cy="89" r="72" stroke="#90aaa8" fill="none" stroke-width="2"/>'+
  '<path d="M68 89 H212" stroke="#90aaa8" stroke-dasharray="3 4"/><text x="54" y="94" text-anchor="end">±K</text><text x="226" y="94">0</text>'+
  '<circle data-plus r="9" stroke="#00675e" fill="white" stroke-width="4"/><circle data-minus r="5" fill="#9e440b"/></svg>'+
  '<label for="phaseRatio">u / K = <output id="phaseValue" for="phaseRatio"></output></label>'+
  '<input type="range" min="0" max="20" value="10" id="phaseRatio">'+
  '<div class="switch"><button data-ratio="0">p₀</button><button data-ratio="10">u = K/2</button><button data-ratio="20">p₁</button></div>'+
  '<p role="status"></p></figure>'
}

function draw(root){
 const slider=root.querySelector('input')
 function update(){
  const ratio=Number(slider.value)/20
  const angle=Math.PI*ratio
  for(const [selector,sign] of [['[data-plus]',1],['[data-minus]',-1]]){
   const dot=root.querySelector(selector)
   dot.setAttribute('cx',140+72*Math.cos(angle))
   dot.setAttribute('cy',89-sign*72*Math.sin(angle))
  }
  slider.setAttribute('aria-valuetext',String(ratio))
  root.querySelector('output').value=ratio
  root.querySelector('[role=status]').textContent=ratio===0?'One class at 0. Both signs give zero.':
   ratio===1?'One class at ±K. The representatives differ by a full turn.':
   'Two classes. The +u ring lies above the axis and the −u dot below it. Their representatives differ by '+Number((2*ratio).toFixed(2))+'K.'
 }
 slider.oninput=update
 for(const button of root.querySelectorAll('[data-ratio]'))button.onclick=()=>{
  slider.value=button.dataset.ratio
  update()
 }
 update()
}

// The inverse lemma has four arguments. Its application supplies the
// equivalence to Iff.mp or Iff.mpr. Inspect the latter's witness as well.
function direction(i,j){
 if(!((i===1&&j===0)||i===2))return
 return path=>{
  const suffix='/fn/arg/fn/fn/fn/fn'
  if(!path.endsWith(suffix))throw Error('Unexpected equivalence argument')
  const base=path.slice(0,-suffix.length)
  const head=base+'/fn/fn/fn/fn'
  if(i===1)return [['Forward','Iff.mp',head]]
  const sign=base+'/arg/arg/fn/fn/fn'
  return [['Reverse','Iff.mpr',head],j===0?['Positive sign','Or.inl',sign]:['Negative sign','Or.inr',sign]]
 }
}

export const branchButton='<button class="strategy" data-branches>Why are there two branches? →</button>'
export function branches(modal,showClause,requested){
 modal('Two inverse branches · 3.4','<section id="branches"><small>Editorial reading · manuscript lines 490–491</small>'+
  steps.map(([title,text,links],i)=>'<h3>'+(i+1)+'. '+title+'</h3><p>'+text+'</p>'+
   positionButtons(links,i)+(i===0?phaseDiagram():'')).join('')+
  '<section class="challenge"><b>If every phase has one first root, can we drop the negative branch?</b><div><button data-answer="yes">Yes</button> <button data-answer="no">No</button></div><p role="status"></p></section>'+
  '<p><a href="lean/BranchControl.lean" target="_blank" rel="noopener">Lean checks for the missing branch and translation ↗</a></p></section>')
 const root=document.getElementById('branches')
 root.onclick=ev=>ev.stopPropagation()
 draw(root.querySelector('figure'))
 for(const button of root.querySelectorAll('[data-answer]'))button.onclick=()=>{
  root.querySelector('.challenge p').textContent=(button.dataset.answer==='no'?'Correct. ':'Reverse the question. ')+
   'Fix any interior p. The phase −u(p) − p gives that first root and differs from the positive class. Omitting it loses a phase. This Lean check uses the phase count already proved above.'
 }
 attachPacketPositions(root,steps,packets,showClause,requested,direction)
}
