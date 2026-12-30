import {escape as e,fetchPacket,follow} from './term.js'
import {binderUses} from './locate.js'
import {occurrenceGroups} from './occurrence-groups.js'
import {inspectionButton} from './positions.js'

const digest='3eb4d3b79ba8e46d4298c6d3f2c1e068fc22ad9d8a9e2d575e2c3516f5c69920'
const first='JacobiConcrete.FirstRoot.'
const groups=[
 ['Archived comparison · use the given identity','JacobiFull.first_time_cut_comparison',[
  ['Rewrite the candidate','Replace the supplied cut time by 2kp₀. The equality is a hypothesis here.','published_cut_formula','value'+'/body'.repeat(3)],
  ['Preserve order','The first root is at least p₀. Multiplication by the nonnegative factor 2k preserves this inequality.','mul_le_mul_of_nonneg_left'],
  ['Cancel the factor','Since 2k is nonzero, equality of the two times is equivalent to equality of their roots.',"mul_right_inj'"],
  ['Identify the minimum phase','The root is p₀ exactly at the phase −p₀ up to whole periods.','JacobiFull.firstRoot_lower_iff']
 ]],
 ['New converse · use the equality case','AtlasCut.comparison_iff',[
  ['Set ψ = −p₀','Use the comparison h at −p₀. With n = 0 the equality condition forces t = c.','h','value'+'/body'.repeat(5)+'/fn/arg'],
  ['Compare least times','The time from the assumed comparison and the time from the stationary-time theorem are both least elements of the same set. They coincide.','IsLeast.unique'],
  ['Use the minimum phase','The minimum-phase identity gives 2kp₀ for this same time. Together the equalities give c = 2kp₀.',first+'physical_extreme_phases'],
  ['Reverse direction','Starting from the formula for c, apply the archived conditional theorem at each phase.',first+'conditional_cut_comparison']
 ]],
 ['New example · a smaller positive bound','AtlasCut.smaller_bound',[
  ['Positive endpoint','Since p₀ and k are positive, the smaller candidate kp₀ is still positive.','JacobiFull.p0_pos'],
  ['Less than twice itself','Doubling a positive number strictly increases it. Thus kp₀ is strictly below 2kp₀.','lt_two_mul_self'],
  ['Least stationary time','Use the actual least positive stationary time 2k times the first root for each phase.',first+'least_stationary_time'],
  ['Root in the bracket','Apply the lower endpoint of the bracket to the first root. This gives the last inequality in kp₀ < 2kp₀ ≤ t(ψ).','JacobiFull.firstRoot_spec']
 ]]
]

function position(z,name,binder){
 if(binder){
  const uses=binderUses(z,binder)
  if(uses.total!==1||z.payloads[follow(z,binder).node].binderName!==name)throw Error('Different binder')
  return uses.at(1)
 }
 const hits=occurrenceGroups(z,name)
 if(hits.count('value',false)!==1||hits.count('value',true))throw Error('Different reference')
 return hits.at('value',false,1)
}

export function cutConverse(){
 const panel=document.createElement('details')
 panel.className='cutConverse'
 panel.innerHTML='<summary>Does the lower bound determine the cut time?</summary>'+
  '<p>Fix 0 &lt; k &lt; 1 and the rotation sign. Try one positive number c for every phase ψ. Write t(ψ) for the least positive stationary time. The paper cites a separate result identifying the actual cut time.</p>'+
  '<div class="switch" role="group" aria-label="Candidate lower bound"><button>c = kp₀</button><button>c = 2kp₀</button></div>'+
  '<p role="status"></p>'+
  '<p><b>Why equality matters.</b> At ψ = −p₀ the first root is p₀, so t(−p₀) = 2kp₀. If the comparison requires equality there, c must equal this value. This determines a number. The geometric cut-time identity remains an external input.</p>'+
  '<details><summary>Inspect the comparison and its converse in Lean</summary>'+
  '<p>The archived lemma assumes the formula. The <a href="lean/CutConverse.lean" target="_blank" rel="noopener">two new Atlas lemmas ↗</a> test what follows from the comparison across all phases. These checks do not verify the cited paper.</p><div></div></details>'
 panel.onclick=event=>event.stopPropagation()
 const buttons=panel.querySelectorAll('.switch button')
 function choose(i){
  buttons.forEach((b,j)=>b.setAttribute('aria-pressed',String(i===j)))
  panel.querySelector('[role=status]').textContent=i===0?
   'The inequality holds strictly. Since kp₀ > 0, we have kp₀ < 2kp₀ ≤ t(ψ) for every ψ. This candidate never attains equality.':
   'Both tests pass. We have 2kp₀ ≤ t(ψ) for every ψ, with equality exactly when ψ ≡ −p₀ modulo 2K.'
 }
 buttons.forEach((b,i)=>b.onclick=()=>choose(i))
 choose(0)
 const evidence=panel.querySelector('details'),host=evidence.lastElementChild
 let loaded=false
 evidence.ontoggle=async()=>{
  if(!evidence.open||loaded)return
  loaded=true
  host.textContent='Checking the proof packet…'
  try{
   const packets=await fetchPacket('cut-converse',digest)
   host.innerHTML='<small>Lean 4.33.1 · packet hash matched · explanations editorial</small>'
   for(const [title,owner,links] of groups){
    const z=packets[owner]
    if(z.name!==owner)throw Error('Different theorem')
    const row=document.createElement('div')
    row.className='positions'
    row.setAttribute('role','group')
    row.setAttribute('aria-label',title)
    host.insertAdjacentHTML('beforeend','<p><b>'+title+'</b></p>')
    host.append(row)
    for(const [label,reason,name,binder] of links){
     const path=position(z,name,binder)
     inspectionButton(host,row,z,path,label,'<b>'+label+'</b><p>'+e(reason)+'</p><code>'+e(owner)+'</code>')
    }
   }
  }catch{
   loaded=false
   host.textContent='Proof packet unavailable. Close and reopen to retry. The explanation is editorial.'
  }
 }
 return panel
}
