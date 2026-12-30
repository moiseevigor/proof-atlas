import {binderUses,occurrences} from './locate.js'
import {follow,escape as e} from './term.js'
import {digest} from './clauses.js'

const duration='246367d4c6a2889faf989d9e6495cb5e369b3aed3975d0d5f7cc321635bdda33'
const origin='ec7a00b3384e3097101aa90140a6dad62b1d562cb8f2bf8dae330bd33cd272a8'
const source='lean/EndpointChecks.lean'
const sha='5e7afdfff6f931c7512ce386fbc999fc5ef26b3122a1419fbc0239aceda732a4'
const type=n=>'type'+'/body'.repeat(n)+'/domain'

export function endpointEvidence(z,hash){
 if(hash!==duration&&hash!==origin)return
 function constant(key,total=1,index=1){
  const found=occurrences(z,key)
  if(found.total!==total)throw Error('Endpoint reference count changed')
  const path=found.at(index)
  if(z.payloads[follow(z,path).node].name!==key)throw Error('Endpoint reference changed')
  return path
 }
 function use(depth,name,total,index){
  const path='value'+'/body'.repeat(depth)
  const found=binderUses(z,path)
  if(z.payloads[follow(z,path).node].binderName!==name||found.total!==total)throw Error('Endpoint input changed')
  return found.at(index)
 }
 const ns='SE2Inverse.PureOrientation.'
 if(hash===duration)return {
  title:'Why does the control vanish even at the endpoints?',
  question:'Would a return at T = 0 still force u(0) = 0?',
  witness:'No. Set x(t) = t, y(t) = θ(t) = 0, a = 1 and b = 0. Then u(t) = 1 and the velocity equations hold. At T = 0 both coordinates return trivially. The open interval is empty, so continuity cannot extend an interior identity to the singleton {0}.',
  theorem:'noDuration',
  steps:[
   ['Project the motion','The derivative of f = ax + by is u². It is nonnegative, so f cannot decrease. Both coordinates return to their starting values. This makes f constant on [0, T].',[
    ['Derivative of the projection',constant(ns+'projection_rate')],['Monotonicity',constant('monotoneOn_of_deriv_nonneg')]]],
   ['Work inside the interval','At every interior time, f is constant on a neighborhood. Its derivative is zero, so u² = 0 and hence u = 0. That neighborhood argument stops at the endpoints.',[
    ['From the square to zero',constant('sq_eq_zero_iff')]]],
   ['Reach both endpoints','The control is continuous because it is a linear combination of sine and cosine of the continuous heading. Since T > 0, the closure of (0, T) is [0, T]. Lean rewrites the goal and the continuity proof separately.',[
    ['Positive duration',type(1)],['Duration in the goal rewrite',use(1,'hT',4,3)],
    ['Closure in the continuity proof',constant('closure_Ioo',2,2)],['Extend the interior equality',constant('Set.EqOn.of_subset_closure')]]]
  ]}
 return {
  title:'Why does the initial position matter?',
  question:'Do equal velocities alone force the same position?',
  witness:'No. Take T = 1, σ = 1, zero momentum, θ(t) = t, ω(t) = 1 and g(t) = 0. The path x(t) = 1 has the required zero velocity. The integrated path starts at zero, so they disagree already at t = 0.',
  theorem:'noOrigin',
  steps:[
   ['Fix the heading','The angular equation, energy and initial sign determine the heading. Substituting it gives the same velocity for x and the integrated coordinate.',[
    ['Heading uniqueness',constant(ns+'flow_heading_unique')],['Integrated velocity',constant(ns+'flow_spatial_rate',3,1)]]],
   ['Compare rates on [0, T)','The comparison uses right derivatives before T. Both paths are continuous on [0, T], so the result includes the final time. Equal rates still allow a constant offset.',[
    ['Restrict the velocity input',constant('Set.mem_Icc_of_Ico',2,1)],['Continuity of the integral',constant(ns+'flow_spatial_rate',3,2)]]],
   ['Remove the offset','The integral is zero at time zero. The assumption x(0) = 0 gives the same starting value. The comparison theorem now gives equality throughout [0, T].',[
    ['Initial position',type(15)],['Use of x(0) = 0',use(15,'origin',1,1)],
    ['Integral at zero',constant(ns+'flow_spatial_rate',3,3)],['Equality on the interval',constant('eq_of_has_deriv_right_eq')]]]
  ]}
}

export function endpointChallenge(evidence){
 return '<details class="endpointChallenge"><summary>'+e(evidence.question)+'</summary><p>'+e(evidence.witness)+'</p>'+
  '<p class="endpointCheck" role="status">Checking counterexample source…</p></details>'
}

export async function checkEndpointSource(host,theorem){
 try{
  const raw=await (await fetch(source)).text()
  if(await digest(raw)!==sha)throw Error()
  host.innerHTML='Lean 4.33.1 refuted the statement with just this assumption removed. The local check used matching source editions. <a target="_blank" href="'+source+'">Read '+theorem+' ↗</a>'
 }catch{
  host.textContent='Counterexample source unavailable or changed. The recorded check cannot be linked.'
 }
}
