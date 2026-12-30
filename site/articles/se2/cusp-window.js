import {follow} from './term.js'
import {binderUses,occurrences} from './locate.js'

const edition='99fcef80107c8f552bd04d270480ecf34e43f4ca5c1a4e84a8e230d691637526'
const split='value'+'/body'.repeat(9)
const branch=split+'/arg/body/body'
const statement='type'+'/body'.repeat(9)

// Native comparison in InputPairs.lean checks the specialized domain after
// Prod.casesOn. Keep this apart from the linear prefix of proof inputs.
export function cuspEvidence(z,sha){
 if(sha!==edition)return
 const name=path=>z.payloads[follow(z,path).node].name
 const uses=binderUses(z,branch)
 const cap=binderUses(z,'value'+'/body'.repeat(7))
 if(name(split+'/fn'.repeat(5))!=='Prod.casesOn'||uses.total!==2||cap.total!==1||
    uses.at(1)!==branch+'/body/value/arg'||uses.at(2)!==branch+'/body/body/arg/body/body/value/arg')
  throw Error('Cusp membership routes changed')
 function constant(suffix){
  const key='JacobiConcrete.'+suffix
  const hits=occurrences(z,key)
  if(hits.total!==1||name(hits.at(1))!==key)throw Error('Cusp reference changed')
  return hits.at(1)
 }
 const detail='Lean splits the source z into (k, τ). Substituting that pair into the statement gives the type of mem in this branch.'
 const input={statement,proof:branch,detail,label:'10 · Source membership → mem',branch:true}
 const steps=[
  ['Split the source',detail,[
   ['Membership in the statement',statement+'/domain'],
   ['Pair split',split+'/fn'.repeat(5)],
   ['Membership in this branch',branch]]],
  ['Use membership twice','First extract 0 < k < 1. This lets the proof use the source characterization. Applying it to the same membership yields both a weight inequality and a radius equation.',[
   ['First use · modulus range',uses.at(1)],
   ['Source characterization',constant('maxwell_source_iff')],
   ['Second use · apply it',uses.at(2)]]],
  ['Lower bound · κ < k','At the transition κ the weight equals sin² α. The source has strictly larger weight. Since weight increases strictly on (0, 1), its modulus must exceed κ.',[
   ['Transition weight',constant('maxwell_transition_spec')],
   ['Increasing weight',constant('maxwell_weight_strictMono')]]],
  ['Upper bound · k < r','The radius at k equals R. The separate cap assumption puts R below the radius at r. Both moduli lie in (0, 1), where the radius increases strictly. This gives k < r.',[
   ['Where the cap is used',cap.at(1)],
   ['Increasing radius',constant('maxwell_radius_strictMono')]]]
 ]
 return {input,steps,title:'Why must the modulus lie between κ and r?',
  intro:'Fix a source with modulus k and phase τ. Two increasing functions give the two bounds. This argument assumes a source and does not count how many exist.',
  note:'These explanations are editorial. Lean expression comparison checked the substitution for membership, including the coordinate order.'}
}
