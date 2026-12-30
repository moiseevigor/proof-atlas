import {follow} from './term.js'
import {occurrences} from './locate.js'
import {digest} from './clauses.js'

export const proofHash='a2ce97d462df68cd1b40591f79fd0565200e1f7e0a8395892a67a07a4a84839c'
export const definitionHash='954fbb66b4fec5111dce545db2cfc40441f06e010e0b0d876c493c98e1047309'
export const schema='atlas-heilbronn-position-v1'

export function witnessPositions(entry,i,excerpt){
  const {packet:z,path,ref,module}=entry
  const solution=module==='Solution'
  const {node}=follow(z,path)
  if(z.kind[node]!==4||z.payloads[node].name!==ref)throw Error('reference')
  const explanation=!solution?'The selected proof body calls sorryAx. This placeholder supplies no proof of the bound.':
   i===4?'The proof takes the 16-point result, keeps its distinctness proof and weakens 8 to 7. It needs one size only.':
   'The proof calls valid_of_checks with the explicit array and three checks by reduction. The checks cover bounds, distinctness and triples.'
  const calls=new Map([[path,solution?(i===4?'Use the 16-point witness':'Apply the verification lemma'):'Admitted proof']])
  if(solution){
   const roles=i===4?[['Nat.le_trans','Weaken the threshold from 8 to 7']]:
    [['checkInBounds','Check the grid bounds'],['checkDistinct','Check distinct points'],['checkTriples','Check all increasing triples']]
   for(const [name,title] of roles){
    const hits=occurrences(z,name)
    if(hits.total!==1)throw Error('ambiguous reference')
    calls.set(hits.at(1),title)
   }
  }
  const targets=new Map()
  for(const route of calls.keys()){
   const {node}=follow(z,route)
   if(z.kind[node]!==4)throw Error('expected constant')
   targets.set(route,{
    guide:'witness',position:module+'/'+i+'/'+route,edition:module,claim:i,
    declaration:z.name,path:route,node,sha:proofHash,
    reference:z.payloads[node].name,
    label:module+' · '+z.name.split('.').pop()+' · '+calls.get(route),
    explanation,excerpt
   })
  }
  return {calls,targets,explanation}
}

export function thresholdPosition({grids,path,binder},edition,excerpt){
  const z=grids[edition]
  const synthetic=edition==='Control'
  const route=synthetic?path+'/fn/arg':path
  const {node,scope}=follow(z,route)
  const payload=z.payloads[node]
  if(synthetic?payload.value!=='0':scope[payload.index]?.path!==binder)throw Error('threshold')
  const explanation=synthetic?
   'Synthetic · twiceArea ≥ 0. Every natural number passes. The parameter t goes unused.':
   edition+' · twiceArea ≥ t. Follow ↖ t to the parameter that receives 8.'
  const target={
   guide:'threshold',position:edition,edition:edition,declaration:z.name,
   path:route,node,sha:definitionHash,reference:synthetic?'Literal 0':'t',
   binder:synthetic?'':binder,label:(synthetic?'Synthetic':edition)+' · Area threshold',
   explanation,excerpt
  }
  return target
}

async function checked(file,sha){
 const text=await (await fetch(file)).text()
 if(await digest(text)!==sha)throw Error('Evidence mismatch')
 return JSON.parse(text)
}

export async function comparisonIndex(){
 const [proofs,definitions,html]=await Promise.all([
  checked('heilbronn.json',proofHash),checked('heilbronn-definitions.json',definitionHash),
  fetch('heilbronn.html').then(r=>r.text())
 ])
 const doc=new DOMParser().parseFromString(html,'text/html')
 const excerpt=id=>doc.getElementById(id).textContent
 const packets=new Map()
 for(const [i,entry] of proofs.entries.entries()){
  const {targets}=witnessPositions(entry,i%5,excerpt('witnessScope'))
  for(const target of targets.values())packets.set(target,entry.packet)
 }
 for(const edition of ['Challenge','Solution','Control']){
  const target=thresholdPosition(definitions,edition,excerpt('diagonalScope'))
  packets.set(target,definitions.grids[edition])
 }
 if(packets.size!==26||await digest(JSON.stringify([...packets.keys()]))!=='316de3bd2c92e1d96ff97a4a561003b4df8a2fd47603a3813cfbfd985566b6a0')throw Error('Changed guide')
 // Earlier reviews stay usable if the optional local extension is unavailable.
 try{
  const {edition}=await import('./grid-moves.js')
  const {moveIndex}=await import('./move-terms.js')
  const grid=await checked('heilbronn-moves.json',edition)
  if(await digest(await (await fetch('lean/GridMove.lean')).text())!==grid.proof)throw Error('move source')
  const moves=await moveIndex(grid,excerpt('movePremise'))
  for(const target of moves.targets.values())packets.set(target,moves.packets[target.name])
 }catch{ /* Unmatched move records are rejected by the comparison. */ }
 return packets
}
