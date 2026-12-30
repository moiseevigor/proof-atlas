import {follow,escape as e} from './term.js'
import {clauses} from './clauses.js'

// Each row describes a position in the declaration type, not a proof-body dependency.
const positions={
 phase:{
  597:[2,'',64,'Eq','Phase period','Adding 2K preserves the root. This equality alone does not specify which phases or moduli are allowed.']
 },
 root:{
  591:[4,'',110,'IsLeast','Least time','Lean identifies the least positive stationary time. The equation needs two checks here. Exactly one zero lies in the bracket, and none lies earlier.'],
  594:[4,'',133,'Iff','Inverse formula','Lean characterizes the phases giving a chosen first root inside the bracket. The formula says nothing about zeros before the bracket.']
 },
 time:{
  591:[4,'/arg',109,'HMul.hMul','Scaled time','The candidate in IsLeast is 2k times the scaled root. IsLeast also requires that the time is attained.']
 },
 continuity:{
  590:[0,'/arg',67,'JacobiConcrete.FirstRoot.rootOnTurns','Root in turns','Lean uses turns on a unit circle. The paper uses a local lift of ψ. Comparing them requires rescaling by the period 2K(k).']
 },
 branches:{
  594:[4,'/arg',132,'Exists','Inverse formula','The integer counts whole turns. The two signs give the two possible phase branches.'],
  596:[4,'/arg',142,'Insert.insert','Phase pair','The two phase classes form a set, so they can coincide. This is a consequence of the branch formula.'],
  595:[3,'/arg',107,'ite','Phase count','The count is one at either endpoint and two inside. Counting phases does not identify their formulas.']
 },
 extrema:{
  592:[4,'',186,'And','Equality cases','The two equivalences identify the phases attaining each endpoint. The range alone would leave those phases unknown.'],
  598:[1,'/arg',23,'Set.Icc','Scaled range','This interval describes the scaled root. It gives the endpoints before multiplication by 2k and does not identify the phases.'],
  593:[2,'/arg',132,'Set.Icc','Physical range','This interval gives the times after scaling by 2k. Use the equality cases to check which phases attain them.']
 },
 cut:{
  589:[5,'',214,'published_cut_formula','Cut identity','The comparison assumes the published identity for the cut time. Lean checks the inequality and equality case under that assumption.']
 }
}
const pins={
 589:'4cb4cdb4c1b46c7183a358289c2233f3ae3a2eb2b31833c92fb956b6c29f34ca',
 590:'281f89b537e86cf73fdd6f57d0d2a2808e676ebe651cbca97a28bbf6fd4e4081',
 591:'eb375ceecf82f63be49437f6a03fc822f5c1eb89e0dc62d3866090e82e6a791a',
 592:'adc19eb62890cfd84a39322945fed06bdc47a94c03a4e9f22549390dd5fbc77a',
 593:'5e5c9c7e830b6058d53e2166f5c826b9d608fffe29bea7707becb98cb1d16da4',
 594:'3dd61feec53209af95dde66db3bef10561e958d27badb0298bee2342a94ef166',
 595:'54a0ed011eba09600d219fb377e0f92ec1b4c2fda93193c910e92987ba375c6e',
 596:'5f4a908efc519e947e69e2c7d1e1b5331a9c5ba832ec293b4a8fbc506bfd135a',
 597:'c604d67b0038bb69786e3eca20ad621336ec8cfb20bad96566de2a3ca12332e5',
 598:'db9909d480086fecae78cb0d79bc17ef957205d27cadefee5a13b3b376330fcd',
}

export function clauseScope(key,id,z,term){
 const group=positions[key]
 if(!group?.[id]||pins[id]!==term.sha||term.name!==z.name)return
 const [depth,suffix,target,name,label,reading]=group[id]
 const route='type'+'/body'.repeat(depth)+suffix
 const {node}=follow(z,route)
 if(node!==target)return
 let head=node
 while(z.kind[head]===5)head=z.children[head][0]
 if((key==='cut'?z.payloads[head].binderName:z.payloads[head].name)!==name)return
 const title=clauses.find(row=>row.key===key).title
 return {route,position:label+' · '+name,html:'<section class="clauseGuide selectedScope" data-scope-key="'+key+'" data-scope-id="'+id+'"><small>Editorial reading</small>'+
  '<b>'+e(title)+'</b><p>'+e(reading)+'</p>'+
  '<button data-statement="'+route+'">Inspect Lean · '+e(label)+' →</button></section>'}
}
