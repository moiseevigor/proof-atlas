// Run against trusted packets. Compare candidate evidence to source roles.
// A different true proposition does not preserve the original occurrence.
import {follow} from '../src/proof_atlas/reader/public/term.js'
import {applicationSpine} from '../src/proof_atlas/reader/public/call-inputs.js'
import {arithmeticTree,preservesTerm,preservesConclusion} from '../src/proof_atlas/reader/public/proof-flow.js'
import assert from 'node:assert/strict'

export function exercise(z,c,plan){
 const counts={}
 function trial(name,valid){
  const pair=counts[name]??=[0,0]
  pair[0]++
  if(valid)pair[1]++
 }
 function leaves(t){
  return [t,...(t.args||[]).flatMap(leaves)]
 }
 for(const [i,t] of c.terms.entries()){
  const source=arithmeticTree(z,t.expr)
  assert.ok(preservesTerm(z,c.tree,t,source))
  trial('sign',preservesTerm(z,c.tree,{...t,sign:t.sign==='<'?'≤':'<'},source))
  // Replace only the outer operation dictionary. Exercise the reader
  // itself, keeping the packet and every other field untouched.
  const call=applicationSpine(z,t.expr)
  if(call&&call.args.length>=3){
   const slot=call.args.length===6?3:call.args.length===5?3:call.name==='OfNat.ofNat'?2:1
   const dict=follow(z,call.args[slot]).node
   const altered={...z,kind:z.kind.slice(),payloads:z.payloads.slice()}
   altered.kind[dict]=4
   altered.payloads[dict]={name:'Audit.unrecognizedInstance'}
   trial('instance',arithmeticTree(altered,t.expr)!==undefined)
  }
  const vars=leaves(source).filter(x=>x.op==='var')
  const variable=vars[0]
  if(variable){
   const other=follow(z,t.expr).scope.find(b=>b.path!==variable.binder&&
    z.payloads[z.children[b.node][0]].name===variable.type)
   if(other){
    const old=variable.binder
    variable.binder=other.path
    trial('binder',preservesTerm(z,c.tree,t,source))
    variable.binder=old
   }
  }
  const number=leaves(source).find(x=>x.value!==undefined)
  if(number){
   const old=number.value
   number.value=String(BigInt(old)+1n)
   trial('numeral',preservesTerm(z,c.tree,t,source))
   number.value=old
  }
  const pow=leaves(source).find(x=>x.op==='HPow.hPow')
  if(pow){
   const old=pow.args[0]
   pow.args[0]={op:'Neg.neg',args:[old]}
   trial('powerBase',preservesTerm(z,c.tree,t,source))
   pow.args[0]=old
  }
  // Recover the proof position from the addition tree, independently of
  // the candidate's proof link, using the ordered expression suffix.
  const proof=c.tree.proof+t.expr.slice(c.tree.expr.length)
  assert.equal(proof,t.proof)
  if(c.terms.length>1)trial('premise',preservesTerm(z,c.tree,{...t,proof:c.terms[(i+1)%c.terms.length].proof},source))
 }
 if(plan){
  let path='type'
  while(z.kind[follow(z,path).node]===7)path+='/body'
  const goal=applicationSpine(z,path)
  const strict=['LT.lt','GT.gt'].includes(goal.name)
  const valid=p=>preservesConclusion(strict,p.strict,p.other,p.concludesStrict)
  assert.ok(valid(plan))
  trial('strictness',valid({...plan,strict:!plan.strict}))
  if(strict&&plan.other.some(t=>t.sign==='<')){
   trial('lostStrictSupport',valid({...plan,concludesStrict:true,
    other:plan.other.map(t=>({...t,sign:t.sign==='<'?'≤':t.sign}))}))
  }
 }
 return counts
}
