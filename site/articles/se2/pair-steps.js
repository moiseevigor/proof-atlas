import {binderUses,occurrences} from './locate.js'
import {follow} from './term.js'

export const pairDigest='dbdb56db4d3399fd1b544bddd3aa4270359e2fafe7a255b321a3445de89e903d'

export function pairEvidence(z,t){
 if(t.sha!==pairDigest||z.name!=='SE2Inverse.Trial.Count.exact_pair')return
 const existence=occurrences(z,'SE2Inverse.Trial.Sheet.two_boundary_roots')
 const calls=occurrences(z,'SE2Inverse.Trial.Count.between_component_roots')
 const binder='value'+'/body'.repeat(6)
 const uses=binderUses(z,binder)
 if(existence.total!==1||existence.at(1)!==t.path||calls.total!==3||uses.total!==3)return
 const steps=[
  ['Find two roots','At a point x above the level, the boundary lemma gives l < x < r at the chosen level. This establishes at least two roots. It leaves open whether the curve crosses again.',
   [['Boundary lemma',t.path]]],
  ['Read the extra hypothesis','MinimumTest enters as mt. Together with the modulus bound and level ≥ 1 it gives strict inequality above the level between any two roots. An axiom list without sorryAx still leaves this input to justify.',
   [['Minimum test input',binder]]]
 ]
 const cases=[
  ['u < l < r','u and r','l',['u','l','r']],
  ['l < u < r','l and r','u',['l','u','r']],
  ['l < r < u','l and u','r',['l','r','u']]
 ]
 for(const [i,[order,pair,middle,names]] of cases.entries()){
  const head=calls.at(i+1)
  const app=head.replace(/(\/fn)+$/,'')
  const arg=n=>app+'/fn'.repeat(n)+'/arg'
  const use=arg(5)
  if(head!==app+'/fn'.repeat(14)||use!==uses.at(i+1))return
  for(const [j,label] of ['mt','mb','one',...names.toReversed()].entries()){
   const {node,scope}=follow(z,arg(5+j))
   if(z.kind[node]!==0)return
   const local=scope[z.payloads[node].index]
   if(z.payloads[local.node].binderName!==label||(!j&&local.path!==binder))return
  }
  steps.push([order,'Apply the strict inequality between '+pair+'. At '+middle+' the value must exceed the level, contradicting the root equation there.',
   [['Compare '+pair,app],['Use mt · '+order,use]]])
 }
 return {title:'Why exactly two roots?',intro:'Suppose a third root u is distinct from l and r. In every ordering, the middle root creates a contradiction.',steps}
}
