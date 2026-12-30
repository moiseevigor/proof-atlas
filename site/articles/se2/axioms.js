import {digest} from './clauses.js'
import {config,notes} from './config.js'

const gloss={
 'Classical.choice':'Choose an element of a nonempty type.',
 'Quot.sound':'Related representatives define equal elements of the quotient.',
 propext:'Logically equivalent propositions are equal.'
}
let report
async function load(indexDigest){
 const raw=await (await fetch('axioms.json')).text()
 if(config.pins?.axioms&&await digest(raw)!==config.pins.axioms)throw Error('Different axiom report')
 const data=JSON.parse(raw)
 if(data.index!==await indexDigest)throw Error('Different theorem index')
 return data.axioms
}

export async function axiomsOf(name,indexDigest){
 report??=load(indexDigest).catch(error=>{report=null;throw error})
 return (await report)[name]
}

export async function showAxioms(host,name,indexDigest){
 const summary=host.querySelector('summary')
 try{
  report??=load(indexDigest).catch(error=>{report=null;throw error})
  const names=(await report)[name]
  if(!Array.isArray(names))throw Error('Missing axiom record')
  const admitted=names.includes('sorryAx')
  summary.textContent='Archived axioms · '+(admitted?'Includes sorryAx':names.length+' listed')
  const explanation=document.createElement('p')
  explanation.textContent=admitted?'This declaration depends on an admitted step.':
   'Lean’s recorded dependencies for this theorem include no sorryAx placeholder. The hypotheses in the statement still need justification when applying it.'
  host.append(explanation)
  for(const axiom of names){
   const line=document.createElement('p')
   const code=document.createElement('code')
   code.textContent=axiom
   line.append(code,' '+(gloss[axiom]||''))
   host.append(line)
  }
  const limits=document.createElement('p')
  limits.textContent='From the compiled Lean '+(config.lean?config.lean+' ':'')+'axiom table, including indirect dependencies. '+(notes.axioms?notes.axioms+' ':'')+'This check cannot establish that the theorem matches the passage.'
  host.append(limits)
 }catch{
  summary.textContent='Archived axioms unavailable'
  host.append('The report or theorem index could not be matched. Axiom status is unknown.')
 }
}
