import {directCall,suppliedInputs} from './call-inputs.js'
import {follow,escape as e} from './term.js'
import {digest} from './clauses.js'

const sha='9b1ba7d4635cc48c7ac80bab8bb3b4d42f5afd34ca881a40c5d2bbc8c628a7c7'
const prefix='_private.Solution.0.HeilbronnA248866.'
const checks=['checkInBounds','checkDistinct','checkTriples']
let pending
async function load(){
 const raw=await (await fetch('heilbronn-inputs.json')).text()
 if(await digest(raw)!==sha)throw Error('Different verification lemma')
 return JSON.parse(raw)
}

export function matchInputs(entry,lemma){
 const z=entry.packet
 const call=directCall(z,entry.path,new Map([[lemma.name,0]]))
 if(!call||entry.module!=='Solution'||call.head!==entry.path||call.args.length!==6)throw Error('Call')
 const {rows}=suppliedInputs(z,entry,call,lemma)
 if(rows.map(r=>r.label).join()!=='pts,n,t,hb,hd,ht')throw Error('Inputs')
 const node=path=>follow(z,path).node
 const name=path=>z.payloads[node(path)].name
 const value=i=>z.payloads[node(rows[i].path+'/fn/arg')].value
 const n=value(1),t=value(2)
 if(name(rows[0].path)!==prefix+'witness'+n)throw Error('Witness')
 for(const [i,check] of checks.entries()){
  const path=rows[i+3].path
  const arity=i===2?3:2
  if(name(path+'/fn/fn')!=='rfl'||name(path+'/fn/arg')!=='Bool'||
     name(path+'/arg'+'/fn'.repeat(arity))!==prefix+check)throw Error('Check')
  for(let j=0;j<arity;j++){
   if(node(path+'/arg'+'/fn'.repeat(arity-j-1)+'/arg')!==node(rows[j].path))throw Error('Argument')
  }
 }
 return {rows,roles:['witness'+n,'grid size '+n,'twice-area threshold '+t,
  'points lie in the grid','points are distinct','each triple meets the threshold']}
}

export function attachInputs(host,entry,visit){
 host.innerHTML='<details><summary>Why are there three rfl proofs?</summary><div role="status"></div></details>'
 const box=host.firstElementChild,out=box.querySelector('div')
 let ready=false
 box.ontoggle=async()=>{
  if(!box.open||ready)return
  ready=true
  out.textContent='Checking the private lemma type…'
  try{
   pending??=load().catch(error=>{pending=null;throw error})
   const {rows,roles}=matchInputs(entry,await pending)
   if(!box.isConnected)return
   out.innerHTML='<p>The lemma takes an array, a grid size and a threshold. Its last three inputs each require a different Boolean check to equal true. Lean reduces each check on the supplied data, so reflexivity works three times.</p>'+
    rows.map(({label,path},i)=>'<p><button data-argument="'+path+'">'+e(label)+' →</button> '+e(roles[i])+
     (i<3?'':' · <code>'+checks[i-3]+'</code>')+'</p>').join('')+
    '<p>The first two checks use the array and size. Only the triple check also takes the threshold.</p>'
   out.onclick=event=>{
    const route=event.target.closest('button')?.dataset.argument
    if(!route)return
    visit(route)
    document.querySelector('#tree .active').focus()
   }
  }catch{
   ready=false
   out.textContent='Verification inputs unavailable. Close and reopen to retry.'
  }
 }
}
