import {escape as e,fetchPacket,follow} from './term.js'
import {occurrenceGroups} from './occurrence-groups.js'
import {inspectionButton} from './positions.js'

const bundle='5941f2e91cbcb6178580728400aa9730f1d18887dae91f8aa5e78efe03c6ed92'

function sameStatement(a,b){
 // The pinned exporter visits the type first and numbers children before parents.
 return a.type===b.type&&['kind','children','payloads'].every(k=>
  JSON.stringify(a[k].slice(0,a.type+1))===JSON.stringify(b[k].slice(0,b.type+1)))
}

async function routes(rootHash){
 const [roots,extra,left,fold,circle,gap]=await Promise.all([
  fetchPacket('first-roots',rootHash),fetchPacket('bracket-routes',bundle),
  fetchPacket(839,'fb60dcf64cca81c99a97a46bddd16702c4c259d9f80f4ce2312beca16deb35e4'),
  fetchPacket(746,'bac0cf6c2338ccbadf3ced6d33785b5d79b0a18d33fd9e52c037528a56028057'),
  fetchPacket(153,'040eae9131e893cc32c70c828821ab39b7a243af1f888cacf8695ef8148b4ffd'),
  fetchPacket(154,'342c8010911b7106a0b700c86b4f3224a9c9ae4bc3b84daf29e171b72c123284')
 ])
 const original=roots['JacobiFull.exact_first_time'],alternate=extra['AtlasRoots.first_via_fold']
 const signed=extra['SBracket.exact_time'],crossing=extra['CrossingData.crossing']
 if(!sameStatement(original,alternate)||!sameStatement(signed,fold))throw Error('Different statements')
 const parts=[
  ['Archived first root · signed branches',[
   [original,left.name,'Cell zero','The first bracket is the left bracket in cell zero.'],
   [left,signed.name,'Signed bracket','Apply the theorem for a signed bracket to this left bracket.'],
   [signed,crossing.name,'Crossing','Convert the determinant equation into a choice of sign and an integer number of turns.'],
   [crossing,'CrossingData.exists_branch','Find a sign','Find a point, a sign and a turn satisfying the phase equation.'],
   [crossing,'CrossingData.unique_branch','Compare two signs','Two valid representations have the same point p. The signs can differ at an endpoint.']
  ]],
  ['New Atlas specialization · folded phase',[
   [alternate,fold.name,'Cell zero','Apply the folded theorem to the very same left bracket in cell zero.'],
   [fold,circle.name,'Phase circle','Use the shifted phase on the circle. Its distance from zero represents both signs.'],
   [circle,gap.name,'One meeting','The distance varies by at most the distance travelled. The increasing branch meets it once.'],
   [gap,'CrossingData.plus_mono','Strict growth','Strict growth of u − p supplies the bound that makes the gap increase.'],
   [fold,'SBracket.J2_zero_iff_fold','Meeting to root','Convert the meeting into a zero of the determinant.',1,'Iff.mpr'],
   [fold,'SBracket.J2_zero_iff_fold','Root to meeting','Convert a competing zero back to a meeting, so uniqueness applies.',2,'Iff.mp']
  ]]
 ]
 return parts.map(([title,entries])=>[title,entries.map(([z,name,label,reason,rank=1,direction])=>{
  const hits=occurrenceGroups(z,name)
  if(hits.count('value',false)!==(direction?2:1)||hits.count('value',true))throw Error('Changed reference')
  const path=hits.at('value',false,rank)
  if(direction){
   // The equivalence proof is the argument immediately before the proposition proof.
   const application=path.replace(/(\/fn)+$/,'')
   if(!application.endsWith('/arg'))throw Error('Missing conversion')
   let {node}=follow(z,application.slice(0,-4))
   while(z.kind[node]===5)node=z.children[node][0]
   if(z.payloads[node].name!==direction)throw Error('Changed direction')
  }
  return {z,path,label,reason,direction}
 })])
}

export function bracketRoutes(rootHash){
 const details=document.createElement('details')
 details.className='bracketRoutes'
 details.innerHTML='<summary>How do the two Lean proofs differ?</summary>'+
  '<p><b>The archived proof keeps both signs.</b> It solves the phase equation with a sign and a whole number of turns. It proves uniqueness of the point p, even when two signs describe that point.</p>'+
  '<p><b>The paper folds the phase.</b> The next illustration follows this argument. A <a href="lean/FirstBracketRoutes.lean" target="_blank" rel="noopener">new Lean proof ↗</a> applies the folded theorem at cell zero. Both routes cover the closed bracket. Ruling out earlier roots still needs step 2.</p>'+
  '<div role="status"></div><div></div>'
 const status=details.querySelector('[role=status]'),host=details.lastElementChild
 let loaded=false
 details.ontoggle=async()=>{
  if(!details.open||loaded)return
  loaded=true
  status.textContent='Checking both statements and their proof positions…'
  try{
   const groups=await routes(rootHash)
   for(const [title,entries] of groups){
    host.insertAdjacentHTML('beforeend','<p><b>'+title+'</b></p>')
    const row=document.createElement('div')
    row.className='positions'
    row.setAttribute('role','group')
    row.setAttribute('aria-label',title)
    host.append(row)
    for(const {z,path,label,reason,direction} of entries){
     const intro='<b>'+e(label)+'</b><p>'+e(reason)+'</p><small>Direct use in</small><code>'+e(z.name)+
      (direction?' · '+direction:'')+'</code>'
     inspectionButton(host,row,z,path,label,intro)
    }
   }
   status.textContent='Lean 4.33.1 · matching exported statements for both the general bracket and cell zero. Select a step to inspect its proof term.'
  }catch{
   loaded=false
   host.replaceChildren()
   status.textContent='Proof comparison unavailable. Close and reopen to retry. The explanation is editorial.'
  }
 }
 return details
}
