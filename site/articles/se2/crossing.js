import {inspectionButton} from './positions.js'
import {follow,fetchPacket,escape as e} from './term.js'
import {binderUses,occurrences} from './locate.js'

export const crossingClauses=[
 {key:'expansion',title:'Why the difference increases',scope:'On the increasing branch, u(q) − u(p) > q − p while f(q) − f(p) ≤ q − p. Subtract the bounds. The gap u − f grows strictly, even if the slopes agree at a point.'},
 {key:'existence',title:'Why a meeting exists',scope:'At the left endpoint the gap is at most zero. At the right it is at least zero. Continuity supplies a zero, possibly at an endpoint.'},
 {key:'uniqueness',title:'Why a second meeting is impossible',scope:'Two meetings would give the same gap, zero, at two places. Strict increase makes equal values possible only at the same place. This step uses injectivity.'}
]

const crossingHash='342c8010911b7106a0b700c86b4f3224a9c9ae4bc3b84daf29e171b72c123284'

function crossingPairs(z){
 if(z.name!=='SE2Article.folded_crossing')throw Error('Different crossing theorem')
 function constant(name){
  const hits=occurrences(z,name)
  if(hits.total!==1||z.payloads[follow(z,hits.at(1)).node].name!==name)throw Error('Crossing reference changed')
  return hits.at(1)
 }
 function use(depth,name){
  const path='value'+'/body'.repeat(depth)
  const binder=z.payloads[follow(z,path).node]
  const hits=binderUses(z,path)
  if((binder.binderName||binder.declName)!==name||hits.total!==1)throw Error('Crossing binder changed')
  return hits.at(1)
 }
 // The last field indexes a line in the pinned declaration source.
 return {
  expansion:[[constant('CrossingData.plus_mono'),'Strict expansion',10],[use(5,'hs'),'Bound on the competing phase',11]],
  existence:[[use(8,'hz'),'Endpoint signs',17],[constant('intermediate_value_Icc'),'Intermediate value theorem',17]],
  uniqueness:[[constant('StrictMonoOn.injOn'),'Injectivity',20],[use(7,'hm'),'Use of strict increase',20]]
 }
}

export function crossingUse(z,t,key,path){
 if(t.sha!==crossingHash)return
 return crossingPairs(z)[key]?.find(([route])=>route===path)?.[1]
}

export function crossingStep(z,t,key){
 if(t.sha!==crossingHash)return ''
 const steps=crossingPairs(z)
 const order=Object.keys(steps)
 if(steps[key])order.unshift(...order.splice(order.indexOf(key),1))
 return '<div class="crossingSteps"><p>Lean takes strict expansion from CrossingData.plus_mono. The paper derives it from analytic hypotheses. This declaration treats the increasing branch.</p>'+
  order.map(id=>'<div><b>'+crossingClauses.find(c=>c.key===id).title+'</b>'+
   steps[id].map(([path,label])=>'<button data-route="'+path+'">'+label+' →</button>').join('')+'</div>').join('')+
  '<button data-test-crossing>Try the weaker condition in the article →</button></div>'
}

function explanation(z,clause,entry){
 const [path,label,line]=entry
 const {node,scope}=follow(z,path)
 const payload=z.payloads[node]
 const binder=z.kind[node]===0?z.payloads[scope[payload.index].node]:null
 const token=binder?(binder.binderName||binder.declName):payload.name.split('.').at(-1)
 const source=z.lean.split('\n')[line-1].trim()
 const parts=source.split(token)
 if(parts.length!==2)throw Error('Ambiguous source excerpt')
 return '<b>'+label+'</b><p>'+clause.scope+'</p><small>Corresponding source · editorial match</small><code>'+
  e(parts[0])+'<mark>'+e(token)+'</mark>'+e(parts[1])+'</code>'
}

export function crossingContext(z,t,showClause){
 if(t.sha!==crossingHash)return
 const pairs=crossingPairs(z)
 return (context,path)=>{
  for(const clause of crossingClauses){
   const pair=pairs[clause.key]
   const index=pair.findIndex(([route])=>route===path)
   if(index<0)continue
   const [other,label]=pair[1-index]
   const box=document.createElement('div')
   box.className='inputTrace crossingContext'
   box.innerHTML=explanation(z,clause,pair[index])+
    '<button data-route="'+other+'">Compare · '+label+'</button> <button>Show sentence in Lemma 3.3</button>'
   box.lastElementChild.onclick=event=>{
    event.stopPropagation()
    showClause(clause.key,true)
   }
   context.prepend(box)
   return
  }
 }
}

// The theorem guide can stay open while the reader checks the auxiliary lemma.
export function crossingEvidence(){
 const details=document.createElement('details')
 details.className='crossingEvidence'
 details.innerHTML='<summary>Inspect six Lean positions in the crossing proof</summary><div></div>'
 const host=details.lastElementChild
 let loaded=false
 details.ontoggle=async()=>{
  if(!details.open||loaded)return
  loaded=true
  host.textContent='Checking the crossing proof…'
  try{
   const z=await fetchPacket(154,crossingHash)
   const pairs=crossingPairs(z)
   host.innerHTML='<code>SE2Article.folded_crossing</code><small>Packet hash matched · increasing branch</small>'
   for(const clause of crossingClauses){
    const row=document.createElement('div')
    row.className='positions'
    host.insertAdjacentHTML('beforeend','<p>'+clause.title+'</p>')
    host.append(row)
    for(const entry of pairs[clause.key]){
     const [path,label]=entry
     inspectionButton(host,row,z,path,label,explanation(z,clause,entry))
    }
   }
  }catch{
   loaded=false
   host.textContent='Crossing proof unavailable. Close and reopen to retry. The explanation is editorial.'
  }
 }
 return details
}

const fold=t=>Math.abs(t-2*Math.round(t/2))
export function meeting(phase){
 // Bisect the increasing difference. The upper endpoint can be a tangency.
 if(phase===0||phase===2)return 0
 if(phase===0.5)return 0.5
 let left=0,right=0.5
 for(let n=0;n<56;n++){
  const p=(left+right)/2
  if(Math.sqrt(2*p)<fold(phase+p))left=p
  else right=p
 }
 return (left+right)/2
}
export function attachCrossing(reader){
 const box=crossingExample()
 reader.querySelector('.strategy').after(box)
 return box
}

export function crossingExample(prefix=''){
 const box=document.createElement('details')
 box.id=prefix+'crossing'
 box.className='crossingExample'
 box.innerHTML='<summary>Explore the crossing · Why only one meeting?</summary>'+
  '<p>Take K = 1 and 0 ≤ p ≤ ½. The folded phase f is the distance from ψ + p to the nearest even integer. Its height changes by at most the distance travelled.</p>'+
  '<div class="plot"><svg viewBox="0 0 202 322" role="img" aria-label="Branch and folded phase with equal units on both axes">'+
  '<path d="M37 18H177V298H37Z M37 158H177 M107 18V298" stroke="#cadad6" fill="none"/>'+
  '<g fill="currentColor" font-size="12"><text x="19" y="23">1</text><text x="13" y="162">½</text><text x="19" y="301">0</text><text x="34" y="316">0</text><text x="104" y="316">¼</text><text x="171" y="316">½</text><text x="190" y="316">p</text></g>'+
  '<g transform="translate(37 298) scale(280 -280)" fill="none"><path id="'+prefix+'branchLine" stroke="#007363" stroke-width=".012"/><path id="'+prefix+'phaseLine" stroke="#a25116" stroke-width=".01" stroke-dasharray=".025 .014"/><g id="'+prefix+'meeting"></g></g></svg>'+
  '<div><b class="branchLabel">Solid · branch u</b><p id="'+prefix+'branchFormula"></p><b class="phaseLabel">Dashed · folded phase f</b>'+
  '<label>Phase ψ = <output id="'+prefix+'phaseValue" for="'+prefix+'phase"></output><input id="'+prefix+'phase" type="range" min="0" max="200" value="75" step="1"></label>'+
  '<label><input id="'+prefix+'weak" type="checkbox"> Weaken expansion at ψ = 0</label>'+
  '<p id="'+prefix+'meetingText" role="status"></p></div></div><p id="'+prefix+'crossingReason"></p>'+
  '<p>Illustrative functions. Lean checked the strict model for every phase and the weak model at phase zero. The plot uses numerical coordinates. <a href="lean/CrossingExample.lean" target="_blank">Read the Lean checks ↗</a></p>'
 const get=id=>box.querySelector('#'+prefix+id)
 const phase=get('phase'),weak=get('weak')
 let saved=phase.value
 function draw(){
  const w=weak.checked,psi=Number(phase.value)/100
  get('branchFormula').textContent=w?'p + max(0, 2p − ½)':'√(2p)'
  get('phaseValue').textContent=psi.toFixed(2)
  phase.setAttribute('aria-valuetext',psi.toFixed(2))
  // With height t, p=t²/2. This quadratic Bézier is exact.
  get('branchLine').setAttribute('d',w?'M0 0L.25 .25L.5 1':'M0 0Q0 .5 .5 1')
  const kink=Math.ceil(psi)-psi
  const points=kink>0&&kink<.5?[0,kink,.5]:[0,.5]
  get('phaseLine').setAttribute('d','M'+points.map(p=>p+' '+fold(psi+p)).join('L'))
  const p=meeting(psi)
  get('meeting').innerHTML=w?'<path d="M0 0L.25 .25" stroke="#3558a0" stroke-width=".03" opacity=".7"/>':
    '<circle cx="'+p+'" cy="'+Math.sqrt(2*p)+'" r=".019" fill="#3558a0" stroke="white" stroke-width=".005"/>'
  get('meetingText').textContent=w?'Every p from 0 to ¼ is a root.':'One root · p ≈ '+p.toFixed(4)
  get('crossingReason').textContent=w?
   'The endpoints are unchanged. Now u − p stays zero through ¼. The blue segment marks all meetings. This weak branch has a corner and does not satisfy the analytic lemma.':
   'For p < q, the difference of the two square roots equals 2(q − p) divided by their sum. That sum is less than 2, so the branch gains more than q − p. The folded phase cannot keep up.'
 }
 phase.oninput=draw
 weak.onchange=()=>{
  if(weak.checked){saved=phase.value;phase.value='0'}else phase.value=saved
  phase.disabled=weak.checked
  draw()
 }
 draw()
 return box
}
