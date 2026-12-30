import {rankEvidence} from './kernel-rank.js'
import {pairEvidence} from './pair-steps.js'
import {kernelEvidence} from './finder.js'
import {positionReview,positionVerdicts} from './position-reviews.js'
import {escape as e} from './term.js'
import {cuspEvidence} from './cusp-window.js'
import {endpointEvidence,endpointChallenge,checkEndpointSource} from './endpoint-steps.js'

const revealed=new Set()

export function proofSteps(z,t){
 return pairEvidence(z,t)||cuspEvidence(z,t.sha)||endpointEvidence(z,t.sha)||kernelEvidence(z,t)||rankEvidence(z,t)
}

export function stepGuide(z,t){
 const evidence=proofSteps(z,t)
 if(!evidence||evidence.kernel)return ''
 return '<section class="proofSteps"><h4>'+e(evidence.title)+'</h4>'+
  (evidence.question?endpointChallenge(evidence):'<p>'+e(evidence.intro)+'</p>')+
  evidence.steps.map(([heading,text,links],i)=>'<section><strong>'+(i+1)+' · '+e(heading)+'</strong><p>'+e(text)+'</p>'+
   links.map(([label,path])=>'<button data-route="'+path+'">'+e(label)+' →</button>').join('')+'</section>').join('')+
  '<p>'+e(evidence.note||'These steps are editorial. The buttons locate expressions in the archived proof.')+'</p></section>'
}

export function restoreStep(host,z,t,path,targets){
 const step=host.querySelector('.proofSteps,.kernelSteps')
 if(!step)return
 const check=step.querySelector('.endpointCheck')
 if(check){
  const question=check.closest('details')
  question.open=revealed.has(t.sha)
  question.ontoggle=()=>{
   if(!question.isConnected)return
   if(question.open)revealed.add(t.sha)
   else revealed.delete(t.sha)
  }
  checkEndpointSource(check,endpointEvidence(z,t.sha).theorem)
 }
 const verdicts=positionVerdicts(targets)
 for(const button of step.querySelectorAll('button')){
  const index=targets.findIndex(t=>t.path===button.dataset.route)
  if(index<0)continue
  if(step.classList.contains('kernelSteps')&&verdicts[index]==='No local reviews')continue
  const mark=document.createElement('span')
  mark.className='useVerdict'
  mark.textContent=verdicts[index]
  button.append(mark)
 }
 const back=[...step.querySelectorAll('button')].findLast(x=>x.dataset.route===path)
 if(back){
  const details=back.closest('details')
  if(details)details.open=true
  back.focus({preventScroll:true})
  back.scrollIntoView({block:'center'})
 }
}

export function stepContext(host,evidence,path,positions,requested){
 if(!evidence)return
 for(const [heading,text,links] of evidence.steps){
  const link=links.find(([,route])=>route===path)
  if(!link)continue
  const target=positions.find(item=>item.path===path)
  if(evidence.kernel){
   const box=host.querySelector('.kernelCall')
   if(!box)return
   box.insertAdjacentHTML('beforeend','<button data-back-step="'+path+'">Return to the seven calls</button>')
   if(target)positionReview(box,target,requested)
   return
  }
  host.insertAdjacentHTML('beforeend','<div class="inputTrace"><b>'+e(heading)+'</b><p class="inspection">'+e(text)+'</p>'+
   '<button data-back-step="'+path+'">Return to '+e(link[0])+'</button></div>')
  if(target)positionReview(host.lastElementChild,target,requested)
 }
}
