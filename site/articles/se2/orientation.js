import {fetchPacket,follow,geometry} from './term.js'

const archive='c7d8e08f922765a422dd2ece35710da9ffd48a4674ee6c5ecf99e1c214569a84'
const lift='d80201a9f1d04ab954563de1040d3216dc7ecbc336adde333c7272c9f79b0a04'
const sign='value/body/body/body'+'/fn'.repeat(19)+'/arg'
const positions=[
 [392,sign,83,'Left · +1','The ninth constructor argument supplies 1. Expand the literal under the application.'],
 [432,sign,84,'Right · −1','Neg.neg is applied to 1 in the same argument.'],
 [693,'value/body/body/fn/arg/fn/arg/fn',22,'Scale','This occurrence of ε multiplies u.'],
 [693,'value/body/body/arg/fn/arg/fn/arg/arg/fn',22,'Offset','The same ε occurs in the constant offset. That part disappears on differentiation.'],
 [647,'value/body/body/body/value/arg/arg/fn/fn/fn',424,'Differentiate','The derivative proof for the lift invokes hasDerivAt_u for the original function.'],
 [659,'value/body/body/body/body/value/fn/fn/fn/fn/fn/fn',339,'Magnitude','slope_bound_abs supplies the magnitude of the slope.'],
 [659,'value/body/body/body/body/body/value/fn/fn/fn',363,'Direction','ε_zp_pos supplies the sign information about z′ on the open bracket.'],
 [658,'value/body/body/body/fn/fn/fn',46,'Combine','one_le_ε_deriv_u gives the bound for the signed derivative.'],
 [984,'value/body/arg/arg/arg/body/body/fn/fn/arg/fn/fn/fn',1041,'Cell theorem','The final conjunct uses one_le_uup to bound the derivative of the oriented lift.']
]

export function orientation(){
 const card=document.createElement('details')
 card.className='orientation'
 card.innerHTML='<summary>Does u increase on both brackets?</summary>'+
  '<p>In Theorem 4.1 the oriented lift ũ has slope at least one in each open bracket. What follows for u′ on the right?</p>'+
  '<button data-answer="up">u′ ≥ 1</button><button data-answer="down">u′ ≤ −1</button>'+
  '<p role="status"></p><div hidden><p>Here ε is the bracket sign. Write ũ = εu + (1 − ε)K/2, holding K fixed.</p>'+
  '<p><b>Left (+1)</b> · ũ = u, so u′ ≥ 1. The first bracket of Theorem 3.4 is the left bracket of cell zero.</p>'+
  '<p><b>Right (−1)</b> · ũ = K − u, so ũ′ = −u′ ≥ 1. The reflection reverses the inequality for u′.</p>'+
  '<small>Inspect Lean · published-15 archive</small><div></div>'+
  '<p>These six declarations have archived kernel passes. The cell theorem below comes from the article index. The connection by name is an editorial comparison across archives.</p>'+
  '<div></div><section tabindex="-1" hidden></section></div>'
 const reveal=card.querySelector('div')
 const panel=card.querySelector('section')
 const groups=reveal.querySelectorAll('div')
 for(const button of card.querySelectorAll('[data-answer]'))button.onclick=()=>{
  card.querySelector('[role=status]').textContent=button.dataset.answer==='down'?'Correct. The right branch decreases.':'Check which function increases. On the right it is K − u.'
  reveal.hidden=false
 }
 let pending
 positions.forEach(([id,path,target,label,note])=>{
  const button=document.createElement('button')
  button.textContent=label
  groups[Number(id===984)].append(button)
  button.onclick=async()=>{
   const reader=card.closest('#reader')
   const originalTop=button.getBoundingClientRect().top
   pending?.abort()
   const request=pending=new AbortController()
   panel.hidden=false
   panel.textContent='Checking archived term…'
   try{
    const z=id===984?await fetchPacket(id,lift,request.signal):(await fetchPacket('orientation',archive,request.signal))[id]
    if(request.signal.aborted)return
    if(follow(z,path).node!==target)throw Error('Changed occurrence')
    function show(route){
     panel.innerHTML='<button data-back>Back to '+label+'</button><p><b>'+z.name+'</b></p><p>'+note+'</p>'+geometry(z,{path},route)
     panel.querySelector('[data-back]').onclick=()=>{
      panel.hidden=true
      button.focus({preventScroll:true})
      reader.scrollTop+=button.getBoundingClientRect().top-originalTop
     }
     for(const link of panel.querySelectorAll('[data-route]'))link.onclick=event=>{
      event.stopPropagation()
      show(link.dataset.route)
     }
     panel.focus({preventScroll:true})
     panel.scrollIntoView({block:'start'})
    }
    show(path)
   }catch{
    if(request.signal.aborted)return
    panel.textContent='Could not verify this term. Select '+label+' to retry.'
    panel.focus()
   }
  }
 })
 return card
}
