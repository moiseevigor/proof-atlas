import {orientation} from './orientation.js'
import {digest} from './clauses.js'
import {follow} from './term.js'

const prefix='JacobiCore.RiccatiDeficit.'
const hashes={
 1416:'73dd6c561674f21d43371885b40fbf1ba48362feab80c0d65d6a9484779fce07',
 1417:'ec9c6bddbdb7c1cb7ea13539c392bb94d1f980de6265ba1d2caa4adeb3c05f8e'
}
const body=n=>'/body'.repeat(n)
const fn=n=>'/fn'.repeat(n)
const deficit='value'+body(11)+'/fn/arg'+body(8)+'/fn/arg'
const slope='value'+body(12)
const weight='type'+body(6)
const links=[
 [1417,deficit+body(2)+'/value/fn/fn/arg'+fn(6),'JacobiData.T1_T2_same_sign','Common sign','The proof splits into the two possible common signs to turn the magnitude of the sum into the sum of magnitudes. Neither case alone fixes the sign of the derivative.'],
 [1417,deficit+body(5)+'/value/fn/fn','JacobiData.T1_mul_T2','Product identity','The product supplies the scale used to turn 2xv into one after multiplication by the weight.'],
 [1417,weight+'/fn/arg/arg/fn/fn',prefix+'weight','Positive weight','The first conjunct states that the weight is strictly positive. A zero weight would make the gap vanish even with unequal terms.'],
 [1417,weight+'/arg/arg/fn/arg/fn/fn',prefix+'weight','Weighted square','The second conjunct uses the very same weight in the gap formula. Here it multiplies the square. Positivity is in the first conjunct.'],
 [1416,slope+'/fn/arg'+fn(6),prefix+'unit_slope_iff','Unit slope','The proof converts 0 < y < 1 into 0 < z < 1 using z = 1 − y. This call supplies both the absolute slope bound and its equality criterion.'],
 [1416,slope+'/arg/body/body/arg/arg/arg/body/arg'+fn(7),'JacobiData.Hp_ne_of_H_zero','Simple zeros','A separate derivative argument proves that H′ is nonzero at a zero of H. The square identity alone cannot rule out equality on an interval.']
]
const cases=[
 ['Positive pair · 4 and 1',4,1,1],
 ['Negative pair · −4 and −1',-4,-1,1],
 ['Negative pair with s < 0',-4,-1,-1],
 ['Equal magnitudes · 4 and 4',4,4,1],
 ['Remove the common sign · 4 and −4',4,-4,1]
]

export async function slopeGuide(book,claim,fragment,terms){
 if(claim.id!=='lem:riccati'||book.sha!=='69d016b9c5f96c98ac0fc534838f99af7d8c05095c53c8a3a1a5dfbd0b2f694d'||
    await digest(fragment)!=='35921b4e11089297ea6433b97163f5b52ce2846c857eea553bd3f6dbbe11bede')return
 const guide=document.createElement('details')
 guide.className='slopeGuide'
 guide.innerHTML='<summary>How does the first bracket give u′ ≥ 1 instead of |u′| ≥ 1?</summary>'+
  '<p>Lemma 3.2 gives <b>|u′| ≥ 1</b>. To decide which way the phase moves, use z′ = (T₁ + T₂)/(ds). Since d is positive and the interior changes from z to r to u have positive derivatives, u′ has the sign of (T₁ + T₂)/s.</p>'+
  '<p>Put x = √|T₁| and v = √|T₂|. Inside the interval, both are positive. The common sign prevents cancellation, so |u′| = (x² + v²)/(2xv). Subtracting one leaves (x − v)²/(2xv).</p>'+
  '<label>Test the algebra<select>'+cases.map(([label],i)=>'<option value="'+i+'">'+label+'</option>').join('')+'</select></label>'+
  '<output aria-live="polite"><strong></strong><span></span></output>'+
  '<p>These are algebra examples. They do not assert that a particular phase realizes the numbers.</p>'+
  '<p><b>On the first bracket</b> (Theorem 3.4, lines 498–504), s and f₁ are positive and β₁ is negative. With q and ε positive this makes a = f₁/q and b = −β₁/ε positive. Both terms are positive, so here u′ ≥ 1.</p>'+
  '<p>Equality can occur at a point. Ruling out an interval of equality needs more than a square. The proof also shows that H = T₁ − T₂ has only simple zeros in the interior.</p>'
 const select=guide.querySelector('select')
 select.onchange=()=>{
  const [,a,b,s]=cases[select.selectedIndex]
  const x=Math.sqrt(Math.abs(a)),v=Math.sqrt(Math.abs(b))
  const valid=a*b>0
  guide.querySelector('strong').textContent='T₁ + T₂ = '+(a+b)+' · s '+(s>0?'>':'<')+' 0'
  guide.querySelector('span').textContent=valid&&x===v?'u′ = 1. Equal magnitudes make the squared difference zero.':valid?
   'u′ = '+((a+b)*s<0?'−':'')+((x*x+v*v)/(2*x*v))+'. The absolute slope exceeds 1 by '+((x-v)**2/(2*x*v))+'.':
   'The sum cancels. Its magnitude is 0, while |T₁| + |T₂| = 8. This violates the common-sign hypothesis, so the slope formula cannot be applied.'
 }
 select.onchange()
 if(Object.keys(hashes).every(id=>claim.ids.includes(+id)&&terms[id]?.sha===hashes[id])){
  guide.insertAdjacentHTML('beforeend','<small>Inspect Lean · selected occurrences</small><div>'+
   links.map((row,i)=>'<button data-slope="'+i+'">'+row[3]+'</button>').join('')+'</div>')
  guide.append(orientation())
 }
 return guide
}

export function slopePosition(index){
 const [id,route]=links[index]
 return {id,route,view:'tree',phrase:'',clause:''}
}

export function slopeNote(context,z,id,t,path,caller){
 const index=links.findIndex(row=>row[0]===id&&row[1]===path)
 if(index<0||hashes[id]!==t.sha||z.name!==t.name)return
 const {node}=follow(z,path)
 const [,,name,title,text]=links[index]
 if(z.kind[node]!==4||z.payloads[node].name!==name)return
 context.insertAdjacentHTML('beforeend','<div class="why slopeNote"><small>Editorial reading · '+title+'</small><p>'+text+'</p>'+
  (caller?.slope!==undefined?'<button data-caller>Return to the sign check →</button>':'')+'</div>')
}
