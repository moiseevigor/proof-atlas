import {digest} from './clauses.js'

const manuscript='a0024f75503afecda69ac4287fd079f62bf2a2289237240174026bff6269c4e3'
const fragmentHash='7643e8fd53f96a3bee61adfeb3a63024ac1f85f844cb2a04cc22f44b43ce9fdb'
const references='bcffde94739e9f159de4a1de25763db2a870fb8a5ee3754abc06b9ae1e24d344'
const links=[
 [1203,'Projection rate','The projection derivative is u². Inspect this use inside the proof that a return forces u to vanish.'],
 [1204,'Eliminate spatial momentum','The rotation argument calls the lemma that rules out nonzero spatial momentum.'],
 [1480,'Time and sign','The minimizer criterion first relates the nonzero lift to the travel time and rotation sign.'],
 [1476,'Identity exception','The proof compares a proposed positive minimum with the zero minimum at heading zero.'],
 [1475,'Regularity','The endpoint determinant proof invokes the change of chart for a Hamiltonian family.'],
 [1477,'Length bound','The absolute lifted heading bounds the length of every admissible path with that lift.']
]

// Angles and lengths are integer multiples of π/12 throughout the comparison.
export function lifts(m){
 if(!Number.isInteger(m)||m<=-12||m>12)throw Error('Heading outside the principal interval')
 return [-2,-1,0,1,2].map(winding=>{
  const angle=m+24*winding
  return {winding,angle,time:Math.abs(angle),sign:-Math.sign(angle)||0,
   minimizes:angle!==0&&Math.abs(angle)===Math.abs(m)}
 })
}
function pi(n){
 if(!n)return '0'
 const a=Math.abs(n)
 const divisor=[12,6,4,3,2,1].find(d=>a%d===0)
 return (n<0?'−':'')+(a===divisor?'':a/divisor)+'π'+(divisor===12?'':'/'+(12/divisor))
}

export async function rotationGuide(book,claim,fragment,terms,saved){
 if(book.sha!==manuscript||claim.id!=='lem:orientation'||await digest(fragment)!==fragmentHash)return
 const guide=document.createElement('details')
 guide.className='foldPath rotationGuide'
 guide.innerHTML='<summary>Why can a full turn return without minimizing?</summary>'+
  '<small>Editorial reading guide · Lemma 10.1</small>'+
  '<h3>Why only rotations remain</h3>'+
  '<p>Project the position onto the fixed spatial momentum. The projection ax + by has derivative u², so it cannot decrease. A return makes both endpoint values equal. The projection must be constant, forcing u = 0 inside the interval and, by continuity, at both ends.</p>'+
  '<p>Unit energy now forces angular speed of magnitude one. The momentum has zero component along the heading because u = 0. Differentiating that identity shows its perpendicular component also vanishes. The motion is a pure rotation.</p>'+
  '<h3>Unwrap the heading</h3>'+
  '<p>Adding a whole turn changes the travel time but leaves the final heading unchanged. For winding ℓ the signed angle is θ + 2πℓ. Its distance from zero is the travel time T. The paper’s sign s₁ is opposite to the sign of this angle.</p>'+
  '<div class="turns"><label>Principal heading θ <b></b><input type="range" min="-11" max="12" step="1"></label>'+
  '<div class="presets"><button value="0">Identity</button><button value="6">Quarter turn</button><button value="12">Half turn</button></div>'+
  '<div class="liftRows"></div><output aria-live="polite"></output></div>'+
  '<p>The diagram shows five windings. Every omitted lift has absolute angle at least 5π because |θ| ≤ π. No omitted one can be shortest. The slider samples (−π, π] in steps of π/12.</p>'+
  '<details class="reasoning"><summary>Why compare rotations with every path?</summary>'+
  '<p>Any path has length at least its total angular variation, which is at least the absolute net angle of its lift. A rotation attains this bound. For −π &lt; θ &lt; π, adding a nonzero whole turn gives a strictly larger absolute angle. Only at π does subtracting one turn give a tie.</p>'+
  '<p>At the identity the constant path has length zero. It gives the minimum distance but is excluded from the positive-time unit-speed sources. The full turns are genuine sources, each of positive length.</p>'+
  '<p>Regularity is separate. The determinant (T² − sin² T)/16 is positive for T &gt; 0 because |sin T| &lt; T. This rules out a singular endpoint even for a nonminimizing full turn.</p></details>'
 const slider=guide.querySelector('input'),rows=guide.querySelector('.liftRows')
 slider.value=String(saved?.heading??0)
 guide.querySelector('.reasoning').open=!!saved?.reasoning
 function update(){
  const m=Number(slider.value)
  guide.querySelector('label b').textContent=pi(m)
  slider.setAttribute('aria-valuetext',pi(m))
  for(const button of guide.querySelectorAll('.presets button'))
   button.setAttribute('aria-pressed',String(Number(button.value)===m))
  const list=lifts(m)
  rows.innerHTML=list.map(({winding,angle,time,sign,minimizes})=>
   '<div class="liftRow" data-minimum="'+minimizes+'" data-winding="'+winding+'"><span>ℓ = '+winding+'</span>'+
   '<span class="track" aria-hidden="true"><i style="left:'+((60+Math.min(0,angle))*100/120)+'%;width:'+(time*100/120)+'%"></i></span>'+
   '<strong>'+pi(angle)+'</strong><span class="description">'+
   (time?'T = '+pi(time)+' · s₁ = '+(sign<0?'−1':'+1')+(minimizes?' · Minimizer':''):'Zero time · excluded')+'</span></div>').join('')
  const winners=list.filter(x=>x.minimizes)
  guide.querySelector('output').textContent=m===0?'No positive-time minimizer. The two nearest full turns take 2π each.':
   winners.length===2?'Two minimizers. Windings −1 and 0 both take π.':'One minimizer. Winding 0 takes '+pi(Math.abs(m))+'.'
 }
 slider.oninput=update
 for(const button of guide.querySelectorAll('.presets button'))button.onclick=()=>{
  slider.value=button.value
  update()
 }
 update()
 const data=links.map(([i])=>[i,terms[i]?.name,terms[i]?.sha,terms[i]?.path,terms[i]?.dep])
 if(links.every(([i])=>claim.ids.includes(i))&&await digest(JSON.stringify(data))===references){
  const nav=document.createElement('details')
  nav.className='rotationLinks'
  nav.innerHTML='<summary>Inspect six Lean references</summary>'+links.map(([id,label])=>
   '<button data-rotation="'+id+'">'+label+' →</button>').join('')
  nav.insertAdjacentHTML('beforeend','<p>Separate arithmetic check · <a href="lean/RotationGrid.lean" target="_blank">Integer winding proof ↗</a>. It covers the slider grid for all windings. The continuous argument and the motion equations require the article lemmas.</p>')
  guide.append(nav)
 }
 return guide
}

export function rotationNote(context,id,t,path,caller){
 const row=links.find(([n])=>id===n)
 if(!row||path!==t.path||caller?.rotation!==String(id)||caller.edition!==manuscript)return
 context.insertAdjacentHTML('beforeend','<div class="why"><small>'+row[1]+'</small><p>'+row[2]+'</p><button data-caller>Return to the heading diagram →</button></div>')
}
