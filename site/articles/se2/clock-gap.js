import {digest} from './clauses.js'
import {follow} from './term.js'

const birth='value'+'/body'.repeat(13)+'/arg/body/body/body/fn/arg/body/arg/body/arg/arg/fn/arg/fn/arg/arg'
export const links=[
 [1085,'Order the momenta','On the same signed arm the modulus decreases. Together with the decreasing drift target and the momentum product this makes the right momentum larger.'],
 [1082,'Differentiate the gap','First variation is supplied by the two clock roots. Subtract their derivatives and use the momentum comparison. This gives a rate.'],
 [1081,'Prove the gap increases','The positive derivative in the interior and continuity on the closed interval give strict increase. No derivative at the fold is required.'],
 [1081,'Find the shared clock','This use of birth sets the initial gap to zero. Strict increase then makes the later gap positive. The argument assumes the two continuous clocks exist throughout the interval.',birth]
]

export function clockPosition(i,terms){
 const [id,,,route]=links[i]
 return {book:2,claim:45,id,route:route||terms[id].path,view:'tree'}
}
export function clockNote(context,z,id,t,path){
 const row=links.find(([key,,,route])=>id===key&&path===(route||t.path))
 if(!row)return
 if(path===birth){
  const {node,scope}=follow(z,path)
  const binder=scope[z.payloads[node].index]
  if(z.kind[node]!==0||binder?.path!=='value'+'/body'.repeat(10)||z.payloads[binder.node].binderName!=='birth')return
 }
 context.insertAdjacentHTML('beforeend','<div class="why clockNote"><small>Editorial reading · '+row[1]+'</small><p>'+row[2]+'</p><button data-clock-back>Return to the slice →</button></div>')
}

export async function clockGuide(book,claim,fragment,terms,saved){
 if(book.sha!=='a0024f75503afecda69ac4287fd079f62bf2a2289237240174026bff6269c4e3'||
    claim.id!=='thm:general-pair-order'||await digest(fragment)!=='b30728e9d9862e6cc773aee7d30564a7c200809d29d350f4cab8fc95660319c7')return
 const refs=[1081,1082,1085].map(i=>[terms[i]?.path,terms[i]?.dep,terms[i]?.name,terms[i]?.sha])
 const matched=links.every(([id])=>claim.ids.includes(id))&&await digest(JSON.stringify(refs))==='89511919d0f3a0604d153d5133929257b79db6a959a3185f6b894b50a67de120'
 const guide=document.createElement('details')
 guide.className='foldPath clockGap'
 guide.innerHTML=`<summary>Does a growing gap tell us who arrives first?</summary>
 <p>Take two regular sources on the same signed period arm. First variation identifies the rate of each clock with its momentum. The right momentum is larger, so the gap Tᵣ − Tₗ grows.</p>
 <p>But u − 2 grows even when it is negative. The Lean argument starts the two continuous clocks together, so their gap grows from zero. What if the two outer endpoints came from different pairs?</p>
 <small>Illustrative graph · g(x) = (x² − 1)²</small>
 <p>The shaded region lies between g and the target height 2. Move the horizontal slice to see which endpoints belong together. This model illustrates the proof technique, without representing an SE(2) source graph.</p>
 <svg viewBox="0 0 360 236" role="img" aria-label="Two valleys separated by a peak at height one"></svg>
 <label>Slice height v <input type="range" min="0" max="2" step="0.05"></label>
 <output aria-live="polite"></output>
 <p>Below the peak, pairing only the two outer roots would include the gap between the intervals. The paper instead adds the right minus left momentum on each interval, then integrates those sums over the heights. Every nondegenerate interval contributes positively.</p>
 <details><summary>Must momentum increase everywhere inside a slice?</summary>
 <p>Try the model momentum λ(x, v) = 3 + x + g(x) − v. At each endpoint g(x) = v, so the momentum difference is just the interval width. The sum below changes with the slider.</p>
 <p class="widths"></p>
 <p>Yet at x = ½ and v = 1.5, inside the region, the horizontal derivative is 1 + 4x(x² − 1) = −½. A positive integral across an interval allows a negative derivative on part of it.</p></details>
 <p>Why does this give the clock gap? Extend each clock vertically to the target level by adding the integral of momentum from g(a) to the target. At the two endpoints nothing is added. In the derivative, first variation cancels the moving lower limit. Integrating across the component and exchanging the order of integration gives the horizontal slices.</p>
 <p><b>Scope.</b> This orders endpoints of one connected sublevel component. Comparing different periods needs additional estimates. The linked Lean argument covers a regular pair with a shared starting clock. The general slice identity remains outside these links.</p>
 <button data-fold="2,46">Where does the paper compare different families? →</button>
 <nav aria-label="Clock comparison in Lean"></nav>`
 const nav=guide.querySelector('nav')
 nav.innerHTML=matched?links.map(([,label],i)=>'<button data-clock="'+i+'">'+label+' →</button>').join(''):'Lean links unavailable for this edition.'
 const input=guide.querySelector('input'),svg=guide.querySelector('svg')
 const x=a=>180+100*a,y=v=>216-100*v
 const edge=Math.sqrt(1+Math.sqrt(2))
 const curve=Array.from({length:241},(_,i)=>{
  const a=edge*(i/120-1)
  return x(a)+','+y((a*a-1)**2)
 }).join(' ')
 svg.innerHTML='<polygon points="'+curve+'" fill="#e0f0eb" stroke="#146955" stroke-width="2"/><text x="159" y="12">u = 2</text><g stroke="#ad501b" stroke-width="4" fill="white"></g>'
 function update(){
  const v=+input.value,r=Math.sqrt(1+Math.sqrt(v)),l=Math.sqrt(Math.max(0,1-Math.sqrt(v)))
  const sections=v<1?[[-r,-l],[l,r]]:[[-r,r]]
  svg.querySelector('g').innerHTML=sections.map(([a,b])=>'<line x1="'+x(a)+'" x2="'+x(b)+'" y1="'+y(v)+'" y2="'+y(v)+'"/>'+
   [...new Set([a,b])].map(p=>'<circle cx="'+x(p)+'" cy="'+y(v)+'" r="4"/>').join('')).join('')
  const widths=sections.map(([a,b])=>b-a)
  guide.querySelector('.widths').textContent='Sum of differences ≈ '+widths.map(w=>w.toFixed(3)).join(' + ')+
   (widths.length>1?' ≈ '+(widths[0]+widths[1]).toFixed(3):'')
  const description=v===0?'Two isolated minima. Each has zero width.':v<1?'Two intervals. Add two momentum differences.':v===1?'The intervals meet at the peak. This critical height has zero measure.':'One interval. Use its two outer endpoints.'
  guide.querySelector('output').textContent='v = '+v.toFixed(2)+' · '+description
  input.setAttribute('aria-valuetext',v.toFixed(2)+' · '+description)
 }
 input.value=saved??'0.5'
 input.oninput=update
 update()
 guide.open=saved!=null
 return guide
}
