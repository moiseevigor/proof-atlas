import {digest} from './clauses.js'
// The five period rows are manuscript data, not outputs of the Lean packets.
const edition='a0024f75503afecda69ac4287fd079f62bf2a2289237240174026bff6269c4e3'
const stops=[
 [43,'prop:period-action-example','Nine at u = 6'],
 [44,'prop:nine-source-interval','Two folds'],
 [25,'prop:global-winding','One per nonzero winding'],
 [1,'thm:winding','Distinct labels'],
 [31,'cor:zero-winding-regimes','The full fiber']
]
const counts=[
 ['Before the first fold',[3,2,2,0]],
 ['At the first fold',[3,3,2,0]],
 ['Between folds · u = 6',[3,4,2,0]],
 ['At the second fold',[3,4,2,1]],
 ['After the second fold',[3,4,2,2]]
]
export const evidence=[
 [25,1227,'89885a11eab7762fadb9d976753a40d1244bf4dee5e992fe9ec3cbf3dd88a076','One source per nonzero label','Existence alone would allow several sources per label. This theorem also gives uniqueness for each fixed nonzero winding.'],
 [1,1232,'7b466ee9cbce6ef5ed1416ced298a292794c7fb29cbb811cf809ad8c6be8fe50','One label per source','Uniqueness for the Hamiltonian equations fixes the lifted heading. Two different labels cannot count the same initial data and time.'],
 [1,1226,'d59e4945abe34c8f3546b8745a773cbb7b5f1325565e52931c68d954c59f8ed8','Index the nonzero part','The equivalence identifies the nonzero family with the nonzero integers. It leaves out every zero-winding source.'],
 [43,752,'efd56ec092761974656cae96287fc4cf090ef7dce0cb1c2aa2939d2350792537','Specialize to u = 6','At (48/25, −264/25, 2 arctan(3/4)), this call proves countable infinitude for nonzero winding. The nine zero-winding sources are outside this result.'],
 [31,749,'27350563d78cb3c0e79915d045405292df75b5d4d83e371ce9180de74825b485','Add disjoint families','The equivalence splits the full fiber into the zero-winding sources and one copy of the nonzero integers.'],
 [31,751,'7d93b2c3cb51026954686842d719836d3a4dd6e3df90005cbf1562d08274ff60','Why infinitely many?','The nonzero family injects into the full fiber. No bound on winding zero is needed for infinitude.'],
 [31,750,'6e92b129e94652f46703d0c59a53a6b297fdd0e47f03c9811af887bc6a9edcb2','Why only countably many?','The full fiber is countable exactly when the zero-winding part is countable. The finite table supplies that premise for this example. This equivalence alone supplies no numerical count.']
]
export async function windingGuide(book,claim,terms,saved){

 if(book.sha!==edition||!stops.some(([j])=>j===claim))return
 if(stops.some(([j,id])=>book.claims[j]?.id!==id))return
 const refs=evidence.map(([,id])=>[terms[id]?.path,terms[id]?.dep,terms[id]?.name])
 const matched=evidence.every(([j,id,sha])=>terms[id]?.sha===sha&&book.claims[j].ids.includes(id))&&
  await digest(JSON.stringify(refs))==='041b36741b513938288e9a71865a2d2114f46490a2169da7f1c5e81eac8d3a94'
 const guide=document.createElement('details')
 guide.className='foldPath winding'
 guide.innerHTML='<summary>How can nine sources be part of an infinite fiber?</summary>'+
  '<small>Editorial reading path · Paper III</small>'+
  '<p>Count initial momenta and positive travel time. A lifted heading ends at θ + 2πℓ. The integer ℓ records net turns. The period of a rotating source is a different index.</p>'+
  '<p>Take (U, V, W) = (u, 3, ¾) with 5.5 ≤ u ≤ 6.5. V ≠ 0 ensures displacement and W = tan(θ/2) gives 0 &lt; θ &lt; π. So every nonzero winding contributes exactly one source.</p>'+
  '<div class="window"><label>Position along the target line<select>'+counts.map(([label],i)=>'<option value="'+i+'">'+label+'</option>').join('')+'</select></label>'+
  '<p>Winding zero · sources by period</p><div class="periods"></div>'+
  '<label>Include windings from −M to M <input type="range" min="0" max="6" step="1"></label>'+
  '<output aria-live="polite"></output></div>'+
  '<p>At a fold, count the meeting pair once. Period one gains the first pair and period three gains the second. Increasing M by one adds two sources, one in each direction. Every finite window omits further windings. The full fiber is countably infinite.</p>'+
  '<details><summary>Would one source per nonzero label suffice to prove the full fiber is countably infinite?</summary>'+
  '<p>Check two gaps. First, two labels must never name the same source. Uniqueness of the lifted heading rules that out. Second, the sources at winding zero must themselves be countable. Here the table gives a finite count.</p></details>'+
  '<p>Proposition 6.22 supplies the period table. The linked Lean calls concern winding classes and their combination. None establishes the five numerical rows.</p>'+
  '<nav aria-label="Winding argument">'+stops.map(([j,,title])=>{
   const text=book.claims[j].number+' · '+title
   return j===claim?'<b aria-current="step">'+text+'</b>':'<button data-fold="2,'+j+'">'+text+' →</button>'
  }).join('')+'</nav><details class="windingLinks"><summary>Inspect seven Lean references</summary>'+
  evidence.map(([,id,,title])=>'<button data-winding="'+id+'">'+title+' →</button>').join('')+'</details>'
 if(!matched)guide.querySelector('.windingLinks').replaceWith('Lean links unavailable for this edition.')
 guide.open=!!saved
 const select=guide.querySelector('select'),slider=guide.querySelector('input')
 select.value=String(saved?.row??2)
 slider.value=String(saved?.limit??2)
 function update(){
  const row=counts[+select.value][1],m=+slider.value
  const total=row.reduce((n,x)=>n+x,0)
  guide.querySelector('.periods').innerHTML=row.map((n,i)=>'<span>Period '+i+'<b>'+n+'</b></span>').join('')
  guide.querySelector('output').textContent=(m?'ℓ = −'+m+' … +'+m:'ℓ = 0')+' · '+total+' + '+2*m+' = '+(total+2*m)+' sources'
  slider.setAttribute('aria-valuetext','M = '+m+', '+(total+2*m)+' sources')
 }
 select.onchange=slider.oninput=update
 update()
 return guide
}
export function windingPosition(id){
 const [claim]=evidence.find(([,key])=>key===id)
 return {book:2,claim,id,view:'tree'}
}
export function windingNote(context,id,term,path){
 const row=evidence.find(([,key])=>key===id)
 if(!row||term.sha!==row[2]||term.path!==path)return
 context.insertAdjacentHTML('beforeend','<div class="why windingNote"><small>Editorial reading · '+row[3]+'</small><p>'+row[4]+'</p><button data-show-winding="'+id+'">Return to the winding count →</button></div>')
}
