import {digest} from './clauses.js'
import {follow} from './term.js'

const source='lean/PairClockAnchors.lean'
const edition='9f1678554fb36335e405f8bef1f67fa030902ca461e0bcb927d58a7803c5e09a'
const old='005622e357b330cf1a7b24d5d2f8b3321adbdd43b9ec57fa69c80ec640030d96'
const birth='3b3ae96c0b7a7b6548586a0016aa184b6d585d9981e28ae3f680f655a9b7256f'
const order='type/body/body/domain'
const distinct='type/body/body/body/domain'
const choice=new Map()
const minus=([a,b],[c,d])=>[a*d-c*b,b*d]
const fraction=text=>text.split('/').map(BigInt)
const exact=pair=>pair.join('/')
function decimal([n,d]){
 const abs=n<0n?-n:n
 const digits=String(abs*1000000n/d).padStart(7,'0')
 return (n<0n?'−':'')+digits.slice(0,-6)+'.'+digits.slice(-6)
}

export function comparisons(text,earlier){
 const list=name=>text.split('def '+name+' :')[1].split('![')[1].split(']')[0].split(',').map(x=>x.trim())
 const upper=list('baseUpper').map(fraction)
 const lower=list('baseLower').map(fraction)
 const family=list('baseFamily').map(Number)
 const start=fraction(text.match(/upperBirthLower : ℚ := ([0-9/]+)/)[1])
 const limit=earlier?[457n,10000n]:[2524n,1000n]
 const rows=[]
 for(let i=0;i<9;i++){
  for(let j=0;j<(earlier?9:1);j++){
   const left=earlier?lower[j]:start
   const gap=minus(minus(left,upper[i]),[4n,3n])
   const [surplus]=minus(gap,limit)
   rows.push({i,j,first:family[i],second:family[j],left,right:upper[i],gap,limit,
    applies:!earlier||i<j&&family[i]!==family[j],pass:surplus>0n})
  }
 }
 return rows
}

const route=(path,label)=>'<button data-route="'+path+'">'+label+' →</button>'
function check(z,t){
 if(t.sha!==old&&t.sha!==birth)return false
 if(z.payloads[z.value].name!==t.name+'._proof_1_1')return false
 for(const [path,name] of t.sha===old?[[order+'/fn/fn/fn/fn','LT.lt'],[distinct+'/fn/fn/fn','Ne']]:[['type/domain/fn','Fin']]){
  if(z.payloads[follow(z,path).node].name!==name)return false
 }
 return true
}

export function marginContext(host,z,t,path){
 if(!check(z,t))return
 const text=path==='value'?'This constant has the full quantified statement as its type. The proof here supplies no separate input binders.':
  t.sha===old&&path===order?'The earlier index must come first. Reversing the pair changes which lower and upper bounds are subtracted.':
  t.sha===old&&path===distinct?'The two families must differ. Even an increasing pair such as 5 and 6 can fail the bound without this condition.':
  t.sha===birth&&path==='type/domain'?'Fin 9 allows exactly the indices 0 through 8. The birth comparison has no family restriction.':''
 if(text)host.insertAdjacentHTML('beforeend','<div class="marginNote">'+text+'<br><button data-view="read" data-back-comparison>Return to comparison</button></div>')
}

export async function marginGuide(host,z,t,returning){
 if(!check(z,t))return
 const earlier=t.sha===old
 const box=document.createElement('section')
 box.className='anchorMargins'
 box.textContent='Checking the archived rational bounds…'
 host.after(box)
 try{
  const raw=await (await fetch(source)).text()
  if(await digest(raw)!==edition)throw Error()
  const rows=comparisons(raw,earlier)
  const valid=rows.filter(r=>r.applies)
  const least=valid.reduce((a,b)=>minus(a.gap,b.gap)[0]<0n?a:b)
  const same=rows.filter(r=>r.i<r.j&&r.first===r.second)
  const options=Array.from({length:9},(_,i)=>'<option>'+i+'</option>').join('')
  const field=(name,label)=>'<label>'+label+'<select name="'+name+'">'+options+'</select></label>'
  box.innerHTML='<h4>'+(earlier?'Why require different families?':'How close is the last clock?')+'</h4><p>'+
   (earlier?'Subtract the earlier upper bound and the 4/3 allowance from the later lower bound. Try removing one hypothesis at a time.':
   'Subtract each earlier upper bound and the 4/3 allowance from the fixed birth lower bound. All nine indices are allowed.')+'</p>'+
   '<div class="pick">'+field('i','Earlier i')+(earlier?field('j','Later j'):'')+'</div>'+
   '<button data-example="least">Tightest valid case</button>'+
   (earlier?'<button data-example="same">Same family</button><button data-example="reverse">Reverse order</button>':'')+
   '<div class="marginResult" role="status"></div><details><summary>Exact arithmetic and scope</summary><p class="values"></p><p>'+
   valid.filter(r=>r.pass).length+' of '+valid.length+' eligible comparisons pass.'+
   (earlier?' Among increasing pairs in the same family, '+same.filter(r=>r.pass).length+' of '+same.length+' pass.':'')+
   ' The browser compares exact fractions. Displayed decimals are truncated to six places. The interval construction is external.</p>'+
   '<a href="'+source+'" target="_blank">Archived rational bounds ↗</a></details>'+
   '<p>The compiled proof refers to one helper theorem with the complete statement.</p>'+
   (earlier?route(order,'Index order')+route(distinct,'Different families'):route('type/domain','Nine indices'))+route('value','Proof helper')
  const [first,second]=box.querySelectorAll('select')
  function display(row){
   choice.set(t.sha,[row.i,row.j])
   first.value=row.i
   if(second)second.value=row.j
   const reason=earlier?('Families '+row.first+' and '+row.second+'. '+
    (row.applies?'Both conditions hold.':(row.i>=row.j?'Index order fails. ':'')+(row.first===row.second?'Families coincide.':''))):'Index '+row.i+' is in range.'
   const verdict=row.applies?'Within the theorem': 'Outside the theorem'
   box.querySelector('.marginResult').innerHTML='<b>'+verdict+'</b><p>'+reason+'</p><p>'+
    (earlier?'Lower '+row.j:'Birth lower')+' − upper '+row.i+' − 4/3 ≈ '+decimal(row.gap)+'</p>'+
    (row.pass?'Passes':'Fails')+' the strict bound '+(earlier?'0.0457':'2.524')+'.'+
    (!row.applies&&!row.pass?' This rules out dropping '+(row.first===row.second&&row.i>=row.j?'both conditions':row.first===row.second?'the family condition':'the order condition')+'.':'')
   box.querySelector('.values').textContent=exact(row.left)+' − '+exact(row.right)+' − 4/3 '+(row.pass?'>':'≤')+' '+exact(row.limit)
  }
  const pick=(i,j)=>display(rows.find(r=>r.i===i&&r.j===j))
  box.onchange=()=>pick(Number(first.value),Number(second?.value||0))
  for(const button of box.querySelectorAll('[data-example]')){
   button.onclick=()=>button.dataset.example==='least'?display(least):button.dataset.example==='same'?pick(5,6):pick(5,4)
  }
  if(choice.has(t.sha))pick(...choice.get(t.sha))
  else display(least)
  if(returning&&box.isConnected){
   const result=box.querySelector('.marginResult')
   result.tabIndex=-1
   result.focus({preventScroll:true})
   result.scrollIntoView({block:'center'})
  }
 }catch{
  box.textContent='The archived bounds could not be checked. Comparison unavailable.'
 }
}
