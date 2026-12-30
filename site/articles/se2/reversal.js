import {csvRecords,checkedPairs} from './record-links.js'
import {rates} from './rate-trace.js'
import {fetchTerm} from './term.js'
import {markerPositions} from './finder.js'

function add(parent,tag,text=''){
 const el=document.createElement(tag)
 el.textContent=text
 parent.append(el)
 return el
}

function gap(left,right){
 const delta=left[0]*right[1]-right[0]*left[1]
 const d=left[1]*right[1]
 const scaled=(delta<0n?-delta:delta)*1000000n
 if(delta===0n)return 'exact tie'
 if(scaled<d)return 'less than 0.0001 percentage points apart'
 const digits=((scaled+d/2n)/d).toString().padStart(5,'0')
 return 'about '+digits.slice(0,-4)+'.'+digits.slice(-4)+' percentage points apart'
}

function evaluate(pairs,values,common){
 const counts=pairs.map(({pair},i)=>{
  const total=pair[0].value+pair[1].value
  if(values[i]<0n||values[i]>total)throw Error()
  return {pair:[{value:values[i]},{value:total-values[i]}]}
 })
 const calculated=rates(counts,common)
 return {sign:calculated.display.at(-1)[2],fractions:calculated.results.at(-1)}
}

function switchLimits(panel,pairs,model){
 const details=add(panel,'details')
 add(details,'summary','Switch limits and effect per observation')
 add(details,'p','Each h switch closes the original gap by the fraction shown. Each b switch widens it by the same amount. The limits use the recorded counts.')
 const totals=pairs.map(({pair})=>pair[0].value+pair[1].value)
 const sum=values=>values.reduce((a,b)=>a+b,0n)
 const grand=sum(totals)
 const groups=[0,1].map(g=>sum(totals.filter((_,i)=>i%2===g)))
 const list=add(details,'ul')
 pairs.forEach(({label,pair},i)=>{
  const high=i%2===model.high
  const row=totals[i]+totals[i ^ 1]
  const effect=model.method==='common'?row+' / ('+totals[i]+' × '+grand+')':'1 / '+groups[i%2]
  add(list,'li',label+' · h'+i+' ≤ '+pair[high?0:1].value+' · b'+i+' ≤ '+pair[high?1:0].value+' · '+effect)
 })
}

function experiment(panel,source,pairs,model,names,linked){
 const common=model.method==='common'
 const original=pairs.map(p=>p.pair[0].value)
 const changed=original.map((v,i)=>v+(i%2===model.high?-1n:1n)*BigInt(model.moves[i]))
 const last=changed.findLastIndex((n,i)=>n!==original[i])
 const cheaper=changed.slice()
 cheaper[last]+=last%2===model.high?1n:-1n
 const observed=evaluate(pairs,original,common)
 const reversed=evaluate(pairs,changed,common)
 const cost=values=>values.reduce((sum,n,i)=>sum+(n<original[i]?original[i]-n:n-original[i]),0n)
 const opposite=model.high===0?'<':'>'
 if(last<0||cost(changed)!==BigInt(model.minimum)||observed.sign==='='||observed.sign===opposite||
    reversed.sign!==opposite||evaluate(pairs,cheaper,common).sign===opposite)throw Error()
 panel.replaceChildren()
 const buttons=add(panel,'div')
 const output=add(panel,'output')
 output.setAttribute('aria-live','polite')
 const exact=add(panel,'details')
 add(exact,'summary','Exact fractions')
 const fractions=add(exact,'p')
 add(panel,'p','Edit the count of '+source.frequencies.levels[0]+' in any cell. The other outcome absorbs the difference. Only the net number of switches is counted.')
 if(linked)switchLimits(panel,pairs,model)
 const grid=add(panel,'div')
 grid.className='countsGrid'
 const inputs=pairs.map(({label,pair},i)=>{
  const total=pair[0].value+pair[1].value
  const field=add(grid,'label',label)
  const input=add(field,'input')
  input.inputMode='numeric'
  input.value=String(original[i])
  input.maxLength=String(total).length
  input.oninput=update
  add(field,'small','of '+total+' · recorded '+original[i])
  return input
 })
 function update(){
  const values=inputs.map((input,i)=>{
   const n=/^(0|[1-9][0-9]*)$/.test(input.value)?BigInt(input.value):-1n
   const valid=n>=0n&&n<=pairs[i].pair[0].value+pairs[i].pair[1].value
   input.setAttribute('aria-invalid',String(!valid))
   return valid?n:null
  })
  const invalid=values.indexOf(null)
  exact.hidden=invalid!==-1
  if(invalid!==-1){
   output.textContent='Enter a whole number between zero and the total for '+pairs[invalid].label+'.'
   fractions.textContent=''
   return
  }
  const {sign,fractions:[a,b]}=evaluate(pairs,values,common)
  const outcome=sign===opposite?'Reversed':sign==='='?'Tie · no reversal':'Original order'
  output.textContent=cost(values)+' changes · '+names[0]+' '+sign+' '+names[1]+' · '+outcome+' · '+gap(a,b)
  fractions.textContent=a.join('/')+' '+sign+' '+b.join('/')
 }
 for(const [caption,values] of [['Recorded',original],['One fewer · '+cost(cheaper),cheaper],['Reverse · '+model.minimum,changed]]){
  const button=add(buttons,'button',caption)
  button.type='button'
  button.onclick=()=>{
   inputs.forEach((input,i)=>{input.value=String(values[i])})
   update()
  }
 }
 update()
}

export async function attachReversal(root,support,claim,terms){
 const statements=support?.plan?.statements
 const item=statements?.find(s=>s.id===claim.id)
 if(!item?.reversal)return
 const host=document.createElement('section')
 host.className='reversalLab'
 root.querySelector('table').after(host)
 const status=add(host,'p','Checking record pairs and reversal statements…')
 try{
  const result=statements.find(s=>s.id===item.reversal.comparison)
  const source=statements.find(s=>s.id===result.strata)
  const file=support.files.get(source.frequencies.file)
  const pairs=checkedPairs(source,csvRecords(new TextDecoder('utf-8',{fatal:true}).decode(file.bytes)))
  const packet=await fetchTerm(claim.ids[0],terms[claim.ids[0]])
  const positions=markerPositions(packet)
  const links=[...root.querySelectorAll('a[data-cell-route]')]
  const linked=item.reversal.from_records===true
  const cells=item.alignment.filter(a=>a.cell)
  const audits=item.alignment.filter(a=>!a.cell)
  if(links.length!==cells.length||links.some((a,i)=>positions.get(a.dataset.cellRoute)?.span!==cells[i].lean))throw Error()
  if(audits.length!==Number(linked))throw Error()
  if(linked&&![...root.querySelectorAll('a[data-trace^="type/"]')].some(a=>positions.get(a.dataset.trace)?.span===audits[0].lean))throw Error()
  if(!host.isConnected)return
  status.textContent='Try a different allocation. The browser computes exact comparisons. The minimum links above cover all cheaper allocations.'
  const select=add(host,'select')
  select.setAttribute('aria-label','Reversal method')
  item.reversal_examples.forEach((model,i)=>select.add(new Option(model.method==='common'?'Common weights':'Pooled',String(i))))
  const panel=add(host,'div')
  select.onchange=()=>{
   try{experiment(panel,source,pairs,item.reversal_examples[select.selectedIndex],result.table.columns.slice(1,3),linked)}
   catch{panel.textContent='Could not reproduce the selected reversal.'}
  }
  select.onchange()
 }catch{host.textContent='Reversal experiment unavailable. Check the records and indexed Lean statement.'}
}
