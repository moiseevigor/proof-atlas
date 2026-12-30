import {csvRecords,checkedPairs,linkRecords} from './record-links.js'
import {markerPositions} from './finder.js'
import {fetchTerm} from './term.js'
import {readingEdition} from './editions.js'

function reduce(n,d){
 let a=n,b=d
 while(b)[a,b]=[b,a%b]
 return [n/a,d/a]
}

function percent([n,d]){
 const quotient=n*10000n/d
 const twice=2n*(n*10000n%d)
 const rounded=quotient+BigInt(twice>d||(twice===d&&quotient%2n===1n))
 return rounded/100n+'.'+String(rounded%100n).padStart(2,'0')+'%'
}

// Input pairs occur in manuscript order, independently of CSV order.
export function rates(pairs,standardize){
 if(!pairs.length||pairs.length%2)throw Error()
 const cells=pairs.map(({pair})=>{
  const [yes,no]=pair.map(r=>r.value)
  if(yes<0n||no<0n||yes+no===0n)throw Error()
  return [yes,yes+no]
 })
 const rows=[],weights=[]
 for(let i=0;i<cells.length;i+=2){
  rows.push([cells[i],cells[i+1]])
  weights.push(cells[i][1]+cells[i+1][1])
 }
 const pool=[0,1].map(g=>rows.reduce(([a,b],row)=>[a+row[g][0],b+row[g][1]],[0n,0n]))
 const total=pool[0][1]+pool[1][1]
 function weighted(g){
  let n=0n,d=1n
  for(const [i,row] of rows.entries()){
   const [a,b]=row[g]
   const sum=reduce(n*b+d*a*weights[i],d*b)
   n=sum[0]
   d=sum[1]
  }
  return reduce(n,d*total)
 }
 const results=[...rows,pool]
 if(standardize)results.push([weighted(0),weighted(1)])
 const display=results.map(([left,right],i)=>{
  const a=left[0]*right[1],b=right[0]*left[1]
  const format=i>rows.length?percent:f=>f.join('/')
  return [format(left),format(right),a<b?'<':a>b?'>':'=']
 })
 return {results,display,weights,total}
}

function add(parent,tag,text){
 const node=document.createElement(tag)
 node.textContent=text
 parent.append(node)
 return node
}

function show(panel,model,choice,href,openRecords){
 const {source,ratesTable,pairs,header,calculation}=model
 const {results,weights,total}=calculation
 const i=Math.floor(choice/3),column=choice%3
 const groups=column===2?[0,1]:[column]
 const pooled=i===weights.length,common=i>weights.length
 const labels=ratesTable.table.columns
 const row=ratesTable.table.rows[i]
 const [left,right]=results[i]
 const body=document.createElement('section')
 panel.replaceChildren(body)
 const formal=add(body,'p','Checking the selected Lean position…')
 href(choice).then(link=>{
  formal.replaceChildren()
  add(formal,'a','Inspect '+row[column+1]+' in Lean →').href=link
 }).catch(()=>{formal.textContent='Lean link unavailable. Check the source files.'})
 if(column===2){
  add(body,'h3',labels[1]+' '+row[3]+' '+labels[2])
  add(body,'p','Compare the exact fractions by cross multiplication. Both denominators are positive.')
  add(body,'p',left[0]+' × '+right[1]+' '+row[3]+' '+right[0]+' × '+left[1])
  add(body,'strong',left[0]*right[1]+' '+row[3]+' '+right[0]*left[1])
 }
 const indices=pooled||common?weights.map((_,j)=>j):[i]
 if(common)add(body,'p','Each row gets the same share in both groups. Its weight is the combined row total divided by '+total+'. This reference population is a modeling choice.')
 for(const g of groups){
  const fraction=results[i][g]
  add(body,'h3',labels[g+1]+' · '+row[g+1])
  if(pooled){
   add(body,'p','Sum the counts and totals separately within this group.')
   for(const k of [0,1])add(body,'p',indices.map(j=>results[j][g][k]).join(' + ')+' = '+fraction[k])
  }else if(common){
   add(body,'p','Multiply each fraction by its share and add before rounding.')
   for(const j of indices)add(body,'p',ratesTable.table.rows[j][0]+' · '+results[j][g].join('/')+' × '+weights[j]+'/'+total)
   add(body,'p','Exact rate · '+fraction.join('/')+'. Round the percentage to two decimal places, with ties to even.')
  }else{
   add(body,'p',pairs[2*i+g].total+'. The numerator counts '+source.frequencies.levels[0]+'.')
  }
 }
 const used=indices.flatMap(j=>(common?[0,1]:groups).map(g=>2*j+g))
 add(body,'h3',used.length*2+' contributing CSV records')
 if(common&&column!==2)add(body,'p','The other group contributes to the weights only.')
 add(body,'pre',header)
 for(const k of used){
  const item=pairs[k]
  const details=add(body,'details','')
  const numbers=item.pair.map(r=>r.number).join(', ')
  add(details,'summary',item.label+' · '+item.fraction+' · records '+numbers)
  if(common){
   const j=Math.floor(k/2)
   add(details,'p','Combined row total · '+results[j][0][1]+' + '+results[j][1][1]+' = '+weights[j])
  }
  add(details,'p',item.total)
  for(const record of item.pair)add(details,'pre',record.raw)
  details.ontoggle=()=>{
   if(!details.open)return
   details.ontoggle=null
   openRecords(details,item.pair)
  }
 }
 add(body,'p','These records reproduce the displayed calculation. They cannot establish whether the sample represents a wider population.')
}

export function attachRates(root,support,book,claim,bookId,terms,modal,citation){
 if(!support&&root.querySelector('a[data-source-route]')&&!root.querySelector('a[download][href^="datasets/"]')){
  const warning=add(root,'p','The annotation plan or its supporting files could not be verified. Treat the displayed results as unverified.')
  warning.setAttribute('role','alert')
  root.prepend(warning)
  return
 }
 const statements=support?.plan?.statements
 const ratesTable=statements?.find(item=>item.id===claim.id)
 if(!ratesTable?.from_records)return
 const links=[...root.querySelectorAll('a[data-cell-route]')]
 const table=links[0]?.closest('table')
 if(!table)return
 const trigger=document.createElement('button')
 trigger.className='strategy'
 trigger.type='button'
 trigger.textContent='Trace a result to CSV records'
 table.before(trigger)
 const target=book.claims.indexOf(claim)
 async function open(choice){
  modal('Trace a result','')
  const box=add(document.getElementById('modal'),'section','')
  box.className='rateCalculation'
  const status=add(box,'p','Checking the table, CSV records and Lean packet…')
  status.setAttribute('role','status')
  try{
   const source=statements.find(item=>item.id===ratesTable.strata)
   const file=support.files.get(source.frequencies.file)
   const records=csvRecords(new TextDecoder('utf-8',{fatal:true}).decode(file.bytes))
   const pairs=checkedPairs(source,records)
   const calculation=rates(pairs,ratesTable.standardize)
   const rows=ratesTable.table.rows
   const headings=source.excerpt.split(/\r?\n/)[0].split('|').slice(1,-1).map(s=>s.trim())
   if(headings.length!==3||headings.some((h,i)=>h!==ratesTable.table.columns[i]))throw Error()
   if(rows.length!==calculation.display.length||links.length!==rows.length*3||claim.ids.length!==1)throw Error()
   const id=claim.ids[0]
   const packet=await fetchTerm(id,terms[id])
   const positions=markerPositions(packet)
   const {fragment,problem}=await readingEdition(book,claim,bookId+'-'+target)
   if(problem)throw Error()
   const options=links.map((link,n)=>{
    const i=Math.floor(n/3),j=n%3
    const route=link.dataset.cellRoute
    const entry=ratesTable.alignment.filter(e=>e.cell?.[0]===i+1&&e.cell[1]===j+1)
    if(entry.length!==1||!route.startsWith('type/')||positions.get(route)?.span!==entry[0].lean)throw Error()
    const tr=table.tBodies[0].rows[i]
    if(!tr.cells[j+1].contains(link)||tr.cells[0].textContent.trim()!==rows[i][0])throw Error()
    const value=calculation.display[i][j]
    if(value!==rows[i][j+1]||value!==link.textContent.trim())throw Error()
    if(i<pairs.length/2&&pairs[i*2].label!==rows[i][0]+' · '+headings[1])throw Error()
    return rows[i][0]+' · '+ratesTable.table.columns[j+1]+' · '+value
   })
   if(!box.isConnected)return
   status.textContent='All '+links.length+' results match the archived records. Select a result to inspect the arithmetic.'
   const select=add(box,'select','')
   select.setAttribute('aria-label','Result to trace')
   options.forEach((text,i)=>select.add(new Option(text,String(i))))
   select.selectedIndex=choice
   const panel=add(box,'section','')
   const model={source,ratesTable,pairs,header:records[0].raw,calculation}
   const href=n=>citation.link(bookId,target,fragment,id,links[n].dataset.cellRoute)
   const openRecords=(parent,rows)=>linkRecords(parent,[target],book,bookId,terms,citation,rows)
   select.onchange=()=>show(panel,model,select.selectedIndex,href,openRecords)
   select.onchange()
   select.focus()
  }catch{status.textContent='Result trace unavailable. Check the frequency records, table and indexed Lean statement.'}
 }
 trigger.onclick=()=>open((ratesTable.table.rows.length-(ratesTable.standardize?2:1))*3+2)
 trigger.traceRoute=route=>{
  const choice=links.findIndex(a=>a.dataset.cellRoute===route)
  return choice<0?null:()=>open(choice)
 }
 trigger.classList.add('rateTrace')
}

export function traceButton(context,root,path){
 const open=root.querySelector('.rateTrace')?.traceRoute?.(path)
 if(!open)return
 const button=add(context,'button','Trace this result to CSV records')
 button.type='button'
 button.className='strategy'
 button.onclick=open
}
