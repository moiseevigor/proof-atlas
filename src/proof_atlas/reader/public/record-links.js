import {readingEdition} from './editions.js'
import {fetchTerm,follow} from './term.js'

// Retain the exact source spelling. Record numbers count quoted newlines inside a field once.
export function csvRecords(text){
 const rows=[]
 let start=0,i=0
 while(i<text.length){
  const cells=[]
  for(;;){
   let field=''
   if(text[i]==='"'){
    i++
    for(;;){
     if(i>=text.length)throw Error()
     if(text[i]!=='"'){field+=text[i++];continue}
     i++
     if(text[i]!=='"')break
     field+='"'
     i++
    }
   }else{
    const first=i
    while(i<text.length&&!',\r\n'.includes(text[i]))i++
    field=text.slice(first,i)
   }
   cells.push(field)
   if(text[i]!==',')break
   i++
  }
  rows.push({cells,raw:text.slice(start,i)})
  if(text[i]==='\r')i++
  else if(i<text.length&&text[i]!=='\n')throw Error()
  if(text[i]==='\n')i++
  start=i
 }
 return rows
}

export function checkedPairs(statement,records){
 const {frequencies:spec,table}=statement
 const lines=statement.excerpt.trim().split(/\r\n?|\n/).map(line=>line.split('|').slice(1,-1).map(s=>s.trim()))
 const header=records[0].cells
 const columns=[lines[0][0],spec.group,spec.outcome,spec.frequency].map(label=>header.indexOf(label))
 if(columns.includes(-1)||new Set(columns).size!==4||new Set(header).size!==header.length)throw Error()
 if(records.length!==1+2*table.rows.length||table.rows.length!==2*(lines.length-2))throw Error()
 const used=new Set()
 return table.rows.map(([label,total,numbers],i)=>{
  const row=lines[2+Math.floor(i/2)],col=1+i%2
  if(label!==row[0]+' · '+lines[0][col])throw Error()
  const pair=numbers.split(', ').map((number,j)=>{
   const record=records[number]
   if(!/^[1-9]\d*$/.test(number)||!record||used.has(number)||record.cells.length!==header.length)throw Error()
   used.add(number)
   const [key,group,level,value]=columns.map(k=>record.cells[k])
   if(key!==row[0]||group!==lines[0][col]||level!==spec.levels[j]||!/^\d+$/.test(value))throw Error()
   return {number,level,value:BigInt(value),raw:record.raw}
  })
  if(pair.length!==2)throw Error()
  const [yes,no]=pair.map(r=>r.value)
  const [n,d]=row[col].split('/').map(BigInt)
  if(yes!==n||yes+no!==d||d<=0n||total!==yes+' + '+no+' = '+d)throw Error()
  return {label,total,pair,fraction:row[col]}
 })
}

function add(parent,tag,text){
 const node=document.createElement(tag)
 node.textContent=text
 parent.append(node)
 return node
}

export async function linkRecords(box,targets,book,bookId,terms,citation,rows){
 for(const claim of targets){
  const status=add(box,'p','Checking record positions in Lean…')
  try{
   const item=book.claims[claim]
   const {fragment,problem}=await readingEdition(book,item,bookId+'-'+claim)
   if(problem||item.ids.length!==1)throw Error()
   const doc=new DOMParser().parseFromString(fragment,'text/html')
   const id=item.ids[0]
   const packet=await fetchTerm(id,terms[id])
   const anchors=[...doc.querySelectorAll('a[data-source-route]')]
   const links=await Promise.all(rows.map(async({number,raw})=>{
    const found=anchors.filter(a=>a.textContent==='Record '+number)
    if(found.length!==1)throw Error()
    const route=found[0].dataset.sourceRoute
    if(!route.startsWith('type/'))throw Error()
    const literal=packet.payloads[follow(packet,route).node]
    if(literal.literalKind!=='strVal'||literal.value!==raw)throw Error()
    return citation.link(bookId,claim,fragment,id,route)
   }))
   status.textContent='Both CSV records match string literals in '+terms[id].name+'. This checks the transcription only.'
   links.forEach((href,i)=>{
    const a=add(add(box,'p',''),'a','Inspect record '+rows[i].number+' in Lean →')
    a.href=href
   })
  }catch{status.textContent='Record positions unavailable. Check the linked claim, packet and CSV.'}
 }
}

export function attachRecords(root,support,book,claim,bookId,terms,modal,citation){
 const download=root.querySelector('a[download][href^="datasets/"]')
 if(!download)return
 const path=download.getAttribute('href')
 download.removeAttribute('href')
 const status=document.createElement('p')
 status.setAttribute('role','status')
 download.parentElement.before(status)
 try{
  const statements=support.plan.statements
  const source=statements.find(s=>s.id===claim.id)
  const spec=source.frequencies
  if(path!=='datasets/'+spec.file)throw Error()
  const file=support.files.get(spec.file)
  const records=csvRecords(new TextDecoder('utf-8',{fatal:true}).decode(file.bytes))
  const pairs=checkedPairs(source,records)
  const rows=[...root.querySelectorAll('table tbody tr')]
  if(rows.length!==pairs.length||rows.some((tr,i)=>tr.cells.length!==3||
   [...tr.cells].some((cell,j)=>cell.textContent.trim()!==source.table.rows[i][j])))throw Error()
  const ids=new Set(statements.filter(s=>(s.id===source.id&&s.frequency_audit)||(s.from_records&&s.strata===source.id)).map(s=>s.id))
  const targets=book.claims.flatMap((c,i)=>ids.has(c.id)?[i]:[])
  status.textContent='Archived CSV matched · '+(records.length-1)+' records. Select a record pair to check its total.'
  file.url??=URL.createObjectURL(new Blob([file.bytes],{type:'text/csv'}))
  download.href=file.url
  download.download=spec.file
  rows.forEach((tr,i)=>{
   const {label,total,pair,fraction}=pairs[i]
   const cell=tr.cells[2]
   const numbers=cell.textContent
   cell.replaceChildren()
   const control=add(cell,'button',numbers)
   control.type='button'
   control.className='strategy'
   control.setAttribute('aria-label','Inspect CSV records '+numbers+' for '+label)
   control.onclick=()=>{
    modal(label+' · '+fraction,'')
    const box=add(document.getElementById('modal'),'section','')
    add(box,'p',spec.levels[0]+' plus '+spec.levels[1]+' gives the denominator. The numerator counts '+spec.levels[0]+'.')
    add(box,'strong',total)
    add(box,'pre',records[0].raw)
    for(const row of pair){
     add(box,'h3','Record '+row.number+' · '+row.level+' · '+row.value)
     add(box,'pre',row.raw)
    }
    add(box,'p','The archived bytes match the annotation plan. The source of the observations and their interpretation require separate review.')
    if(targets.length)linkRecords(box,targets,book,bookId,terms,citation,pair)
    else add(box,'p','This table has no linked Lean check of the raw records.')
   }
  })
 }catch{
  status.setAttribute('role','alert')
  status.textContent='CSV verification failed. Treat these totals as unverified. Check the dataset and annotation plan.'
  download.remove()
 }
}
