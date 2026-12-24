import {config} from './config.js'
import {digest} from './clauses.js'
import {readingEdition} from './editions.js'
import {fetchTerm,follow} from './term.js'
import {storage,reviewsAvailable,readReviews,saveReview,judgment,premiseStatuses} from './manuscript-reviews.js'

function add(parent,tag,text){
 const node=document.createElement(tag)
 node.textContent=text
 parent.append(node)
 return node
}

export async function reviewPremise({books,terms,modal,replayRow,book,claim,id,route,previous,guide,note}){
 modal('Review a hypothesis','<section id="premiseReview"></section>')
 const root=document.getElementById('premiseReview')
 const unavailable=()=>{
  root.textContent='This hypothesis or passage could not be matched to the current edition. No judgment was applied.'
  root.setAttribute('role','alert')
 }
 root.textContent='Checking statement, report and manuscript…'
 try{
  if(!reviewsAvailable)throw Error()
  const entry=books[book],items=entry.claims.concat(entry.passages),term=terms[id]
  if(!items[claim].ids.includes(id))throw Error()
  const {report,row}=await replayRow(id,term)
  const input=row.inputs.find(x=>x.route===route)
  if(!report.classifier_sha256||!input?.proposition||input.instance||!route.endsWith('/domain'))throw Error()
  const packet=await fetchTerm(id,term)
  const {node}=follow(packet,route.slice(0,-7))
  if(packet.kind[node]!==7||packet.payloads[node].binderName!==input.name)throw Error()
  const source=await readingEdition(entry,items[claim],book+'-'+claim)
  if(source.problem)throw Error()
  if(!root.isConnected)return
  const reportHash=(document.getElementById('replayReport')?.dataset??config.replayEvidence).sha256
  const context={kind:'premise',book,claim,termIndex:id,route,article:entry.file,manuscript:entry.sha,
   statement:items[claim].id,declaration:term.name,packet:term.sha,report:reportHash,domain:input.display}
  root.replaceChildren()
  add(root,'h3',items[claim].number+' · '+items[claim].title)
  add(root,'p',term.name)
  if(input.branch)add(root,'small','Conjunct · '+[...input.branch].map(c=>c==='L'?'left':'right').join(' → '))
  add(root,'pre',input.display)
  for(const local of input.locals||[])add(root,'p',local.name+' := '+local.display)
  add(root,'p','This is a hypothesis in the unsigned Lean report. Compare its scope, units and conditions with the manuscript. An explicit assumption still needs independent justification.')
  const select=add(add(root,'label','Manuscript passage'),'select','')
  select.add(new Option('No passage located','-1'))
  for(const [i,item] of items.entries()){
   const suggested=input.premises.some(p=>p.index===i&&p.id===item.id)
   select.add(new Option(item.number+' · '+item.title+(suggested?' · proposed source':''),String(i)))
  }
  let guided
  if(note){
   const passage=items.findIndex(i=>i.id===note.source)
   const {start,end}=note
   if(passage<0||note.statement!==context.statement||note.article!==context.article||
      note.declaration!==context.declaration||note.route!==route||note.domain!==context.domain||
      !Number.isInteger(start)||!Number.isInteger(end)||start<items[passage].line||end>items[passage].end||end<start||
      ![note.explanation,note.question,note.quote].every(t=>typeof t==='string'&&t.trim()))throw Error()
   guided={passage,start,end}
  }
  const initial=previous??guide??guided
  select.value=String(initial?.passage??input.premises[0]?.index??claim)
  const range=add(root,'div','')
  const excerpt=add(root,'pre','')
  const interpretation=add(root,'section','')
  const history=add(root,'section','')
  const form=add(root,'form','')
  form.innerHTML='<label>Reviewer<input required name="reviewer" maxlength="100"></label>'+
   '<label>How does the passage address this hypothesis?<select name="status"></select></label>'+
   '<label>Reason and remaining assumptions<textarea required name="reason" maxlength="5000" rows="4"></textarea></label>'+
   '<button class="primary">Save local judgment</button><p role="status"></p>'
  const message=form.querySelector('p')
  const {status,reviewer,reason}=form.elements
  let current,revision=0
  async function show(restore=false){
   const serial=++revision
   current=null
   interpretation.replaceChildren()
   history.replaceChildren()
   excerpt.textContent='Checking passage…'
   form.hidden=true
   try{
    const passage=Number(select.value)
    const item=items[passage]
    let start=null,end=null,quote=''
    if(passage!==-1){
     const page=await readingEdition(entry,item,book+'-'+passage)
     if(page.problem)throw Error()
     if(serial!==revision)return
     const fields=range.querySelectorAll('input')
     start=fields[0].valueAsNumber
     end=fields[1].valueAsNumber
     if(!Number.isInteger(start)||!Number.isInteger(end)||start<item.line||end>item.end||start>end){
      excerpt.textContent='Choose an ordered range within lines '+item.line+'–'+item.end+'.'
      return
     }
     quote=page.lines.slice(start-1,end).join('\n')
     if(!quote.trim())throw Error()
    }
    const target={...context,passage,passageId:item?.id??null,start,end,quote}
    const key=storage+'premise/'+await digest(JSON.stringify(Object.values(target)))
    if(serial!==revision||!root.isConnected)return
    const matches=r=>r.key===key&&Object.entries(target).every(([k,v])=>r[k]===v)
    if(restore&&!guided&&(previous?!matches(previous):guide.key!==key))throw Error()
    if(guided&&passage===guided.passage&&start===guided.start&&end===guided.end){
     if(note.quote!==quote)throw Error()
     add(interpretation,'h3','Reading guide · editorial interpretation')
     add(interpretation,'p',note.explanation)
     add(interpretation,'strong',note.question)
    }
    const notes=readReviews().filter(matches)
    excerpt.textContent=quote||'No passage selected. Record where you looked and what remains missing.'
    add(history,'h3','This selection · '+judgment(notes))
    for(const note of notes)add(history,'blockquote',note.status+' · '+note.reviewer+' — '+note.reason)
    current={...target,key,name:'Hypothesis · '+term.name+' · '+input.display+(item?' · L'+start+'–'+end:' · no passage'),
     url:'#'+new URLSearchParams({book,claim,id,route,mode:'lean',view:'tree'})}
    form.hidden=false
   }catch{if(serial===revision)unavailable()}
  }
  function choose(restore=false){
   range.replaceChildren()
   const item=items[Number(select.value)]
   if(item){
    for(const [label,value] of [['First line',restore?initial.start:item.line],['Last line',restore?initial.end:item.end]]){
     const field=add(add(range,'label',label),'input','')
     Object.assign(field,{type:'number',min:item.line,max:item.end,value})
     field.oninput=()=>{message.textContent='';show()}
    }
   }
   status.replaceChildren()
   for(const option of item?premiseStatuses.slice(0,-1):premiseStatuses.slice(-1))status.add(new Option(option,option))
   message.textContent=''
   show(restore)
  }
  select.onchange=()=>choose()
  form.onsubmit=event=>{
   event.preventDefault()
   if(!current||!reviewer.value.trim()||!reason.value.trim()){message.textContent='Enter a reviewer and reason.';return}
   try{saveReview({...current,status:status.value,reviewer:reviewer.value.trim(),reason:reason.value.trim()})}
   catch{message.textContent='Could not save. Your draft is still here.';return}
   message.textContent='Saved locally. The manuscript and Lean report are unchanged.'
   reason.value=''
   show()
  }
  choose(!!initial)
 }catch{unavailable()}
}
