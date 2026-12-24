import {fetchTerm,fetchPacket,follow,geometry} from './term.js'
import {config} from './config.js'
import {digest} from './clauses.js'
import {directCall,suppliedInputs} from './call-inputs.js'
import {checkedSource,readingEdition} from './editions.js'
import {storage,reviewsAvailable,readReviews,saveReview,evidenceStatuses,judgment} from './manuscript-reviews.js'

// Keep every citation, including shared premises. Show one shortest route to
// its origin. A repeated target on a different path need not be a cycle.
export function citations(book,start){
 const all=book.claims.concat(book.passages)
 const parents=new Map([[start,null]]), queue=[start], links=[], leaves=[]
 const adjacent=new Map()
 for(const from of queue){
  const targets=Object.keys(all[from].cites||{}).map(Number)
  adjacent.set(from,targets)
  if(!targets.length)leaves.push(from)
  for(const to of targets){
   links.push({from,to})
   if(!parents.has(to)){parents.set(to,from);queue.push(to)}
  }
 }
 const route=from=>{
  const path=[]
  for(let i=from;i!==null;i=parents.get(i))path.push(i)
  return path.reverse()
 }
 const active=new Map(),done=new Set(),stack=[{i:start,next:0}]
 let cycle=[]
 while(stack.length){
  const frame=stack.at(-1),i=frame.i
  active.set(i,stack.length-1)
  const next=adjacent.get(i)[frame.next++]
  if(next===undefined){active.delete(i);done.add(i);stack.pop();continue}
  if(active.has(next)){cycle=stack.slice(active.get(next)).map(f=>f.i).concat(next);break}
  if(!done.has(next))stack.push({i:next,next:0})
 }
 return {all,route,links,leaves,cycle,queue}
}

function add(parent,tag,text){
 const node=document.createElement(tag)
 node.textContent=text
 parent.append(node)
 return node
}

// Search only indexed proof references. A shared row is not a step.
export function citationReferences(terms,origins,targets){
 const queue=[...new Set(origins)],wanted=new Set(targets)
 const shared=queue.filter(i=>wanted.has(i)).sort((a,b)=>a-b)
 const parent=new Map(queue.map(i=>[i,null])),statements=[],proof=[]
 const step=(i,j,root)=>({origin:i,target:j,route:root+terms[i].links[root][j]})
 for(const i of queue){
  for(const key of Object.keys(terms[i].links.type)){
   const j=Number(key)
   if(i!==j&&wanted.has(j))statements.push(step(i,j,'type'))
  }
 }
 // Shared roots can hide a distinct route to the same target in a multi-source search.
 if(shared.length&&queue.length>1){
  for(const id of queue){
   const path=citationReferences(terms,[id],targets).proof
   if(path.length&&(!proof.length||path.length<proof.length))proof.splice(0,proof.length,...path)
  }
 }else search:for(const i of queue){
  for(const key of Object.keys(terms[i].links.value)){
   const j=Number(key)
   if(i!==j&&wanted.has(j)&&(!parent.has(j)||parent.get(i)===null)){
    proof.push(step(i,j,'value'))
    for(let k=i;parent.get(k)!==null;k=parent.get(k))proof.unshift(step(parent.get(k),k,'value'))
    break search
   }
   if(!parent.has(j)){parent.set(j,i);queue.push(j)}
  }
 }
 const status=!origins.length||!targets.length?'unlinked':proof.length===1?'direct':proof.length?'indirect':
  shared.length?'shared':statements.length?'statement':'absent'
 return {status,proof,statements,shared}
}

// Roles belong to the called theorem. Required types belong to this exact use.
async function applied(step,packet,terms,checks){
 const {origin,target,route}=step
 if(!checks||!route.startsWith('value/'))return null
 const call=directCall(packet,route,new Map([[terms[target].name,target]]))
 if(!call||call.head!==route)return null
 const pairs=await checks.checkedCall(origin,call)
 if(!pairs)return null
 const roles=await checks.calledInputs(target)
 if(!roles)throw Error()
 const callee=await fetchTerm(target,terms[target])
 const {rows}=suppliedInputs(packet,terms[origin],call,callee)
 const result=[]
 for(const [i,row] of rows.entries()){
  const matches=roles.filter(r=>!r.branch&&r.route===row.domain)
  if(matches.length!==1)throw Error()
  const role=matches[0]
  if((role.name||'anonymous')!==row.label||typeof role.display!=='string'||
     typeof role.instance!=='boolean'||typeof role.proposition!=='boolean')throw Error()
  if(role.proposition&&!role.instance)result.push({label:row.label,domain:row.domain,general:role.display,...pairs[i]})
 }
 return result
}

function showPair(parent,pair,book,claim,id){
 add(parent,'p','General hypothesis · '+pair.label)
 add(parent,'code',pair.general)
 add(parent,'p','Required at this call')
 add(parent,'code',pair.expected)
 if(pair.actual!==pair.expected){
  add(parent,'p','Inferred for the supplied argument')
  add(parent,'code',pair.actual)
 }
 const link=add(add(parent,'p',''),'a','Inspect the supplied argument ↗')
 link.href='#'+new URLSearchParams({book,claim,id,mode:'lean',view:'tree',route:pair.path})
 link.target='_blank'
 link.rel='noopener'
 link.dataset.appliedArgument=pair.path
}

async function appliedPanel(output,step,packet,terms,checks,book,claim){
 try{
  const pairs=await applied(step,packet,terms,checks)
  if(!pairs?.length)return
  const panel=add(output,'details','')
  panel.dataset.appliedHypotheses=step.route
  add(panel,'summary','What hypotheses were supplied here? · '+pairs.length)
  add(panel,'small','The unsigned Lean report records definitionally equal types for these arguments. Only supplied, non-instance hypotheses with visible binders are listed. Their scientific justification requires review.')
  for(const pair of pairs){
   const item=add(panel,'details','')
   add(item,'summary',pair.label+' · '+pair.expected)
   showPair(item,pair,book,claim,step.origin)
  }
 }catch{
  add(output,'p','Applied hypotheses unavailable. Check the replay and called theorem.').setAttribute('role','alert')
 }
}

export async function applicationNotes(notes,book,claim,books,terms,checks){
 const fragment=document.createDocumentFragment(),seen=new Set()
 const article=books[book],items=article.claims.concat(article.passages),item=items[claim]
 for(const note of notes){
  if(note.article!==article.file||note.statement!==item.id)continue
  const targets=Object.keys(item.cites).map(i=>items[i]).filter(c=>c.id===note.cited)
  if(targets.length!==1)throw Error()
  const {proof}=citationReferences(terms,item.ids,targets[0].ids)
  if(proof.length!==1)throw Error()
  const step=proof[0],id=step.origin
  const key=JSON.stringify([note.cited,id,note.argument])
  if(terms[id].name!==note.caller||terms[step.target].name!==note.callee||seen.has(key))throw Error()
  seen.add(key)
  const lines=await checkedSource(article)
  if(!note.quote||lines.slice(item.line-1,item.end).join('\n').split(note.quote).length!==2)throw Error()
  const pairs=await applied(step,await fetchTerm(id,terms[id]),terms,checks)
  const pair=pairs?.find(p=>p.path===note.argument)
  if(!pair||pair.expected!==note.expected)throw Error()
  const panel=add(fragment,'details','')
  panel.className='idea why'
  panel.dataset.application=note.argument
  add(panel,'summary',note.question)
  add(panel,'small','Editorial explanation · '+targets[0].title)
  add(panel,'blockquote',note.quote)
  add(panel,'p',note.explanation)
  add(panel,'p',note.limit)
  const test=add(panel,'details','')
  add(test,'summary',note.check)
  add(test,'p',note.answer)
  const evidence=add(panel,'details','')
  add(evidence,'summary','Compare the hypothesis in Lean')
  add(evidence,'small','The unsigned replay reports a type match at this call. The explanation is editorial.')
  showPair(evidence,pair,book,claim,id)
 }
 return fragment
}

export function continuation(terms,origins,middle,targets){
 const first=citationReferences(terms,origins,middle)
 const second=citationReferences(terms,middle,targets)
 const incoming=new Map(),outgoing=new Map()
 for(const id of [...new Set(middle)].sort((a,b)=>a-b)){
  if(first.proof.length){
   const {proof}=citationReferences(terms,origins,[id])
   if(proof.length)incoming.set(id,proof)
  }
  if(second.proof.length){
   const {proof}=citationReferences(terms,[id],targets)
   if(proof.length)outgoing.set(id,proof)
  }
 }
 const common=[...incoming.keys()].filter(id=>outgoing.has(id))
 let left=first.proof,right=second.proof,status
 if(!origins.length||!middle.length||!targets.length)status='unlinked'
 else if(!left.length||!right.length)status='gap'
 else if(!common.length)status='split'
 else{
  status=left.at(-1).target===right[0].origin?'joined':'alternate'
  const length=id=>incoming.get(id).length+outgoing.get(id).length
  const pivot=common.reduce((a,b)=>length(a)<=length(b)?a:b)
  left=incoming.get(pivot)
  right=outgoing.get(pivot)
 }
 return {status,legs:[first.status,second.status],incoming:[...incoming.keys()],
  outgoing:[...outgoing.keys()],common,left,right}
}

function jointApplication(detail,joint,step,packet,next,draw){
 const caller=joint.theorems[step.origin],callee=joint.theorems[step.target]
 const calls=joint.calls.filter(c=>c.origin===step.origin&&c.target===step.target&&c.route===step.route)
 if(calls.length!==1||caller?.name!==packet.name||callee?.name!==next.name||
    !caller.statement||!callee.statement||!calls[0].result)throw Error()
 const call=calls[0],parts=step.route.split('/')
 const args=[]
 while(parts.at(-1)==='fn'){
  parts.pop()
  args.push(parts.join('/')+'/arg')
 }
 if(args.length!==call.arguments.length)throw Error()
 const group=add(detail,'details','')
 group.dataset.jointCall=step.route
 const premises=call.arguments.filter(a=>a.proposition&&!a.instance)
 add(group,'summary','What does this use give? · '+premises.length+' supplied hypotheses')
 add(group,'strong','Result at this occurrence')
 add(group,'pre',call.result)
 const statement=add(group,'details','')
 add(statement,'summary','General statement · '+next.name)
 add(statement,'pre',callee.statement)
 const other=add(group,'details','')
 add(other,'summary','Parameters and instances · '+(args.length-premises.length))
 for(const [i,row] of call.arguments.entries()){
  if(args[i]!==row.path||!row.expected||!row.actual||typeof row.proposition!=='boolean'||
    typeof row.instance!=='boolean'||typeof row.binder!=='string')throw Error()
  follow(packet,row.path)
  const part=add(row.proposition&&!row.instance?group:other,'details','')
  part.dataset.jointArgument=row.path
  add(part,'summary','Input '+(i+1)+' · '+(row.binder||'anonymous'))
  add(part,'pre',row.expected)
  if(row.expected!==row.actual){
   add(part,'small','Inferred type of supplied term · definitionally equal in the report')
   add(part,'pre',row.actual)
  }
  const button=add(part,'button','Inspect supplied term')
  button.onclick=event=>{
   event.stopPropagation()
   draw(row.path)
   const active=detail.querySelector('.termTree .branch button.active')
   active.focus()
   active.scrollIntoView({block:'center'})
  }
 }
 if(!args.length)add(group,'p','This occurrence supplies no arguments.')
 add(group,'small','Only supplied arguments are listed. The result can still require further inputs. A type match does not establish that the premises hold for the article.')
}

async function pathGuide(panel,output,evidence,data,row,book){
 if(evidence?.guide===undefined)return
 try{
  const guide=JSON.parse(evidence.guide)
  if(await digest(evidence.guide)!==evidence.guide_sha256||guide.report!==evidence.sha256)throw Error()
  const entries=guide.entries.filter(e=>e.witness===data.witnesses.indexOf(row))
  if(!entries.length)return
  const [entry]=entries
  if(entries.length!==1||!Number.isSafeInteger(entry.line)||entry.line<1||
     !Number.isSafeInteger(entry.step)||entry.step<0)throw Error()
  const lines=await checkedSource(book)
  const end=entry.line+entry.excerpt.split('\n').length-1
  if(lines.slice(entry.line-1,end).join('\n')!==entry.excerpt)throw Error()
  const step=row.left.concat(row.right)[entry.step]
  const call=data.joint.calls.find(c=>c.origin===step.origin&&c.target===step.target&&c.route===step.route)
  const args=call.arguments.filter(a=>a.proposition&&!a.instance&&a.binder===entry.binder)
  if(args.length!==1||args[0].expected!==entry.expected||call.result!==entry.result)throw Error()
  const detail=output.querySelectorAll('[data-helper-step]')[entry.step]
  const group=detail.querySelector('[data-joint-call]')
  const part=[...group.querySelectorAll('[data-joint-argument]')].find(x=>x.dataset.jointArgument===args[0].path)
  if(!part)throw Error()
  const block=document.createElement('section')
  block.dataset.pathGuide='matched'
  add(block,'h4',entry.question)
  add(block,'small',book.file+' · '+(entry.line===end?'line '+end:'lines '+entry.line+'–'+end))
  add(block,'pre',entry.excerpt)
  add(block,'strong','Result used here · '+data.joint.theorems[step.target].name)
  add(block,'pre',call.result)
  const button=add(block,'button','Inspect '+entry.binder+' · '+entry.expected)
  button.onclick=event=>{
   event.stopPropagation()
   detail.open=group.open=part.open=true
   part.querySelector('button').click()
  }
  if('answer' in entry||'limit' in entry){
   if(!entry.answer?.trim()||!entry.limit?.trim())throw Error()
   const answer=add(block,'details','')
   add(answer,'summary','Compare your reading with the editorial explanation')
   add(answer,'p',entry.answer)
   add(answer,'strong','What remains open')
   add(answer,'p',entry.limit)
  }
  panel.append(block)
 }catch{
  const warning=add(panel,'p','The editorial explanation could not be matched to the manuscript and Lean call.')
  warning.dataset.pathGuide='failed'
  warning.setAttribute('role','alert')
 }
}

async function helperContinuation(section,terms,all,book,from,to,target,status,source){
 const tag=document.getElementById('helperChains')
 const evidence=config.chainEvidence
 if(!tag&&!evidence)return
 const panel=add(section,'div','')
 panel.dataset.helperChain='pending'
 const note=add(panel,'p','Checking additional theorem references…')
 try{
  const raw=evidence?evidence.report:tag.textContent
  if(await digest(raw)!==(evidence?evidence.sha256:tag.dataset.sha256))throw Error()
  const data=JSON.parse(raw)
  if(data.indexed!==terms.length)throw Error()
  for(const name of ['atlas.json','books.json']){
   const response=await fetch(name)
   if(!response.ok||await digest(await response.text())!==data.indexes[name])throw Error()
  }
  const matches=x=>x.book===book&&x.origin===from&&x.middle===to&&x.target===target
  const rows=data.witnesses.filter(matches)
  if(!rows.length){
   panel.dataset.helperChain='none'
   note.textContent=data.changes.some(x=>matches(x)&&x.status==='split')?
    'With helpers, both legs have references but their middle declarations still differ.':
    'No joined path was reported in the additional theorem bodies scanned.'
   return
  }
  const row=rows[0]
  const pivot=row.left.at(-1).target
  if(rows.length!==1||row.previous!==status||pivot!==row.right[0].origin||
     !row.common.includes(pivot)||!all[to].ids.includes(pivot))throw Error()
  const packets=new Map()
  const info=id=>terms[id]||data.helpers[id]
  const moduleHashes=new Map(terms.map(t=>[t.module,t.hash]))
  async function load(id){
   if(!Number.isSafeInteger(id)||id<0)throw Error()
   if(packets.has(id))return packets.get(id)
   const t=info(id)
   if(!t||!moduleHashes.has(t.module)||moduleHashes.get(t.module)!==data.modules[t.module])throw Error()
   const packet=terms[id]?await fetchTerm(id,t):await fetchPacket('helper-'+id,t.sha)
   if(packet.name!==t.name)throw Error()
   packets.set(id,packet)
   return packet
  }
  const output=document.createDocumentFragment()
  for(const [steps,a,b,title] of [[row.left,from,to,'First citation'],[row.right,to,target,'Second citation']]){
   const start=steps[0].origin,end=steps.at(-1).target
   if(!all[a].ids.includes(start)||!all[b].ids.includes(end)||start===end)throw Error()
   add(output,'h4',title)
   let cursor=start
   for(const step of steps){
    if(cursor!==step.origin||!/^value(\/|$)/.test(step.route))throw Error()
    const packet=await load(cursor)
    const next=await load(step.target)
    const {node}=follow(packet,step.route)
    if(packet.kind[node]!==4||packet.payloads[node].name!==next.name)throw Error()
    const detail=add(output,'details','')
    detail.dataset.helperStep=step.route
    add(detail,'summary',packet.name+' → '+next.name)
    add(detail,'p',(terms[cursor]?'Indexed theorem':'Additional theorem')+' · '+info(cursor).module)
    add(detail,'code',step.route)
    const tree=document.createElement('div')
    tree.className='termTree'
    const draw=path=>{tree.innerHTML=geometry(packet,{path:step.route},path)}
    if(data.joint)jointApplication(detail,data.joint,step,packet,next,draw)
    detail.append(tree)
    draw(step.route)
    tree.onclick=event=>{
     event.stopPropagation()
     const button=event.target.closest('button[data-route]')
     if(button)draw(button.dataset.route)
    }
    cursor=step.target
   }
  }
  if(![...packets.keys()].some(i=>!terms[i]))throw Error()
  panel.dataset.helperChain='matched'
  note.textContent='With additional theorem bodies, both paths meet at '+terms[pivot].name+'.'
  if(data.joint){
   add(panel,'small','The unsigned Lean report records a kernel check of fresh copies in one import environment for these paths. Expand a step to compare the general theorem with its application. Supporting imports are trusted. The browser checks packet positions and cannot certify the manuscript interpretation.')
  }else add(panel,'small','Matched packet digests and constant names in this unsigned scan. Open a step to inspect its expression. The modules were read separately. This check cannot establish a shared import environment or justify the manuscript interpretation.')
  await pathGuide(panel,output,evidence,data,row,source)
  panel.append(output)
 }catch{
  panel.dataset.helperChain='failed'
  note.textContent='Additional path unavailable. Check the report, edition and packet files.'
  note.setAttribute('role','alert')
 }
}

function continuationPanel(preview,terms,books,bookId,from,to,all,checks,selectNext){
 const targets=Object.keys(all[to].cites||{}).map(Number)
 if(!targets.length)return
 const group=add(preview,'details','')
 group.dataset.continuations=''
 add(group,'summary','Does the same Lean result connect both citations? · '+targets.length)
 add(group,'p','A passage may link several declarations. Follow a proof reference into the middle passage and continue from that exact declaration.')
 const label=i=>all[i].number||all[i].id
 const names=ids=>ids.map(id=>terms[id].name).join(', ')||'None'
 const labels={
  joined:'Both paths meet at the same declaration.',
  alternate:'The two initial paths use different declarations. Another path joins them.',
  split:'Both citations have proof references, but no middle declaration connects them.',
  gap:'At least one citation lacks a listed proof path between distinct declarations.',
  unlinked:'At least one passage has no linked declaration.'
 }
 for(const target of targets){
  const chain=continuation(terms,all[from].ids,all[to].ids,all[target].ids)
  const {status,incoming,outgoing,common,left,right}=chain
  const section=add(group,'details','')
  section.dataset.chainTarget=target
  section.dataset.chainStatus=status
  add(section,'summary',[from,to,target].map(label).join(' → ')+' · '+all[target].title)
  if(new Set([from,to,target]).size<3)add(section,'p','This route revisits a passage. Check for circular reasoning.')
  add(section,'p',labels[status])
  const next=add(section,'button','Read the second citation · '+label(to)+' → '+label(target))
  next.onclick=event=>{event.stopPropagation();selectNext(to,target)}
  add(section,'p','Reached from '+label(from)+' · '+incoming.length)
  add(section,'code',names(incoming))
  add(section,'p','Reaching '+label(target)+' · '+outgoing.length)
  add(section,'code',names(outgoing))
  if(common.length){
   add(section,'p','Common declarations · '+common.length)
   add(section,'code',names(common))
   add(section,'p','One shortest joined path through '+terms[left.at(-1).target].name)
  }else if(left.length&&right.length)add(section,'p','Separate examples for the two citations')
  add(section,'small','Indexed proof bodies only. A match does not establish scientific support. Unindexed helpers or editorial context can explain a missing link.')
  if(status==='split'||status==='gap'){
   section.addEventListener('toggle',()=>{
    if(section.open&&!section.querySelector('[data-helper-chain]'))helperContinuation(section,terms,all,bookId,from,to,target,status,books[bookId])
   })
  }
  occurrenceCheck(section,[...left,...right],terms,books,bookId,from,all,checks,left.length)
 }
}

function referencePanel(preview,terms,books,bookId,from,to,all,checks,selectNext){
 if(new Set(terms.map(t=>t.name)).size!==terms.length||
    terms.some(t=>['type','value'].some(side=>Object.keys(t.links[side]).some(k=>String(Number(k))!==k)))){
  add(preview,'p','Ambiguous declaration index. Reference comparison unavailable.')
  return
 }
 const result=citationReferences(terms,all[from].ids,all[to].ids)
 const {proof,statements,shared,status}=result
 const panel=add(preview,'section','')
 panel.dataset.references=status
 add(panel,'h3','Does the proof reference the cited result?')
 const labels={
  direct:'The index lists a direct reference in a proof body.',
  indirect:'The shortest listed chain passes through '+(proof.length-1)+' intermediate declarations.',
  shared:'The statements share declarations. No chain between distinct declarations was found.',
  statement:'A statement names a cited declaration. No proof chain was found.',
  absent:'No chain was found among the indexed proof references.',
  unlinked:'At least one statement has no linked declaration. The comparison is unavailable.'
 }
 add(panel,'p',labels[status])
 if(shared.length)add(panel,'p','Linked to both statements · '+shared.map(i=>terms[i].title).join(' · '))
 if(!proof.length){
  if(status!=='unlinked')add(panel,'small','An unindexed helper or a different argument could account for the citation.')
 }else add(panel,'small','A constant can occur in an annotation or an unused part of a proof. This does not establish that the citation justifies the claim.')
 if(proof.length&&statements.length)add(panel,'small',' Statement references are listed separately below the proof chain.')
 occurrenceCheck(panel,proof.concat(statements),terms,books,bookId,from,all,checks)
 continuationPanel(preview,terms,books,bookId,from,to,all,checks,selectNext)
}

function occurrenceCheck(panel,steps,terms,books,bookId,from,all,checks,boundary=null){
 if(!steps.length)return
 const check=add(panel,'button','Check archived occurrences · '+steps.length)
 const feedback=add(panel,'p','')
 feedback.setAttribute('role','status')
 check.onclick=async event=>{
  event.stopPropagation()
  check.disabled=true
  feedback.textContent='Checking packet digests and constant names…'
  const output=document.createDocumentFragment()
  try{
   const packets=new Map()
   for(const [index,{origin,target,route}] of steps.entries()){
    if(boundary!==null&&(index===0||index===boundary)){
     add(output,'h4',index<boundary?'First citation':'Second citation')
    }
    if(!panel.isConnected)return
    if(!packets.has(origin))packets.set(origin,await fetchTerm(origin,terms[origin]))
    const packet=packets.get(origin)
    const {node}=follow(packet,route)
    if(packet.kind[node]!==4||packet.payloads[node].name!==terms[target].name)throw Error()
    let book=bookId,claim=from
    if(!all[from].ids.includes(origin)){
     for(const [b,entry] of books.entries()){
      const match=entry.claims.concat(entry.passages).findIndex(item=>item.ids.includes(origin))
      if(match>=0){book=b;claim=match;break}
     }
    }
    const label=route.startsWith('type')?'Statement':'Proof body'
    add(output,'p',label+' · '+terms[origin].title+' → '+terms[target].title)
    add(output,'code',terms[target].name)
    if(books[book].claims.concat(books[book].passages)[claim].ids.includes(origin)){
     const link=add(add(output,'p',''),'a','Inspect occurrence in a new tab ↗')
     link.href='#'+new URLSearchParams({book,claim,id:origin,mode:'lean',view:'tree',route})
     link.target='_blank'
     link.rel='noopener'
     link.dataset.referenceRoute=route
     await appliedPanel(output,{origin,target,route},packet,terms,checks,book,claim)
    }else add(output,'p','No article page for this declaration. Packet '+origin+' · '+route)
   }
   feedback.textContent='Matched archived occurrences · '+steps.length
   panel.append(output)
   check.remove()
  }catch{
   feedback.textContent='Could not confirm the listed references. Check the edition and packet files.'
   check.disabled=false
  }
 }
}

export function evidenceView({terms,books,book,bookId,start,modal,previous,current,visit,checks}){
 const {all,route,links,leaves,cycle,queue}=citations(book,start)
 const title=i=>all[i].number+' · '+all[i].title
 const path=ids=>ids.map(i=>all[i].number||all[i].id).join(' → ')
 const incoming=new Map()
 for(const {from,to} of links){
  if(!incoming.has(to))incoming.set(to,[])
  incoming.get(to).push(from)
 }
 const choices=[...links,...queue.map(from=>({from,to:null}))]
 const selected=previous?choices.findIndex(({from,to})=>all[from].id===previous.claim&&
  (to===null?null:all[to].id)===previous.cited):0
 modal('Article evidence','<section id="articleEvidence"></section>')
 const root=document.getElementById('articleEvidence')
 if(selected<0){
  add(root,'p','This citation is absent from the current edition. The saved judgment was not applied.')
  return
 }
 add(root,'h3',title(start))
 add(root,'p',links.length+' citations · '+leaves.length+' statements with no further indexed citations. A citation may provide context without establishing a claim.')
 if(cycle.length)add(root,'p','Citation cycle · '+path(cycle)+'. Check for independent support.').setAttribute('role','alert')
 const shared=[...incoming].filter(([,parents])=>parents.length>1)
 if(shared.length){
  const block=add(root,'details','')
  add(block,'summary','Shared citations · '+shared.length)
  block.open=shared.length<=3
  for(const [target,parents] of shared){
   add(block,'p',title(target)+' is cited by '+parents.map(i=>all[i].number||all[i].id).join(', ')+'.')
  }
  add(block,'small','A shared citation is a reason to check independence. It does not settle it.')
 }
 const label=add(root,'label','Review a citation or statement')
 const select=add(label,'select','')
 for(const [index,{from,to}] of choices.entries()){
  const text=to===null?'Statement '+title(from):path([...route(from),to])+' · '+all[to].title
  select.add(new Option(text,String(index)))
 }
 select.selectedIndex=selected
 const preview=add(root,'div','')
 let revision=0
 async function show(){
  const serial=++revision
  const {from,to}=choices[select.selectedIndex]
  const ids=to===null?[from]:[from,to]
  preview.textContent='Checking manuscript and reading pages…'
  try{
   const pages=await Promise.all(ids.map(i=>readingEdition(book,all[i],bookId+'-'+i)))
   if(!root.isConnected||serial!==revision)return
   if(pages.some(x=>x.problem))throw Error()
   const context={kind:'article-evidence',article:book.file,manuscript:book.sha,claim:all[from].id,
    cited:to===null?null:all[to].id,citationLine:to===null?null:all[from].cites[to]}
   for(const [j,i] of ids.entries()){
    const item=all[i]
    context[j?'target':'origin']=await digest(JSON.stringify([item.id,item.kind,item.title,item.number,
     item.line,item.end,item.ids,item.cites,pages[j].fragment]))
   }
   const key=storage+'article-evidence/'+await digest(JSON.stringify(context))
   if(serial!==revision||!root.isConnected)return
   preview.replaceChildren()
   add(preview,'p','Reading path · '+path(to===null?route(from):[...route(from),to]))
   for(const [j,i] of ids.entries()){
    const item=all[i],{fragment,lines}=pages[j]
    const headed=j?'Cited statement':'Statement under review'
    add(preview,'h3',headed+' · '+title(i))
    const template=document.createElement('template')
    template.innerHTML=fragment
    for(const [index,p] of template.content.querySelectorAll('p').entries()){
     const heading=p.querySelector('strong')?.textContent
     if(!index||['Assumptions.','Evidence.','What remains open.'].includes(heading))add(preview,'p','').append(...p.childNodes)      // the typeset nodes: a formula's text holds it three times
    }
    add(preview,'small',item.kind+' · '+(item.ids.length?item.ids.length+' Lean links':'No Lean link'))
    const details=add(preview,'details','')
    add(details,'summary','Manuscript lines '+item.line+'–'+item.end)
    add(details,'pre',lines.slice(item.line-1,item.end).join('\n'))
    if(i!==current){
     const button=add(preview,'button','Read '+title(i)+' →')
     button.dataset.evidenceTarget=i
     button.onclick=event=>{event.stopPropagation();visit(i)}
    }
   }
   if(to!==null&&terms.length)referencePanel(preview,terms,books,bookId,from,to,all,checks,(i,j)=>{
    select.selectedIndex=choices.findIndex(x=>x.from===i&&x.to===j)
    select.focus()
    show()
   })
   if(!reviewsAvailable){
    add(preview,'p','Reviews unavailable. Check the annotation plan and Lean support files.').setAttribute('role','alert')
    return
   }
   const entries=readReviews().filter(x=>x.kind===context.kind&&x.key===key&&
    Object.entries(context).every(([k,v])=>x[k]===v))
   if(previous&&previous.key!==key&&select.selectedIndex===selected)
    add(preview,'p','Saved context differs. The earlier judgment was not applied.').setAttribute('role','alert')
   add(preview,'h3','Local judgment · '+judgment(entries))
   for(const entry of entries)add(preview,'blockquote',entry.status+' · '+entry.reviewer+' — '+entry.reason)
   add(preview,'p',to===null?'What evidence supports this statement, and what remains uncertain?':
    'What does the cited statement establish here? Identify any missing assumption.')
   add(preview,'small','Human assessment only. Saved in this browser and included in Export reviews. Lean correspondence is assessed separately.')
   const form=add(preview,'form','')
   form.innerHTML='<label>Reviewer<input required name="reviewer" maxlength="100"></label>'+
    '<label>Scientific support<select name="status"></select></label>'+
    '<label>Evidence and limits<textarea required name="reason" rows="4" maxlength="5000"></textarea></label>'+
    '<button class="primary">Save local judgment</button><p role="status"></p>'
   for(const status of evidenceStatuses)form.elements.status.add(new Option(status,status))
   form.onsubmit=event=>{
    event.preventDefault()
    const message=form.querySelector('[role=status]')
    const reviewer=form.elements.reviewer.value.trim(),reason=form.elements.reason.value.trim()
    const status=form.elements.status.value
    if(!reviewer||!reason||!evidenceStatuses.includes(status)){message.textContent='Enter a reviewer and reason.';return}
    if(serial!==revision||!root.isConnected)return
    const name=to===null?title(from):title(from)+' → '+title(to)
    const url='#'+new URLSearchParams({book:bookId,claim:from,mode:'article'})
    try{saveReview({...context,key,name,url,reviewer,reason,status})}
    catch{message.textContent='Could not save. Your draft is still here.';return}
    form.replaceChildren()
    add(form,'p','Saved locally · '+status).setAttribute('role','status')
    add(form,'button','Show updated judgments').onclick=event=>{event.preventDefault();show()}
   }
  }catch{
   if(serial===revision)preview.textContent='Could not match the reading pages to the manuscript. Review unavailable.'
  }
 }
 select.onchange=show
 show()
}

// Keep editorial text detached until all references match the current proof packet.
export async function workedSteps(guide,book,claim,books,terms,replayRow){
 const article=books[book],item=article.claims.concat(article.passages)[claim]
 const fragment=document.createDocumentFragment(),seen=new Set()
 for(const step of guide.steps??[]){
  if(step.article!==article.file||step.statement!==item.id)continue
  const ids=[...new Set(item.ids)].filter(i=>terms[i].name===step.declaration)
  if(ids.length!==1||seen.has(ids[0]))throw Error()
  const id=ids[0]
  seen.add(id)
  const {report,row}=await replayRow(id,terms[id])
  if(!report.helper_details_sha256||!step.references.length)throw Error()
  const packet=await fetchTerm(id,terms[id]),routes=new Set()
  const panel=add(fragment,'details','')
  panel.className='idea why'
  panel.dataset.workedStep=step.declaration
  add(panel,'summary',step.question)
  add(panel,'small','Editorial explanation · '+terms[id].title)
  add(panel,'p',step.explanation)
  add(panel,'p',step.limit)
  const test=add(panel,'details','')
  add(test,'summary',step.check)
  add(test,'p',step.answer)
  const evidence=add(panel,'details','')
  add(evidence,'summary','Inspect Lean evidence · '+step.references.length)
  add(evidence,'small','The links locate uses in the archived proof. The declaration types come from an unsigned Lean report. The explanation and answer are editorial.')
  for(const ref of step.references){
   const {name,route,module}=ref
   const i=row.helpers.findIndex(h=>h.route===route&&h.name===name)
   const detail=row.helper_details[i]
   if(!detail?.source||detail.module!==module||detail.internal||detail.outside_scan||
      !row.helpers[i].candidates.some(c=>c.module===module)||routes.has(route)||route.split('/')[0]!=='value')throw Error()
   routes.add(route)
   const {node}=follow(packet,route)
   if(packet.kind[node]!==4||packet.payloads[node].name!==name)throw Error()
   const link=add(add(evidence,'p',''),'a',ref.label+' ↗')
   link.href='#'+new URLSearchParams({book,claim,id,mode:'lean',view:'tree',route})
   link.target='_blank'
   link.rel='noopener'
   link.dataset.workedRoute=route
   add(evidence,'small',detail.source.file+' · L'+detail.source.line+' · '+name.split('.').at(-1))
   add(evidence,'p',detail.statement)
  }
 }
 return fragment
}

// A passage may be proposed for several domains, including in other claims.
// Keep each placement separate. A proposal says nothing about necessity.
const premiseIndexes=new WeakMap()
function premiseIndex(article,report){
 if(premiseIndexes.has(article))return premiseIndexes.get(article)
 const items=article.claims.concat(article.passages)
 const incoming=items.map(()=>[]),outgoing=items.map(()=>[])
 items.forEach((item,claim)=>{
  for(const id of new Set(item.ids)){
   for(const input of report.results[id].inputs){
    if(!input.proposition||input.instance)continue
    const entry={claim,id,input}
    outgoing[claim].push(entry)
    for(const ref of input.premises){
     const source=items[ref.index]
     if(!Number.isInteger(ref.index)||source?.id!==ref.id||source.title!==ref.title)throw Error()
     incoming[ref.index].push(entry)
    }
   }
  }
 })
 const index={items,incoming,outgoing}
 premiseIndexes.set(article,index)
 return index
}

export async function articleHypotheses(host,book,claim,books,terms,checks){
 const panel=document.createElement('details')
 panel.className='idea why'
 panel.dataset.hypotheses=''
 const fail=()=>{
  panel.replaceChildren()
  add(panel,'summary','Hypothesis links unavailable · check the edition and replay report')
  panel.setAttribute('role','alert')
  if(!panel.parentNode)host.before(panel)
 }
 try{
  const report=await checks.currentReport()
  if(!report?.classifier_sha256)return
  const article=books[book]
  const {items,incoming,outgoing}=premiseIndex(article,report)
  const here=outgoing[claim],other=incoming[claim].filter(x=>x.claim!==claim)
  if(!here.length&&!other.length)return
  const labels=[]
  if(here.length)labels.push('What does the argument assume? ('+here.length+')')
  if(other.length)labels.push('Where is this passage proposed as support? ('+other.length+')')
  add(panel,'summary',labels.join(' · '))
  const status=add(panel,'p','Checking the manuscript and Lean positions…')
  status.setAttribute('role','status')
  panel.ontoggle=async()=>{
   if(!panel.open)return
   panel.ontoggle=null
   try{
    const body=document.createDocumentFragment(),records=new Map(),pages=new Map()
    const page=async index=>{
     if(!pages.has(index)){
      const edition=await readingEdition(article,items[index],book+'-'+index)
      if(edition.problem)throw Error()
      pages.set(index,edition.lines.slice(items[index].line-1,items[index].end).join('\n'))
     }
     return pages.get(index)
    }
    await page(claim)
    add(body,'p','These are explicit hypotheses in an unsigned Lean report. The links are editorial proposals. Check whether each passage justifies the condition. Parameters and typeclass instances are omitted.')
    const link=(target,index)=>{
     const item=items[index]
     add(target,'a',item.number+' · '+item.title).href='#'+new URLSearchParams({book,claim:index,mode:'article'})
    }
    async function render(body,entries,reverse){
     const groups=new Map()
     for(const entry of entries){
      const key=reverse?entry.claim:JSON.stringify(entry.input.premises.map(p=>p.index))
      if(!groups.has(key))groups.set(key,[])
      groups.get(key).push(entry)
     }
     for(const group of groups.values()){
      const first=group[0]
      if(reverse){
       await page(first.claim)
       link(body,first.claim)
      }else if(!first.input.premises.length)add(body,'strong','No direct passage proposed')
      else for(const ref of first.input.premises){
       link(body,ref.index)
       add(body,'blockquote',await page(ref.index))
      }
      for(const {id,input,claim:origin} of group){
       const key=origin+'-'+id
       if(!records.has(key)){
        const {row}=await checks.replayRow(id,terms[id])
        const packet=await fetchTerm(id,terms[id])
        const notes=await checks.readingNotes(id,book,origin)
        records.set(key,{row,packet,notes})
       }
       const {row,packet,notes}=records.get(key)
       const {route,branch}=input
       if(!route.startsWith('type/')||!route.endsWith('/domain'))throw Error()
       const {node}=follow(packet,route.slice(0,-7))
       if(packet.kind[node]!==7||packet.payloads[node].binderName!==input.name)throw Error()
       const p=add(body,'p','')
       p.dataset.domain=route
       const side=Array.from(branch,c=>c==='L'?'left':'right').join(' → ')
       add(p,'small',terms[id].name+(side?' · Conjunct '+side:''))
       add(p,'br','')
       add(p,'code',input.display)
       if(report.omission_checker_sha256&&row.omissions.some(o=>o.route===route))
        add(p,'strong',' · Lean accepted this proof with this hypothesis alone removed. The scientific interpretation still needs review.')
       if(report.result_checker_sha256&&row.returned?.domains.includes(route))
        add(p,'span',' · The returned rule still expects this input.')
       add(p,'br','')
       add(p,'a','Inspect Lean type →').href='#'+new URLSearchParams({book,claim:origin,id,mode:'lean',view:'tree',route})
       const args={book,claim:origin,id,route}
       const note=notes.find(n=>n.route===route)
       if(note)add(p,'button','Read guide').onclick=()=>checks.review({...args,note})
       add(p,'button','Review hypothesis').onclick=()=>checks.review(args)
      }
     }
    }

    for(const [entries,reverse] of [[here,false],[other,true]]){
     if(!entries.length)continue
     add(body,'h3',reverse?'Hypotheses linked to this passage':'Hypotheses in this argument')
     const declarations=new Map()
     for(const entry of entries){
      if(!declarations.has(entry.id))declarations.set(entry.id,[])
      declarations.get(entry.id).push(entry)
     }
     if(declarations.size===1){
      await render(body,entries,reverse)
      continue
     }
     for(const [id,subset] of declarations){
      const section=add(body,'details','')
      section.dataset.declaration=id
      add(section,'summary',terms[id].name+' · '+subset.length)
      section.ontoggle=async()=>{
       if(!section.open)return
       section.ontoggle=null
       const loading=add(section,'p','Checking Lean positions…')
       loading.setAttribute('role','status')
       const fragment=document.createDocumentFragment()
       try{
        await render(fragment,subset,reverse)
        loading.replaceWith(fragment)
       }catch{
        loading.textContent='Hypothesis links unavailable for this declaration.'
        loading.setAttribute('role','alert')
       }
      }
     }
    }
    status.replaceWith(body)
   }catch{fail()}
  }
  host.before(panel)
 }catch{fail()}
}

// Editorial guides can ask about a gap. Keep them separate from direct
// annotations, even if both point to the same binder and passage.
export function guidedPassages(host,guide,book,claim,books,terms,replayRow,review){
 const article=books[book],items=article.claims.concat(article.passages)
 const here=items[claim].id
 const bridge=guide.bridge?.plan.article===article.file&&guide.bridge.plan.statement===here?guide.bridge:null
 const notes=guide.entries.filter(n=>n.article===article.file&&(n.source===here||n.statement===here))
 if(!notes.length)return
 const panel=document.createElement('details')
 panel.className='idea why'
 panel.dataset.guidedPassages=''
 add(panel,'summary',bridge?'Compare hypotheses'+' · '+bridge.plan.question:'Compare passages with Lean hypotheses · '+notes.length+' editorial links')
 const status=add(panel,'p','Checking guide locations…')
 status.setAttribute('role','status')
 panel.ontoggle=async()=>{
  if(!panel.open)return
  panel.ontoggle=null
  try{
   const body=document.createDocumentFragment(),pages=new Map(),records=new Map(),seen=new Set()
   const groups=new Map()
   const locate=async key=>{
    if(!pages.has(key)){
     const matches=items.flatMap((item,i)=>item.id===key?[i]:[])
     if(matches.length!==1)throw Error()
     const index=matches[0]
     const page=await readingEdition(article,items[index],book+'-'+index)
     if(page.problem)throw Error()
     pages.set(key,{index,lines:page.lines,item:items[index]})
    }
    return pages.get(key)
   }
   for(const note of notes){
    const {index:source,lines,item}=await locate(note.source)
    const {index:origin,item:target}=await locate(note.statement)
    const {start,end,route}=note
    if(!Number.isInteger(start)||!Number.isInteger(end)||start<item.line||end>item.end||end<start||
       lines.slice(start-1,end).join('\n')!==note.quote||
       ![note.explanation,note.question,note.quote].every(t=>typeof t==='string'&&t.trim()))throw Error()
    const ids=[...new Set(target.ids)].filter(i=>terms[i].name===note.declaration)
    if(ids.length!==1)throw Error()
    const id=ids[0],key=origin+'-'+id+'-'+route
    if(seen.has(key))throw Error()
    seen.add(key)
    if(!records.has(id)){
     const {report,row}=await replayRow(id,terms[id])
     if(!report.classifier_sha256)throw Error()
     records.set(id,{row,report,packet:await fetchTerm(id,terms[id])})
    }
    const {row,packet}=records.get(id)
    const input=row.inputs.find(h=>h.route===route)
    if(!input?.proposition||input.instance||input.display!==note.domain||
       !route.startsWith('type/')||!route.endsWith('/domain'))throw Error()
    const {node}=follow(packet,route.slice(0,-7))
    if(packet.kind[node]!==7||packet.payloads[node].binderName!==input.name)throw Error()
    const range=[source,start,end].join('-')
    if(!groups.has(range))groups.set(range,{source,start,end,quote:note.quote,domains:new Map()})
    const {domains}=groups.get(range)
    const topic=JSON.stringify([id,route,note.explanation,note.question])
    if(!domains.has(topic))domains.set(topic,[])
    domains.get(topic).push({book,claim:origin,id,route,note})
   }
   if(bridge)await showBridge(body,bridge,book,claim,records,groups)
   add(body,'p','These editorial questions connect passages to formal conditions. A passage may leave a condition unresolved. Each review belongs to one statement and one Lean position.')
   function title(parent,index){
    const text=items[index].number+' · '+items[index].title
    if(index===claim)add(parent,'strong',text)
    else add(parent,'a',text).href='#'+new URLSearchParams({book,claim:index,mode:'article'})
   }
   for(const {source,start,end,quote,domains} of groups.values()){
    const heading=add(body,'p','Passage · ')
    title(heading,source)
    const excerpt=add(body,'details','')
    add(excerpt,'summary',start===end?'Line '+start:'Lines '+start+'–'+end)
    add(excerpt,'blockquote',quote)
    for(const placements of domains.values()){
     const {note}=placements[0]
     const topic=add(body,'details','')
     add(topic,'summary',note.question)
     add(topic,'p',note.explanation)
     add(topic,'small',note.declaration)
     add(add(topic,'p',''),'code',note.domain)
     for(const args of placements){
      const {claim:origin,id,route}=args
      const row=add(topic,'p','Statement · ')
      row.dataset.guidePlacement=origin+'-'+id
      title(row,origin)
      add(row,'br','')
      add(row,'a','Inspect Lean type →').href='#'+new URLSearchParams({book,claim:origin,id,mode:'lean',view:'tree',route})
      add(row,'button','Review with guide').onclick=()=>review(args)
     }
    }
   }
   status.replaceWith(body)
  }catch{
   status.textContent='Guide locations could not be verified against this edition.'
   status.setAttribute('role','alert')
  }
 }
 host.before(panel)
}

// Match the unsigned record produced by replay.canonical for a bridge plan.
function canonicalRecord(value){
 if(Array.isArray(value))return '['+value.map(canonicalRecord).join(', ')+']'
 if(value&&typeof value==='object')return '{'+Object.keys(value).sort().map(k=>
  JSON.stringify(k)+': '+canonicalRecord(value[k])).join(', ')+'}'
 return JSON.stringify(value)
}
async function showBridge(body,bridge,book,claim,records,groups){
 const {plan,source,sha256,results}=bridge
 const {report}=records.values().next().value
 if(await digest(source)!==sha256||await digest(canonicalRecord([report.lean,plan,sha256,results]))!==bridge.digest||
    results.length!==plan.results.length||!results.length||plan.inputs.length<2)throw Error()
 const section=add(body,'section','')
 section.dataset.bridge=''
 add(section,'strong','Comparison of formal conditions')
 if(plan.cases)caseComparison(section,plan,source)
 add(section,'p',plan.limit)
 const placements=[...groups.values()].flatMap(g=>[...g.domains.values()].flat())
 const aliases=plan.inputs.map(i=>i.alias)
 for(const ref of plan.inputs){
  const matches=placements.filter(p=>p.claim===claim&&p.note.declaration===ref.declaration&&p.route===ref.route)
  if(matches.length!==1)throw Error()
  const {id,route,note}=matches[0]
  const p=add(section,'p','')
  add(p,'a',ref.alias+' · '+ref.declaration+' →').href='#'+new URLSearchParams({book,claim,id,mode:'lean',view:'tree',route})
  add(p,'br','')
  add(p,'code',note.domain)
 }
 add(section,'small','Editorial explanations · expand for the reported theorem types')
 for(const [i,result] of results.entries()){
  if(result.name!==plan.results[i].name||JSON.stringify(result.aliases)!==JSON.stringify(aliases)||
     result.axioms.some(a=>!['propext','Classical.choice','Quot.sound'].includes(a)))throw Error()
  add(section,'p',plan.results[i].text)
  const detail=add(section,'details','')
  add(detail,'summary',result.name)
  add(detail,'pre',result.type)
  add(detail,'small','Reported axioms · '+(result.axioms.join(', ')||'none'))
 }
 const proof=add(section,'details','')
 add(proof,'summary','Inspect the Lean comparison source')
 add(proof,'p','Unsigned compilation record · '+report.lean+'. The browser checks the archive and does not run Lean.')
 add(proof,'pre',source)
 add(proof,'small','Source SHA-256 · '+sha256)
}

// A case is a complete assignment. Never mix columns from different rows.
function caseComparison(section,plan,source){
 const {columns,rows}=plan.cases
 if(!columns.length||!rows.length||rows.some(r=>r.length!==columns.length||r.some(n=>!Number.isSafeInteger(n)||n<0)))throw Error()
 const predicates=plan.inputs.map(ref=>[ref.alias,...ref.arguments].join(' ')).join(' ∧ ')
 const alternatives=rows.map(row=>'('+columns.map((c,i)=>c+' = '+row[i]).join(' ∧ ')+')')
 const theorem='theorem AtlasCases.exhaustive ('+columns.join(' ')+' : Nat) :\n    '+
  predicates+' ↔\n    '+alternatives.join(' ∨\n    ')+' := by\n'
 if(!source.includes(theorem)||plan.results.at(-1).name!=='AtlasCases.exhaustive')throw Error()
 const box=add(section,'div','')
 box.dataset.cases=''
 add(box,'h3','Compare possible counts')
 add(box,'p','All '+rows.length+' cases satisfy the same conditions. Choose two to see which counts can change.')
 const table=add(box,'table','')
 const head=add(add(table,'thead',''),'tr','')
 add(head,'th','Count').scope='col'
 const choices=['A','B'].map((label,i)=>{
  const cell=add(head,'th','')
  cell.scope='col'
  const select=add(add(cell,'label',label+' '),'select','')
  select.setAttribute('aria-label','Case '+label)
  rows.forEach((_,j)=>select.add(new Option(String(j+1),String(j))))
  select.selectedIndex=i?rows.length-1:0
  select.onchange=update
  return select
 })
 add(head,'th','B − A').scope='col'
 const tbody=add(table,'tbody','')
 const status=add(box,'div','')
 status.setAttribute('role','status')
 function update(){
  const [a,b]=choices.map(el=>rows[el.selectedIndex])
  tbody.replaceChildren()
  const changed=[]
  columns.forEach((column,i)=>{
   const row=add(tbody,'tr','')
   add(row,'th',column).scope='row'
   add(row,'td',a[i])
   add(row,'td',b[i])
   const delta=b[i]-a[i]
   add(row,'td',(delta>0?'+':'')+delta)
   if(delta)changed.push(column)
  })
  status.textContent=changed.length?'Counts that differ · '+changed.join(', '):'The two selections are identical.'
 }
 update()
}

// A comparison names the saved reference. The replacement is checked in a separate Lean run.
export async function alternativeProof(host,record,book,claim,books,terms,replayRow){
 const {digest:stamp,...data}=record
 const ids=books[book].claims.concat(books[book].passages)[claim].ids
 if(!data.results.some(r=>ids.includes(r.index)))return
 const fragment=document.createDocumentFragment()
 for(const [j,row] of data.results.entries()){
  const {index:id,target,original,route,before,after}=row
  if(!ids.includes(id))continue
  const term=terms[id]
  const {report,row:replayed}=await replayRow(id,term)
  const refs=replayed.axiom_routes.groups
  const listed=[...new Set(refs.flatMap(g=>g.axioms))].sort()
  const z=await fetchTerm(id,term)
  const {node}=follow(z,route)
  const step=data.plan.targets[j]
  if(await digest(data.source)!==data.sha256||await digest(canonicalRecord([report.lean,data]))!==stamp||
     target!==term.name||step.name!==target||!route.startsWith('value')||
     z.kind[node]!==4||z.payloads[node].name!==original||
     !refs.some(g=>g.names.includes(original))||JSON.stringify(listed)!==JSON.stringify(before)||
     after.some(a=>!before.includes(a))||after.length>=before.length)throw Error()
  const panel=add(fragment,'details','')
  panel.className='axioms'
  panel.dataset.alternative=String(id)
  const removed=before.filter(a=>!after.includes(a))
  add(panel,'summary','Same statement without '+removed.join(' or '))
  add(panel,'p',step.explanation)
  add(panel,'p','Original proof · '+before.join(', '))
  add(panel,'p','Alternative proof · '+(after.join(', ')||'no reported axioms'))
  add(panel,'a','Inspect the original call to '+original+' →').href='#'+new URLSearchParams({book,claim,id,mode:'lean',view:'tree',route})
  add(panel,'p','The replay reports kernel acceptance with the original statement and all its assumptions. The article still needs evidence for those assumptions.')
  const proof=add(panel,'details','')
  add(proof,'summary','Compare the statement and replacement proof')
  add(proof,'pre',row.statement)
  add(proof,'pre',data.body)
  const source=add(proof,'details','')
  add(source,'summary','Full substitution check')
  add(source,'small','Unsigned record · '+report.lean+'. The browser checks the archive and does not run Lean.')
  add(source,'pre',data.source)
  add(source,'small','Source SHA-256 · '+data.sha256)
 }
 host.before(fragment)
}

export async function counterexamples(host,record,book,claim,books,terms,replayRow){
 const {digest:stamp,...data}=record
 const ids=books[book].claims.concat(books[book].passages)[claim].ids
 if(!data.results.some(r=>ids.includes(r.index)))return
 const fragment=document.createDocumentFragment()
 const panel=add(fragment,'details','')
 panel.className='axioms'
 panel.dataset.failures=''
 add(panel,'summary','What fails if we remove one assumption?')
 add(panel,'p','Each hypothetical case breaks the selected assumption and the conclusion. Every other hypothesis still holds. Select an assumption to see the case.')
 let checked=false
 for(const [j,row] of data.results.entries()){
  const {index:id,route,domain}=row
  if(!ids.includes(id))continue
  const term=terms[id]
  const {report,row:replayed}=await replayRow(id,term)
  if(!checked){
   if(data.results.length!==data.cases.length||await digest(data.source)!==data.sha256||
      await digest(canonicalRecord([report.lean,data]))!==stamp)throw Error()
   checked=true
  }
  const item=data.cases[j]
  const input=replayed.inputs.find(x=>x.route===route)
  if(term.name!==item.target||!input?.proposition||input.instance||input.name!==item.drop||
     input.display!==domain||row.name!=='AtlasFailure'+j)throw Error()
  const section=add(panel,'details','')
  section.dataset.failure=row.name
  add(section,'summary',item.drop+' · '+domain)
  add(section,'p',item.explanation)
  for(const param of replayed.inputs.filter(x=>!x.proposition)){
   const value=item.values[param.name]
   if(typeof value!=='string')throw Error()
   add(add(section,'div',''),'code',param.name+' = '+value)
  }
  add(section,'a','Inspect the original hypothesis →').href='#'+new URLSearchParams({book,claim,id,mode:'lean',view:'tree',route})
  const proof=add(section,'details','')
  add(proof,'summary','Check the instantiated statement')
  add(proof,'p','The certificate negates the selected hypothesis and the final conclusion. The remaining conditions appear in their original order.')
  add(proof,'pre',row.type)
  add(proof,'small','Reported axioms · '+(row.axioms.join(', ')||'none'))
 }
 const source=add(panel,'details','')
 add(source,'summary','Full Lean check')
 add(source,'p','Unsigned compilation record. The browser checks the archive and does not run Lean. The explanation is editorial.')
 add(source,'pre',data.source)
 add(source,'small','Source SHA-256 · '+data.sha256)
 host.before(fragment)
}

export function compatibleReadings(a,b,error,value){
 const low=Math.max(a,b)-error,high=Math.min(a,b)+error
 return {low,high,separate:low>high,fitsA:Math.abs(value-a)<=error,fitsB:Math.abs(value-b)<=error}
}

export function sharedOffset(rows,c,e){
 const gaps=rows.map(([id,a,b])=>({id,d:a-b}))
 const single=gaps.find(g=>Math.abs(g.d)>2*(c+e))
 if(single)return {separate:[single.id]}
 const low=gaps.reduce((x,y)=>x.d<y.d?x:y)
 const high=gaps.reduce((x,y)=>x.d>y.d?x:y)
 if(high.d-low.d>4*e)return {separate:[low.id,high.id]}
 // Choose the feasible offset difference closest to zero, then split it across the models.
 const k=Math.max(high.d-2*e,Math.min(0,low.d+2*e))
 const u=-Math.trunc(k/2),v=k+u
 const readings=rows.map(([id,a,b])=>[id,Math.max(a+u,b+v)-e])
 return {u,v,readings}
}

export function designResult(rows,chosen,c,e){
 const solution=sharedOffset(chosen,c,e)
 if(solution.separate)return solution
 for(const row of rows){
  if(!chosen.some(r=>r[0]===row[0])&&sharedOffset([...chosen,row],c,e).separate)
   return {...solution,add:[row[0]]}
 }
 return {...solution,add:sharedOffset(rows,c,e).separate??null}
}

export function fitRun(residuals,c,e){
 const low=Math.min(...residuals),high=Math.max(...residuals)
 const left=Math.max(-c,high-e),right=Math.min(c,low+e)
 const minimum=Math.max(0,high-c,-low-c,Math.ceil((high-low)/2))
 const single=residuals.findIndex(r=>Math.abs(r)>c+e)
 const conflict=left<=right?[]:single>=0?[single]:[residuals.indexOf(low),residuals.indexOf(high)]
 return {interval:left<=right?[left,right]:null,minimum,conflict}
}

function runPanel(parent,rows,plan,measurement){
 const box=add(parent,'details','')
 box.dataset.runFit=''
 add(box,'summary','Which models fit my readings?')
 add(box,'p','Enter readings from one run in units of '+plan.unit+'. Leave unmeasured labels blank. Each explanation uses one fixed calibration offset plus a bounded error per reading.')
 function number(text,min,initial){
  const field=add(add(box,'label',text),'input','')
  field.type='number'
  field.min=String(min)
  field.max='1000000000'
  field.value=initial
  return field
 }
 const offset=number('Offset limit for this run',0,'2')
 const error=number('Separate error limit for this run',0,'0')
 const fields=rows.map(([i])=>number('Reading at label '+i,-1000000000,''))
 const result=add(box,'div','')
 result.setAttribute('role','status')
 const save=add(box,'button','Save readings and fit')
 add(box,'small','Check this trusted article with proof-atlas check-run PROJECT run.json --compile. The browser calculates locally.')
 function refresh(){
  save.disabled=true
  save.onclick=null
  result.replaceChildren()
  const readings=[]
  const predicted=[]
  for(const [j,field] of fields.entries()){
   if(field.value===''&&!field.validity.badInput)continue
   readings.push([rows[j][0],field.valueAsNumber])
   predicted.push(rows[j])
  }
  if(fields.some(f=>f.validity.badInput)){
   add(result,'p','Complete each reading or leave it blank.')
   return
  }
  if(![offset,error,...fields.filter(f=>f.value!=='')].every(f=>Number.isSafeInteger(f.valueAsNumber)&&f.validity.valid)){
   add(result,'p','Enter whole numbers within the field limits. Error and offset limits must be nonnegative.')
   return
  }
  if(!readings.length){add(result,'p','Enter at least one reading.');return}
  const c=offset.valueAsNumber,e=error.valueAsNumber
  const solution={}
  for(const [column,name] of [[1,'A'],[2,'B']]){
   const residuals=readings.map(([,z],j)=>z-predicted[j][column])
   const fit=fitRun(residuals,c,e)
   solution[name]=fit
   const section=add(result,'div','')
   section.dataset.fit=name
   add(section,'strong','Model '+name+(fit.interval?' fits':' does not fit'))
   if(fit.interval){
    const [l,h]=fit.interval
    add(section,'p',l===h?'Only possible offset · '+l:'Possible offsets · '+l+' to '+h)
   }else{
    const [i,j]=fit.conflict
    add(section,'p',j===undefined?'Label '+readings[i][0]+' alone rules it out. Its reading differs from the prediction by '+Math.abs(residuals[i])+', above the combined limit of '+(c+e)+'.':
     'Labels '+readings[i][0]+' and '+readings[j][0]+' require incompatible offsets. Their residuals differ by '+(residuals[j]-residuals[i])+', above twice the separate error limit ('+(2*e)+'). Each label fits on its own.')
   }
   add(section,'p','Minimum separate error limit with the offset bound fixed · '+fit.minimum)
   const steps=add(section,'details','')
   add(steps,'summary','Inspect each offset constraint')
   add(steps,'p','Start with offsets from '+(-c)+' to '+c+'. Subtract the prediction from each reading and allow ±'+e+'. All intervals must overlap.')
   residuals.forEach((r,j)=>add(steps,'p','Label '+readings[j][0]+' · '+readings[j][1]+' − ('+predicted[j][column]+') = '+r+' · offsets '+(r-e)+' to '+(r+e)))
  }
  add(result,'small','A fit means the readings are possible under these bounds. Other explanations may also fit.')
  save.disabled=false
  save.onclick=()=>downloadRun('run.json',{measurement,readings,offset:c,error:e,result:solution})
 }
 box.oninput=refresh
 refresh()
}

function downloadRun(filename,request){
 const file=document.createElement('a')
 file.download=filename
 file.href=URL.createObjectURL(new Blob([JSON.stringify(request,null,2)],{type:'application/json'}))
 file.click()
 setTimeout(()=>URL.revokeObjectURL(file.href),1000)
}

function offsetPanel(parent,rows,plan,measurement){
 const box=add(parent,'details','')
 box.dataset.offset=''
 add(box,'summary','What if the readings share a calibration offset?')
 add(box,'p','Plan a new run in units of '+plan.unit+'. Every reading uses the same instrument offset plus a separate bounded error. Each model can explain the run with a different offset, but must keep it fixed across labels.')
 const fields=add(box,'fieldset','')
 add(fields,'legend','Measure these labels again')
 const checks=rows.map(([i,a,b])=>{
  const label=add(fields,'label','')
  const field=add(label,'input','')
  field.type='checkbox'
  field.checked=true
  add(label,'span','Label '+i+' · A − B = '+(a-b))
  return field
 })
 function bound(text,n){
  const field=add(add(box,'label',text),'input','')
  field.type='number'
  field.min='0'
  field.max='1000000000'
  field.value=String(n)
  return field
 }
 const offset=bound('Maximum absolute offset',2)
 const error=bound('Maximum separate error per reading',0)
 const result=add(box,'div','')
 result.setAttribute('role','status')
 const save=add(box,'button','Save measurement plan')
 add(box,'small','Verify the saved plan with proof-atlas check-design PROJECT design.json --compile on a trusted article.')
 function refresh(){
  result.replaceChildren()
  save.disabled=true
  save.onclick=null
  const chosen=rows.filter((_,i)=>checks[i].checked)
  if(!chosen.length){add(result,'p','Choose at least one label.');return}
  if(![offset,error].every(f=>Number.isSafeInteger(f.valueAsNumber)&&f.validity.valid)){
   add(result,'p','Enter nonnegative whole numbers up to one billion.')
   return
  }
  const c=offset.valueAsNumber,e=error.valueAsNumber
  const solution=designResult(rows,chosen,c,e)
  save.disabled=false
  save.onclick=()=>{
   const request={measurement,labels:chosen.map(r=>r[0]),offset:c,error:e,result:solution}
   downloadRun('design.json',request)
  }
  const gaps=chosen.map(([,a,b])=>a-b)
  const width=Math.max(...gaps)-Math.min(...gaps)
  if(solution.separate){
   if(solution.separate.length===1){
    add(result,'strong','Label '+solution.separate[0]+' alone separates the models.')
    add(result,'p','Its absolute gap exceeds twice the combined error limit of '+(c+e)+'.')
   }else{
    add(result,'strong','Labels '+solution.separate.join(' and ')+' together separate the models.')
    add(result,'p','No selected label works alone. Subtracting readings cancels the shared offset. The signed gaps span '+width+', greater than four times the separate error ('+(4*e)+').')
   }
   add(result,'p','No set of readings fits both models. A measurement may still fit neither.')
  }else{
   add(result,'strong','Both models can explain the same run.')
   add(result,'p','One possible offset for A is '+solution.u+' and for B is '+solution.v+'.')
   const table=add(result,'table','')
   const head=add(add(table,'thead',''),'tr','')
   for(const name of ['Label','Reading','Error A','Error B'])add(head,'th',name).scope='col'
   const body=add(table,'tbody','')
   solution.readings.forEach(([id,z],i)=>{
    const [,a,b]=chosen[i]
    const tr=add(body,'tr','')
    add(tr,'th',String(id)).scope='row'
    for(const n of [z,z-a-solution.u,z-b-solution.v])add(tr,'td',String(n))
   })
   const other=solution.add
   add(result,'p',other?'Keep the selected labels and add '+(other.length===1?'label ':'labels ')+other.join(' and ')+'. '+(other.length===1?'One additional label suffices.':'No single additional label suffices.'):'No finite choice of labels guarantees separation at these limits. Other readings could still exclude a model.')
  }
 }
 box.oninput=refresh
 refresh()
 add(box,'small','The example readings are hypothetical. Inspect SharedOffset.overlap, SharedOffset.pairTest and allDesigns in the Lean statements above.')
}

async function measurementPanel(panel,record,answers){
 const {digest:hash,...data}=record
 const {plan,source,sha256,claims}=data
 const pair=plan.answers.map(i=>answers[i])
 if(await digest(source)!==sha256||await digest(canonicalRecord(data))!==hash||
    pair.some((a,i)=>a.digest!==data.answers[i]))throw Error()
 const box=add(panel,'details','')
 box.dataset.measurement=''
 add(box,'summary','Which measurement could distinguish the models?')
 pair.forEach((a,i)=>add(box,'p',(i?'B':'A')+' · '+a.title))
 add(box,'p','One unit is '+plan.unit+'. All readings and absolute error limits below are whole numbers of these units.')
 const table=add(box,'table','')
 const head=add(add(table,'thead',''),'tr','')
 for(const title of ['Label','A','B','Gap'])add(head,'th',title).scope='col'
 const body=add(table,'tbody','')
 const rows=[...plan.observed.map(([i,x])=>[i,x,x]),...plan.differences]
 const label=add(box,'label','Sample label')
 const selector=add(label,'select','')
 for(const [i,a,b] of rows){
  const tr=add(body,'tr','')
  add(tr,'th',String(i)).scope='row'
  for(const n of [a,b,Math.abs(a-b)])add(tr,'td',String(n))
  selector.add(new Option(String(i)+(a===b?' · observed':' · different predictions')))
 }
 const labels=plan.observed.map(r=>r[0]).join(', ')
 add(box,'p','Both models agree with the exact readings at labels '+labels+'. They differ only at '+plan.differences.map(r=>r[0]).join(', ')+'.')
 if(plan.early_ceiling!==undefined)add(box,'p','For any later function matching those exact readings, an initial value of at most '+plan.early_ceiling+' implies an increase at each observed label. This argument leaves all other labels unrestricted.')
 function number(text,min){
  const input=add(add(box,'label',text),'input','')
  input.type='number'
  input.min=String(min)
  input.max='1000000000'
  input.step='1'
  return input
 }
 const error=number('Maximum absolute error',0)
 const reading=number('Hypothetical reading',-1000000000)
 const result=add(box,'div','')
 result.setAttribute('role','status')
 function refresh(){
  result.replaceChildren()
  const [,a,b]=rows[selector.selectedIndex]
  const e=error.valueAsNumber,z=reading.valueAsNumber
  if(![error,reading].every(f=>Number.isSafeInteger(f.valueAsNumber)&&f.validity.valid)){
   add(result,'p','Enter whole numbers within the field limits. Error must be nonnegative.')
   return
  }
  const {low,high,separate,fitsA,fitsB}=compatibleReadings(a,b,e,z)
  add(result,'p','A allows '+(a-e)+' to '+(a+e)+'. B allows '+(b-e)+' to '+(b+e)+'.')
  add(result,'strong',separate?'No reading fits both.':'Shared readings · '+low+' to '+high)
  add(result,'p','A gap greater than twice the error separates the ranges. The gap is '+Math.abs(a-b)+' and twice the error is '+(2*e)+'.')
  add(result,'p',z+' fits '+(fitsA?(fitsB?'both models':'only A'):(fitsB?'only B':'neither model'))+'.')
 }
 function select(){
  const [,a,b]=rows[selector.selectedIndex]
  reading.value=String(a)
  refresh()
 }
 error.value='0'
 selector.selectedIndex=plan.observed.length
 selector.onchange=select
 error.oninput=reading.oninput=refresh
 select()
 add(box,'small','Changing the label resets the reading to A. These are hypothetical measurements. Other models could fit the same data.')
 const proof=add(box,'details','')
 add(proof,'summary','Inspect the Lean statements')
 add(proof,'p','Unsigned compilation record. The calculator uses integer arithmetic in the browser.')
 for(const c of claims){
  add(proof,'strong',c.name)
  add(proof,'pre',c.type)
  add(proof,'small','Reported axioms · '+(c.axioms.join(', ')||'none'))
 }
 const full=add(proof,'details','')
 add(full,'summary','Full Lean source')
 add(full,'pre',source)
 add(full,'small','SHA-256 · '+sha256)
 if(plan.shared_offset){
  offsetPanel(box,rows,plan,hash)
  runPanel(box,rows,plan,hash)
 }
}

export function runSensitivity(residuals,c,e){
 const candidates=new Set([-c,...residuals.map(r=>r-e)])
 const options=[]
 let minimum=residuals.length
 for(const offset of [...candidates].sort((a,b)=>a-b)){
  if(offset < -c||offset>c)continue
  const lines=residuals.flatMap((r,i)=>Math.abs(r-offset)>e?[i+2]:[])
  if(lines.length>minimum)continue
  if(lines.length<minimum)options.length=0
  minimum=lines.length
  if(!options.some(x=>String(x.lines)===String(lines)))options.push({lines,offset})
 }
 return {minimum,options}
}

export function commonWindow(windows,c,excluded){
 let lower=-c,upper=c
 for(const [line,lo,hi] of windows){
  if(excluded.has(line))continue
  lower=Math.max(lower,lo)
  upper=Math.min(upper,hi)
 }
 function reasons(value,index,limit){
  const found=windows.filter(w=>!excluded.has(w[0])&&w[index]===value).map(w=>'line '+w[0])
  if(value===limit)found.push('instrument')
  return found.join(', ')
 }
 return {lower,upper,left:reasons(lower,1,-c),right:reasons(upper,2,c)}
}

function windowDiagram(box,item,predictions){
 const {request:{readings,offset:c,error:e},claims,source,sensitivity}=item
 const models=['A','B']
 const windows=models.map((name,col)=>{
  const values=readings.map(([i,z],j)=>{
   const r=z-predictions.get(i)[col]
   return [j+2,r-e,r+e]
  })
  if(canonicalRecord(values)!==canonicalRecord(sensitivity[name].windows))throw Error()
  return values
 })
 const domain=windows.flat().flatMap(w=>w.slice(1))
 const start=Math.min(-c,...domain),end=Math.max(c,...domain)
 const position=x=>start===end?50:100*(x-start)/(end-start)
 const range=(a,b)=>a===b?String(a):a+' to '+b
 const study=document.documentElement.dataset.windowStudy
 const section=add(box,'details','')
 section.dataset.windows=''
 add(section,'summary','Which lines can share one offset?')
 add(section,'p','Keep any lines from the original CSV. Each range spans reading minus prediction, plus or minus '+e+'. One offset must lie in every retained range and the instrument range.')
 const controls=add(section,'fieldset','')
 add(controls,'legend','Keep CSV lines')
 const inputs=readings.map((_,j)=>{
  const label=add(controls,'label','')
  const input=add(label,'input','')
  input.type='checkbox'
  input.checked=true
  input.value=String(j+2)
  label.append(String(j+2))
  input.onchange=refresh
  return input
 })
 add(section,'button','Keep all lines').onclick=()=>{
  inputs.forEach(input=>input.checked=true)
  refresh()
 }
 if(study)add(section,'small','Both models use the same scale · '+range(start,end)+'. Bounds are inclusive.')
 else add(section,'small','Both models use the same scale · '+range(start,end)+'. Dots mark single offsets. Use the printed bounds for exact values.')
 function bar(parent,label){
  const row=add(parent,'div','')
  row.dataset.windowRow=label
  add(row,'span',label)
  const value=add(row,'span','')
  const track=add(row,'span','')
  track.setAttribute('aria-hidden','true')
  if(study==='reference')track.style.visibility='hidden'
  const mark=add(track,'span','')
  return (a,b,off=false)=>{
   row.toggleAttribute('data-inactive',off)
   value.textContent=(off?'Skipped · ':'')+(a>b?'No overlap':range(a,b))
   mark.hidden=a>b
   mark.style.left=position(a)+'%'
   mark.style.width=Math.max(0,position(b)-position(a))+'%'
   mark.toggleAttribute('data-point',a===b)
  }
 }
 const displays=models.map((name,col)=>{
  const group=add(section,'div','')
  group.dataset.windowsModel=name
  add(group,'strong','Model '+name)
  bar(group,'Instrument')(-c,c)
  const bars=windows[col].map(([line])=>bar(group,'Line '+line))
  const shared=bar(group,'Shared')
  const summary=add(group,'p','')
  summary.setAttribute('aria-live','polite')
  const proof=add(group,'details','')
  add(proof,'summary','Why the intersection works · Lean '+name)
  add(proof,'p','The keep function takes CSV line numbers. The proof covers every selection and every integer offset. A shared point counts as a fit. The browser computes this preview from the unsigned article.')
  const declaration=source.split('\n').find(line=>line.startsWith('def windows'+name+' '))
  if(!declaration)throw Error()
  add(proof,'pre',declaration)
  for(const [title,key] of [
   ['Convert the numbered records to intervals','data'+name],
   ['Intersect the retained intervals','selected'+name],
   ['Check the lower bound against the upper bound','possible'+name]
  ]){
   const claim=claims.find(x=>x.name===key)
   if(!claim)throw Error()
   add(proof,'strong',title+' · '+key)
   add(proof,'pre',claim.type).dataset.windowClaim=key
   add(proof,'small','Reported axioms · '+(claim.axioms.join(', ')||'none'))
  }
  return excluded=>{
   const {lower,upper,left,right}=commonWindow(windows[col],c,excluded)
   windows[col].forEach(([line,a,b],i)=>bars[i](a,b,excluded.has(line)))
   shared(lower,upper)
   const status=excluded.size===readings.length?'No evidence retained. Only the instrument limit remains.':
    lower>upper?'No fit. The lower bound exceeds the upper by '+(lower-upper)+'.':
    lower===upper?'Only offset '+lower+' fits.':'Any integer from '+lower+' to '+upper+' fits.'
   summary.textContent=status+' Lower bound '+lower+' from '+left+'. Upper bound '+upper+' from '+right+'.'
  }
 })
 function refresh(){
  const excluded=new Set(inputs.filter(x=>!x.checked).map(x=>Number(x.value)))
  displays.forEach(render=>render(excluded))
 }
 refresh()
 add(section,'small','This selection affects only the diagrams. Full log results follow.')
}

async function recordedPanel(panel,record,measurement){
 const {digest:stamp,...item}=record
 const {csv,csv_sha256,request,result,source,sha256,claims}=item
 const {readings,offset:c,error:e}=request
 if(request.measurement!==measurement.digest||await digest(canonicalRecord(item))!==stamp||
    await digest(csv)!==csv_sha256||await digest(source)!==sha256||!source.startsWith(measurement.source))throw Error()
 const lines=csv.trimEnd().split('\n')
 if(csv!=='label,reading,offset_limit,error_limit\n'+readings.map(([i,z])=>[i,z,c,e].join(',')+'\n').join(''))throw Error()
 const plan=measurement.plan
 const predictions=new Map([...plan.observed.map(([i,x])=>[i,[x,x]]),...plan.differences.map(([i,a,b])=>[i,[a,b]])])
 const box=add(panel,'details','')
 box.dataset.log=''
 add(box,'summary','Check the recorded run · '+readings.length+' readings')
 add(box,'p','One unit is '+plan.unit+'. The log allows one shared offset of at most ±'+c+' and separate errors of at most ±'+e+'.')
 const raw=add(box,'details','')
 add(raw,'summary','Inspect original CSV')
 add(raw,'pre',csv)
 add(raw,'small','SHA-256 · '+csv_sha256)
 const save=add(raw,'button','Download original CSV')
 save.onclick=()=>{
  const link=document.createElement('a')
  link.download='readings.csv'
  link.href=URL.createObjectURL(new Blob([csv],{type:'text/csv'}))
  link.click()
  setTimeout(()=>URL.revokeObjectURL(link.href),1000)
 }
 const table=add(box,'table','')
 const head=add(add(table,'thead',''),'tr','')
 for(const name of ['Line','Label','Reading','A','B'])add(head,'th',name).scope='col'
 const body=add(table,'tbody','')
 const rows=readings.map(([i,z],j)=>{
  const tr=add(body,'tr','')
  tr.dataset.line=String(j+2)
  tr.tabIndex=-1
  add(tr,'th',String(j+2)).scope='row'
  for(const n of [i,z,...predictions.get(i)])add(tr,'td',String(n))
  return tr
 })
 add(box,'small','A and B are predictions before calibration. Line numbers include the CSV header.')
 if(item.sensitivity?.A.windows)windowDiagram(box,item,predictions)
 const preview=add(box,'div','')
 preview.hidden=true
 const outcome=add(preview,'p','')
 outcome.setAttribute('aria-live','polite')
 const restore=add(preview,'button','Show all lines')
 function showSubset(excluded){
  rows.forEach((row,i)=>row.toggleAttribute('data-omitted',excluded.includes(i+2)))
  preview.hidden=!excluded.length
  if(preview.hidden)return
  const kept=readings.filter((_,i)=>!excluded.includes(i+2))
  const results=['A','B'].map((name,col)=>{
   const fit=fitRun(kept.map(([i,z])=>z-predictions.get(i)[col]),c,e)
   return name+(fit.interval?' fits at offsets '+fit.interval.join(' to '):' does not fit')
  })
  outcome.textContent='Preview without lines '+excluded.join(', ')+' · '+results.join(' · ')+'. Full log results below.'
  restore.focus()
 }
 restore.onclick=()=>showSubset([])
 for(const [column,name] of ['A','B'].entries()){
  const residuals=readings.map(([i,z])=>z-predictions.get(i)[column])
  const fit=fitRun(residuals,c,e)
  if(canonicalRecord(fit)!==canonicalRecord(result[name]))throw Error()
  const card=add(box,'div','')
  card.dataset.logModel=name
  add(card,'strong','Model '+name+(fit.interval?' fits':' does not fit'))
  if(fit.interval)add(card,'p','Allowed offsets · '+fit.interval[0]+' to '+fit.interval[1])
  else{
   add(card,'p',fit.conflict.length===1?'One reading rules out this model.':'Each reading fits alone. These two require incompatible offsets.')
   for(const j of fit.conflict){
    const button=add(card,'button','Line '+(j+2)+' · required offset '+(residuals[j]-e)+' to '+(residuals[j]+e))
    button.dataset.locate=String(j+2)
    button.onclick=()=>{
     rows.forEach((row,k)=>row.toggleAttribute('data-selected',k===j))
     rows[j].focus()
     raw.open=true
     detail.textContent='Line '+(j+2)+' · '+lines[j+1]
    }
   }
  }
  add(card,'p','Minimum separate error limit · '+fit.minimum)
  if(item.sensitivity){
   const check=runSensitivity(residuals,c,e)
   const {windows,...saved}=item.sensitivity[name]
   if(canonicalRecord(check)!==canonicalRecord(saved))throw Error()
   const section=add(card,'details','')
   section.dataset.sensitivity=name
   add(section,'summary','Fewest lines to leave out · '+check.minimum)
   if(!check.minimum)add(section,'p','All readings fit together.')
   else if(check.minimum===rows.length)add(section,'p','No individual reading fits. Leaving out every line would leave no evidence.')
   else{
    add(section,'p','Every smallest omission is listed with one possible offset for '+name+'. Preview the same omission for both models. This leaves the file intact and does not identify a faulty reading.')
    for(const {lines,offset} of check.options){
     const button=add(section,'button','Preview without '+(lines.length===1?'line ':'lines ')+lines.join(', ')+' · '+name+' offset '+offset)
     button.onclick=()=>showSubset(lines)
    }
   }
  }
 }
 const detail=add(raw,'p','')
 detail.setAttribute('role','status')
 add(box,'small','The limits are assumptions from the file. The checks cannot establish whether the recorded values or instrument limits are accurate.')
 const proof=add(box,'details','')
 add(proof,'summary','Inspect transcription and fit proofs')
 add(proof,'p','Lean decodes the text, including repeated labels, in file order. The browser compares the unsigned record. Use check-run PROJECT --compile to replay the attached log.')
 for(const claim of [...claims].sort((a,b)=>Number(b.name==='transcription')-Number(a.name==='transcription'))){
  add(proof,'strong',claim.name)
  add(proof,'pre',claim.type)
  add(proof,'small','Reported axioms · '+(claim.axioms.join(', ')||'none'))
 }
 const full=add(proof,'details','')
 add(full,'summary','Full Lean source')
 add(full,'pre',source)
 add(full,'small','SHA-256 · '+sha256)
}

export async function inputGrid(host,record,book,claim,books,terms,replayRow,answers=[],measurement,recorded){
 const {digest:stamp,...data}=record
 const {index:id,plan,conditions,results,size,conclusion}=data
 if(!books[book].claims.concat(books[book].passages)[claim].ids.includes(id))return
 const term=terms[id]
 const {report,row}=await replayRow(id,term)
 const inputs=row.inputs.filter(x=>x.proposition)
 if(plan.target!==term.name||results.length!==size||size!==plan.axes.reduce((n,a)=>n*a.choices.length,1)||
    await digest(data.source)!==data.sha256||await digest(canonicalRecord([report.lean,data]))!==stamp||
    inputs.length!==conditions.length||conditions.some((c,i)=>c.name!==inputs[i].name||
    c.route!==inputs[i].route||c.domain!==inputs[i].display))throw Error()
 const panel=document.createElement('details')
 panel.dataset.inputGrid=''
 add(panel,'summary','Try your own case · '+size+' checked combinations')
 if(recorded)await recordedPanel(panel,recorded,measurement)
 add(panel,'p','Choose the inputs and predict which assumptions hold. Then reveal the result for this combination.')
 const form=add(panel,'form','')
 const controls=plan.axes.map(axis=>{
  const label=add(form,'label',axis.label)
  const field=add(label,'select','')
  for(const choice of axis.choices)field.add(new Option(choice.label))
  return field
 })
 add(form,'button','Check this case').type='submit'
 const status=add(panel,'p','')
 status.setAttribute('role','status')
 const body=add(panel,'div','')
 function position(){
  return controls.reduce((n,x)=>n*x.options.length+x.selectedIndex,0)
 }
 function selection(n){
  const indices=[]
  for(let i=controls.length-1;i>=0;i--){
   const count=controls[i].options.length
   indices[i]=n%count
   n=Math.floor(n/count)
  }
  return indices
 }
 function show(note=''){
  refreshPartial()
  const n=position()
  const {cells,axioms,name}=results[n]
  const failed=conditions.filter((c,i)=>!cells[i].holds)
  const holds=cells.at(-1).holds
  status.textContent=note+(!failed.length?'All assumptions hold. The conclusion follows.':
   holds?'The conclusion still holds here, even though the assumptions are incomplete.':
   failed.length===1?'Counterexample. Only '+failed[0].name+' fails and the conclusion is false.':
    'The conclusion is false, but '+failed.length+' assumptions fail together. This does not isolate one assumption.')
  body.replaceChildren()
  body.dataset.point=String(n)
  for(const [j,c] of cells.entries()){
   const p=add(body,'p','')
   const route=conditions[j]?.route??conclusion
   add(p,'strong',(j===conditions.length?'Conclusion · ':'')+(c.holds?'Yes':'No')+' · ')
   p.append(plan.questions[j]+' ')
   add(p,'a',conditions[j]?.name??'Result').href='#'+new URLSearchParams({book,claim,id,mode:'lean',view:'tree',route})
  }
  const exact=add(body,'details','')
  add(exact,'summary','Inspect this Lean certificate')
  add(exact,'small',name+' · Reported axioms · '+(axioms.join(', ')||'none'))
  for(const cell of cells)add(exact,'pre',cell.proposition+' ↔ '+(cell.holds?'True':'False'))
  const check=add(exact,'details','')
  add(check,'summary','Full Lean source')
  add(check,'pre',data.source)
 }
 form.onchange=()=>{
  status.textContent='Inputs changed. Check this case to reveal the new result.'
  body.replaceChildren()
  delete body.dataset.point
 }
 form.onsubmit=event=>{event.preventDefault();show()}
 const search=add(panel,'details','')
 add(search,'summary','Find a counterexample for one assumption')
 add(search,'p','Change as few selected inputs as possible. Counts cover only the available combinations.')
 for(const [j,c] of conditions.entries()){
  const matches=[]
  for(const [n,{cells}] of results.entries()){
   if(!cells.at(-1).holds&&conditions.every((_,i)=>cells[i].holds===(j!==i)))matches.push(n)
  }
  const button=add(search,'button',c.name+' · '+matches.length)
  button.disabled=!matches.length
  button.onclick=()=>{
   let best,minimum=Infinity
   for(const n of matches){
    const indices=selection(n)
    const changes=controls.filter((field,i)=>field.selectedIndex!==indices[i]).length
    if(changes<minimum){best=indices;minimum=changes}
   }
   const changed=[]
   controls.forEach((field,i)=>{
    if(field.selectedIndex!==best[i])changed.push(plan.axes[i].label)
    field.selectedIndex=best[i]
   })
   show(changed.length?'Changed '+changed.join(', ')+'. ':'')
   status.tabIndex=-1
   status.focus()
  }
 }
 const keys=new Set()
 for(const {digest:hash,...item} of answers){
  const key=canonicalRecord(item.selection)
  if(keys.has(key)||item.selection.grid!==stamp||await digest(canonicalRecord(item))!==hash||
    await digest(item.source)!==item.sha256||!item.source.startsWith(data.source))throw Error()
  keys.add(key)
 }
 if(measurement)await measurementPanel(panel,measurement,answers)
 const refreshPartial=missingInputs(panel,data,stamp,controls,selection,book,claim,answers)
 add(panel,'small','Unsigned Lean compilation record. The browser retrieves the checked row. The questions and labels are editorial.')
 host.before(panel)
}

// Compare opposite outcomes by the inputs on which their rows differ.
// Only varying axes enter bit masks. The grid holds at most 256 combinations.
export function resolveGrid(data,points,known,required){
 const yes=[],no=[]
 const varying=known.flatMap((v,i)=>v===null&&data.plan.axes[i].choices.length>1?[i]:[])
 data.results.forEach(({cells},n)=>{
  if(known.every((k,i)=>k===null||k===points[n][i])&&required.every(j=>cells[j].holds))
   (cells.at(-1).holds?yes:no).push(n)
 })
 const minimum=[]
 if(!yes.length&&!no.length)return {yes,no,minimum}
 const differences=new Set()
 for(const a of yes)for(const b of no){
  let bits=0
  varying.forEach((i,j)=>{if(points[a][i]!==points[b][i])bits|=1<<j})
  differences.add(bits)
 }
 for(let mask=0;mask<2**varying.length;mask++){
  if(![...differences].every(d=>d&mask))continue
  const cols=varying.filter((_,j)=>mask&(1<<j))
  if(minimum.length&&cols.length<minimum[0].length)minimum.length=0
  if(!minimum.length||cols.length===minimum[0].length)minimum.push(cols)
 }
 return {yes,no,minimum}
}

// Fixed values precede required hypotheses. A conflict meets every row's list of failed checks.
function gridCore(data,points,known,required,answer){
 const missed=points.map((point,n)=>{
  const facts=known.flatMap((k,i)=>k===null?[]:[point[i]===k])
  for(const j of required)facts.push(data.results[n].cells[j].holds)
  return facts.flatMap((holds,i)=>holds?[]:[i])
 })
 const rows=points.map((_,n)=>n).filter(n=>data.results[n].cells.at(-1).holds!==answer)
 const distance=Math.min(...rows.map(n=>missed[n].length))
 if(!distance)return null
 let core=Array.from({length:known.filter(k=>k!==null).length+required.length},(_,i)=>i)
 for(const i of core){
  const trial=core.filter(j=>j!==i)
  if(rows.every(n=>trial.some(j=>missed[n].includes(j))))core=trial
 }
 const witnesses=core.map(i=>rows.find(n=>core.every(j=>i===j||!missed[n].includes(j))))
 if(answer!==undefined)return {core,witnesses}
 const nearest=missed.flatMap((release,row)=>release.length===distance?[{row,release}]:[])
 return {core,witnesses,nearest}
}

export function gridConflict(data,points,known,required){
 return gridCore(data,points,known,required)
}

export function gridSupport(data,points,known,required,result){
 if(Boolean(result.yes.length)===Boolean(result.no.length))return null
 return gridCore(data,points,known,required,Boolean(result.yes.length))
}

export function gridOutside(data,known,required,result){
 return (data.probes||[]).flatMap(({cells},i)=>{
  const {values}=data.plan.probes[i]
  return !result[cells.at(-1).holds?'yes':'no'].length &&
   known.every((k,j)=>k===null||values[j]===k) &&
   required.every(j=>cells[j].holds)?[i]:[]
 })
}

function showCase(detail,data,values,row){
 values.forEach((value,k)=>{
  const axis=data.plan.axes[k]
  const choice=typeof value==='number'?axis.choices[value]:value
  add(detail,'div',axis.label+' · '+choice.label)
  if(choice.lean!==choice.label)add(detail,'pre',choice.lean)
 })
 for(const cell of row.cells)add(detail,'pre','('+cell.proposition+') ↔ '+(cell.holds?'True':'False'))
}

function explainCore(body,data,points,{core,witnesses},facts,conflict){
 const section=add(body,'div','')
 section.dataset[conflict?'conflict':'support']=''
 add(section,'strong',conflict?'One conflicting set':'Why all matching cases agree')
 add(section,'p',conflict?
  'No listed case satisfies these checks together. Expand each check to see a case satisfying the others in this set. Checks outside the set may still fail.':
  core.length?'These checks alone suffice in this menu. Expand each to see the opposite outcome with the other checks in this set. Checks outside this set may fail.':
  'Every listed case agrees even without your checks.')
 core.forEach((i,j)=>{
  const detail=add(section,'details','')
  const n=witnesses[j]
  detail.dataset[conflict?'witness':'without']=String(n)
  add(detail,'summary',facts[i].label)
  add(detail,'p','Without this check · '+data.results[n].name)
  showCase(detail,data,points[n],data.results[n])
 })
 return section
}

function conflictPanel(body,data,points,diagnosis,facts,preview){
 const {nearest}=diagnosis
 const section=explainCore(body,data,points,diagnosis,facts,true)
 add(section,'strong','Smallest changes to the full selection')
 add(section,'p','Each option leaves the listed checks open. No original data change. A conflict in this menu does not identify a faulty measurement.')
 const groups=new Map()
 for(const {row,release} of nearest){
  const key=release.join(',')
  if(!groups.has(key))groups.set(key,{release,yes:0,no:0})
  groups.get(key)[data.results[row].cells.at(-1).holds?'yes':'no']++
 }
 add(section,'p',data.plan.questions.at(-1))
 for(const [key,{release,yes,no}] of groups){
  const entry=add(section,'div','')
  const button=add(entry,'button','Leave open · '+release.map(i=>facts[i].label).join(' + '))
  button.dataset.release=key
  add(entry,'span','Yes · '+yes+'   No · '+no)
  button.onclick=()=>preview(release)
 }
}

export function generalRule(data,required,result,outside){
 const omitted=data.conditions.flatMap((_,i)=>required.includes(i)?[]:[i])
 const witness=result.no.length?data.results[result.no[0]].name:
  (outside.map(i=>data.probes[i]).find(r=>!r.cells.at(-1).holds)?.name??null)
 return {status:witness?'refuted':omitted.length?'open':'inherited',omitted,witness}
}

function missingInputs(panel,data,stamp,controls,selection,book,claim,answers){
 const {plan,conditions,results}=data
 const points=results.map((_,n)=>selection(n))
 const section=add(panel,'details','')
 section.dataset.partial=''
 add(section,'summary','What if some inputs are unknown?'+(answers.length?' · '+answers.length+' worked answers':''))
 const shortcuts=answers.map(({title,selection})=>{
  const button=add(add(section,'div',''),'button',title)
  button.dataset.loadAnswer=''
  button.onclick=()=>{
   fixed.forEach(([box],i)=>{
    box.checked=selection.known[i]!==null
    controls[i].selectedIndex=selection.known[i]??0
   })
   filters.forEach((box,i)=>box.checked=selection.required.includes(i))
   restore.hidden=true
   controls[0].dispatchEvent(new Event('change',{bubbles:true}))
   general.open=true
   general.querySelector('summary').focus()
  }
  return button
 })
 add(section,'p','Select the inputs you know. Unchecked inputs range over every option in this menu.')
 function check(group){
  const label=add(group,'label','')
  const box=add(label,'input','')
  box.type='checkbox'
  return [box,add(label,'span','')]
 }
 const values=add(section,'fieldset','')
 add(values,'legend','Keep these selected values')
 const fixed=controls.map(()=>check(values))
 const premises=add(section,'fieldset','')
 add(premises,'legend','Require these assumptions')
 const filters=conditions.map((c,i)=>{
  const [box,text]=check(premises)
  text.textContent=plan.questions[i]+' ('+c.name+')'
  return box
 })
 const status=add(section,'p','')
 status.setAttribute('role','status')
 const body=add(section,'div','')
 const general=add(section,'details','')
 general.dataset.rule=''
 body.before(general)
 const restore=add(add(section,'div',''),'button','Restore conflicting selection')
 restore.hidden=true
 const save=add(section,'button','Save selection and result')
 add(section,'small','The browser compares archived Lean results. Counts apply only to this menu. Use proof-atlas resolve-grid PROJECT selection.json --compile for a fresh Lean check.')
 function refresh(){
  if(!section.open)return
  const known=fixed.map(([box,text],i)=>{
   const j=controls[i].selectedIndex
   text.textContent=plan.axes[i].label+' · '+plan.axes[i].choices[j].label
   return box.checked?j:null
  })
  const required=filters.flatMap((field,i)=>field.checked?[i]:[])
  const result=resolveGrid(data,points,known,required)
  const {yes,no,minimum}=result
  const total=yes.length+no.length
  const diagnosis=total?null:gridConflict(data,points,known,required)
  const support=gridSupport(data,points,known,required,result)
  const outside=gridOutside(data,known,required,result)
  const rule=generalRule(data,required,result,outside)
  general.replaceChildren()
  const key=canonicalRecord({grid:stamp,known,required})
  const answer=answers.find(a=>canonicalRecord(a.selection)===key)
  shortcuts.forEach((button,j)=>button.setAttribute('aria-pressed',String(answers[j]===answer)))
  general.dataset.rule=answer?.status??rule.status
  const heading={refuted:'A counterexample rules it out',open:'The general claim remains open',inherited:'The original theorem applies'}
  add(general,'summary','Beyond this menu · '+(answer?.status==='proved'?'An additional proof is attached':heading[rule.status]))
  if(answer){
   const note=add(general,'div','')
   note.dataset.answer=answer.digest
   add(note,'strong',answer.title)
   add(note,'p',answer.explanation)
   add(note,'small','Editorial explanation · Unsigned Lean record')
   const proof=add(note,'details','')
   add(proof,'summary',answer.status==='refuted'?'Inspect the refuted claim and its counterexample':'Inspect the statement and proof')
   add(proof,'pre',answer.statement)
   add(proof,'pre',answer.source.slice(answer.source.indexOf('theorem atlasAnswer :')))
   add(proof,'small','Reported axioms · '+(answer.axioms.join(', ')||'none'))
   const full=add(proof,'details','')
   add(full,'summary','Full Lean source')
   add(full,'pre',answer.source)
   add(full,'small','SHA-256 · '+answer.sha256)
  }
  add(general,'p','Keep the fixed values. Let each unknown input range over its whole Lean type.')
  plan.axes.forEach((axis,i)=>{
   const k=known[i]
   add(general,'div',axis.label+' · '+(k===null?'any '+axis.parameter:axis.choices[k].lean))
  })
  const link=route=>'#'+new URLSearchParams({book,claim,id:data.index,mode:'lean',view:'tree',route})
  conditions.forEach((c,i)=>{
   const line=add(general,'p',required.includes(i)?'Assume · ':'Omit · ')
   add(line,'a',plan.questions[i]).href=link(c.route)
  })
  add(general,'a','Must this follow? '+plan.questions.at(-1)).href=link(data.conclusion)
  if(rule.witness){
   const row=[...results,...(data.probes||[])].find(r=>r.name===rule.witness)
   add(general,'p',row.name+' satisfies every retained assumption and falsifies the conclusion.')
   const n=results.indexOf(row)
   showCase(general,data,n<0?plan.probes[data.probes.indexOf(row)].values:points[n],row)
  }else if(rule.status==='inherited'){
   add(general,'p','All original assumptions are retained. The implication holds even if no inputs satisfy those assumptions. Existence is a separate question.')
  }else if(!answer){
   add(general,'p','No listed case refutes this implication. A separate proof may establish it without the omitted assumptions.')
  }
  add(general,'small',answer?'To verify this trusted archive, save the selection and run proof-atlas resolve-grid PROJECT selection.json --compile --replay-answer.':'Save the selection and run resolve-grid with --compile to generate the exact universal statement in Lean.')
  status.textContent=!total?'No combination matches. Check the known values and assumptions.':
   total+(total===1?' combination matches. ':' combinations match. ')+(yes.length&&no.length?'Both outcomes remain possible.':
    yes.length?'The conclusion holds in every match.':'The conclusion fails in every match.')
  body.replaceChildren()
  body.dataset.outcome=!total?'inconsistent':yes.length&&no.length?'mixed':yes.length?'true':'false'
  save.onclick=()=>{
   const request={grid:stamp,known,required,result,rule}
   if(answer)request.answer=answer.digest
   if(diagnosis)request.diagnosis=diagnosis
   if(support)request.support=support
   if(outside.length)request.outside=outside
   const file=document.createElement('a')
   file.download='selection.json'
   file.href=URL.createObjectURL(new Blob([JSON.stringify(request,null,2)],{type:'application/json'}))
   file.click()
   setTimeout(()=>URL.revokeObjectURL(file.href),1000)
  }
  if(outside.length){
   const extra=add(body,'div','')
   extra.dataset.outside=''
   add(extra,'strong',total?'A case outside the menu reverses the answer':'An additional case satisfies these checks')
   add(extra,'p','These examples satisfy your full selection. They are excluded from the menu counts.')
   for(const i of outside){
    const detail=add(extra,'details','')
    detail.dataset.probe=String(i)
    const probe=plan.probes[i]
    add(detail,'summary',probe.explanation)
    add(detail,'p',data.probes[i].name)
    showCase(detail,data,probe.values,data.probes[i])
   }
  }
  const facts=fixed.flatMap(([box,text])=>box.checked?[{box,label:text.textContent}]:[])
  for(const i of required)facts.push({box:filters[i],label:conditions[i].name+' · '+conditions[i].domain})
  if(support)explainCore(body,data,points,support,facts,false)
  if(!total){
   conflictPanel(body,data,points,diagnosis,facts,release=>{
    const snapshot=controls.map(field=>field.selectedIndex)
    for(const i of release)facts[i].box.checked=false
    restore.hidden=false
    restore.onclick=()=>{
     controls.forEach((field,i)=>field.selectedIndex=snapshot[i])
     fixed.forEach(([box],i)=>box.checked=known[i]!==null)
     filters.forEach((box,i)=>box.checked=required.includes(i))
     restore.hidden=true
     refresh()
     status.focus()
    }
    refresh()
    status.tabIndex=-1
    status.focus()
   })
   return
  }
  add(body,'strong',plan.questions.at(-1))
  add(body,'p','Yes · '+yes.length+'    No · '+no.length)
  if(yes.length&&no.length){
   add(body,'p','Smallest sets of additional inputs that would settle the answer in every match')
   const sets=add(body,'ul','')
   for(const cols of minimum)add(sets,'li',cols.map(i=>plan.axes[i].label).join(' + '))
   add(body,'small','Each set separates every yes case from every no case. One input means one selector.')
  }
  for(const rows of [yes,no]){
   if(!rows.length)continue
   const examples=add(body,'details','')
   add(examples,'summary',(rows===yes?'Yes':'No')+' · inspect '+rows.length+(rows.length===1?' matching case':' matching cases'))
   const choice=add(examples,'div','')
   const details=add(examples,'div','')
   function showCase(n){
    details.replaceChildren()
    const {cells,name}=results[n]
    add(details,'strong',name)
    points[n].forEach((v,i)=>add(details,'div',plan.axes[i].label+' · '+plan.axes[i].choices[v].label))
    const failed=conditions.filter((_,i)=>!cells[i].holds)
    add(details,'p',failed.length?'Failed assumptions · '+failed.map(c=>c.name).join(', '):'All assumptions hold.')
    for(const cell of cells)add(details,'pre','('+cell.proposition+') ↔ '+(cell.holds?'True':'False'))
    for(const button of choice.children)button.setAttribute('aria-pressed',String(button.dataset.row===String(n)))
   }
   for(const n of rows){
    const button=add(choice,'button',String(n))
    button.dataset.row=String(n)
    button.onclick=()=>showCase(n)
   }
   showCase(rows[0])
  }
 }
 section.ontoggle=refresh
 section.onchange=refresh
 for(const field of controls)field.addEventListener('change',refresh)
 return refresh
}
