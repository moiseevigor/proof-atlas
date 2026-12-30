import {pairedReader,leanMarkup,continuous,compareArticle,checkedFragment,searchable,indexPassage} from './continuous.js'
import {argumentMap,mathematicalOutline} from './argument-map.js'
import {figurePanel} from './figure.js'
import {coverageReport,forClaim} from './correspondence.js'
import {judgments} from "./judgments.js"
import {citations} from './citation-links.js'
import {attachRounding} from './rounding.js'
import {attachDetections} from './detections.js'
import {attachSubsets} from './subsets.js'
import {attachChange} from './possible-change.js'
import {reviewPremise} from './premise-reviews.js'
import {config,story,tour,steps,notes as remarks} from './config.js'
import {callInputs,sharedPanel} from './call-inputs.js'
import {showAxioms,axiomsOf} from './axioms.js'
import {inputGrid,counterexamples,alternativeProof,guidedPassages,articleHypotheses,evidenceView,workedSteps,applicationNotes} from './article-evidence.js'
import {passageReviews} from './passage-reviews.js'
import {inputPanel,readerInputs,pairedInputs} from './inputs.js'
import {binderUses} from './locate.js'
import {checkedSource} from './editions.js'
import {attachReversal} from './reversal.js'
import {attachRates,traceButton} from './rate-trace.js'
import {attachRecords} from './record-links.js'
import {storage,reviewsAvailable,reviewPlan,reviewSupport,readReviews,linkNotes,judgment,saveReview,statuses} from './manuscript-reviews.js'
import {reviewIndex} from './position-reviews.js'
import {readingPath,rememberCitation,restoreCitation,strategy,useInCaller} from './reading-path.js'
import {digest,clauses,clauseText,cutStep,matchesEdition} from './clauses.js'
import {candidateLines,pickCandidate,resolveFormula,sourceLocation,sourceLocationFor,annotateClaim,level,labels} from './coverage.js'
import {explorer,relations} from './explorer.js'
import {factsOf} from './facts.js'
import {finder,kernelStep,explanationList} from './finder.js'
import {preview} from './proof-flow.js'
import {escape as e,fetchTerm,follow,ports} from './term.js'
// A project may bring guides written for its own manuscripts. They load beside its data, so nothing waits in line.
let indexPromise
async function loadIndex(file){
 const hash=document.querySelector('script[data-index-hash]')?.dataset.indexHash
 if(!hash)return fetch(file).then(r=>r.text())
 indexPromise??=fetch('read/index.json.gz').then(async data=>{
  const raw=await new Response(data.body.pipeThrough(new DecompressionStream('gzip'))).text()
  if(await digest(raw)!==hash)throw Error('Reader index mismatch')
  return JSON.parse(raw)
 })
 return (await indexPromise)[file]
}
const [guides,rawBooks,rawIndex]=await Promise.all([import(config.guides?'./guides.js':'./no-guides.js'),loadIndex('books.json'),loadIndex('atlas.json')])
const {clauseScope,rankGuide,rankStep,rankNote,kernelGuide,rotationGuide,rotationNote,stepTargets,stepGuides,stepLocation,proofSteps,stepGuide,
 stepContext,restoreStep,marginGuide,marginContext,guideSearch,attachInversionReviews,inversionPositions,inversionLocation,reviewInversionUse,
 clockGuide,clockNote,clockPosition,windingGuide,windingPosition,windingNote,incidenceGuide,premise,premisePositions,explainPremise,incidenceLocation,
 guideLinks,showLinks,branches,branchButton,extrema,extremaButton,foldSign,foldBranchLabel,slopeGuide,slopeNote,slopePosition,foldGuide,roots,
 rootButton,continuity,continuityButton,crossingClauses,crossingUse,crossingStep,attachCrossing,crossingContext,cutConverse}=guides
const $=id=>document.getElementById(id)
const books=JSON.parse(rawBooks)
const terms=JSON.parse(rawIndex)
const initialRoute=Object.fromEntries(new URLSearchParams(location.hash.slice(1)))
// Preserve specialized kernel and review deep links.
if(!document.querySelector('script[data-study]')&&!initialRoute.route&&!initialRoute.explore&&!initialRoute.fact&&!initialRoute.classic&&!initialRoute.review&&
   !initialRoute.figure&&books[+initialRoute.book||0]?.claims.length&&
   !(+initialRoute.claim>=books[+initialRoute.book||0].claims.length)){
 await pairedReader(books,terms,config,initialRoute,()=>factsOf(books,terms,relations(books,terms)))
}else{
const indexDigest=digest(rawIndex)
const citation=citations(books,terms,digest(rawBooks),indexDigest)
let currentFragment
const axiomPanel='<details class="axioms"><summary>Checking archived axioms…</summary></details>'
let replay
async function readReplay(tag){
 const source=tag?tag.dataset:config.replayEvidence
 const raw=tag?tag.textContent:source.report
 if(source.index!==await indexDigest||source.sha256!==await digest(raw))throw Error()
 return JSON.parse(raw)
}
async function readingGuide(){
 const evidence=config.replayEvidence
 if(!evidence||!('guide' in evidence||'guide_sha256' in evidence))return {entries:[]}
 if(typeof evidence.guide!=='string'||await digest(evidence.guide)!==evidence.guide_sha256)throw Error()
 const guide=JSON.parse(evidence.guide)
 if(guide.report!==evidence.sha256||!Array.isArray(guide.entries))throw Error()
 return guide
}
async function showWorkedSteps(host,book,claim){
 try{
  const guide=await readingGuide()
  if(guide.grid)await inputGrid(host,guide.grid,book,claim,books,terms,replayRow,guide.answers,guide.measurement,guide.recorded)
  if(guide.counterexamples)await counterexamples(host,guide.counterexamples,book,claim,books,terms,replayRow)
  if(guide.alternative)await alternativeProof(host,guide.alternative,book,claim,books,terms,replayRow)
  if(guide.entries.length)guidedPassages(host,guide,book,claim,books,terms,replayRow,
   args=>reviewPremise({books,terms,modal,replayRow,...args}))
  if(guide.applications)host.before(await applicationNotes(guide.applications,book,claim,books,terms,{checkedCall,calledInputs}))
  if(guide.steps)host.before(await workedSteps(guide,book,claim,books,terms,replayRow))
 }catch{
  const note=document.createElement('p')
  note.setAttribute('role','alert')
  note.textContent='Reading guide unavailable. Check the guide, report and archived proof.'
  host.before(note)
 }
}
async function readingNotes(id,book,claim){
 const guide=await readingGuide()
 const entry=books[book],statement=entry.claims.concat(entry.passages)[claim]
 if(!statement?.ids.includes(id))return []
 const notes=guide.entries.filter(n=>n.article===entry.file&&n.statement===statement.id&&n.declaration===terms[id].name)
 if(new Set(notes.map(n=>n.route)).size!==notes.length)throw Error()
 return notes
}
function inputRoles(rows,z,sha,id,notes,omissions=[],returned=null){
 const interactive=!!z
 let pairs
 const panel=document.createElement('details')
 panel.className='axioms inputRoles'
 const hypotheses=rows.filter(r=>r.proposition&&!r.instance)
 const missing=hypotheses.filter(r=>!r.premises.length)
 const add=(parent,tag,text)=>{
  const el=document.createElement(tag)
  el.textContent=text
  parent.append(el)
  return el
 }
 let extra=omissions.length?' · Individual omissions checked · '+omissions.length:''
 if(returned)extra+=' · Returned rule checked'
 add(panel,'summary','Reported inputs · '+hypotheses.length+' non-instance hypotheses · '+missing.length+' without passage links'+extra)
 add(panel,'p','Unsigned Lean report. Only universal inputs along the statement and its conjunctions are listed. A link identifies a proposed source. Its adequacy requires review.')
 if(returned){
  if(interactive){
   const {rows:matched,unmatched}=pairedInputs(z,'')
   const last=matched.at(-1)
   if(returned.statement!==(last?last.statement+'/body':'type')||
      returned.proof!==(last?last.proof+'/body':'value')||
      JSON.stringify(returned.domains)!==JSON.stringify(unmatched.map(r=>r.path)))throw Error()
  }
  const detail=add(panel,'details','')
  detail.dataset.returned='true'
  add(detail,'summary','What does the proof still accept?')
  add(detail,'p','The unsigned replay reports that Lean matched the two types by definitional equality. It then supplied symbolic inputs in order. This checks how the rule can be applied. It gives no count of local references in the original proof.')
  for(const [label,text,path] of [['Required by the statement',returned.required,returned.statement],['Inferred from the proof',returned.inferred,returned.proof]]){
   add(detail,'strong',label)
   add(detail,'p',text)
   if(interactive)add(detail,'button',path.startsWith('type')?'Inspect statement →':'Inspect proof →').dataset.route=path
  }
  add(detail,'strong','Inputs supplied during replay')
  for(const [i,path] of returned.domains.entries()){
   const input=rows.find(r=>r.route===path)
   if(!input)throw Error()
   const p=add(detail,'p',String(i+1)+' · ')
   add(p,'code',input.display)
   if(interactive)add(p,'button','Inspect input →').dataset.route=path
  }
  add(detail,'strong','Conclusion under these assumptions')
  add(detail,'p',returned.conclusion)
 }
 if(notes===null)add(panel,'p','Reading guide unavailable. Check the guide and report editions.')
 const groups=[
  ['Hypotheses',hypotheses],
  ['Parameters',rows.filter(r=>!r.proposition&&!r.instance)],
  ['Typeclass instances',rows.filter(r=>r.instance)]
 ]
 for(const [label,items] of groups){
  if(!items.length)continue
  add(panel,'strong',label)
  for(const item of items){
   const branch=Array.from(item.branch,c=>c==='L'?'left':'right').join(' → ')
   const name=item.name.includes('._@.')||item.instance?'':item.name+' · '
   const prefix=item.instance&&item.proposition?'Law · ':''
   const p=add(panel,'p',branch?'Conjunct '+branch+' · ':'')
   add(p,'code',prefix+name+item.display)
   if(interactive)add(p,'button','Inspect type →').dataset.route=item.route
   if(interactive&&item.proposition&&!item.instance){
    const note=notes?.find(n=>n.route===item.route)
    if(note)add(p,'button','Read guide').onclick=event=>{
     event.stopPropagation()
     reviewPremise({books,terms,modal,replayRow,book:s.book,claim:s.claim,id,route:item.route,note})
    }
    add(p,'button','Review hypothesis').onclick=event=>{
     event.stopPropagation()
     reviewPremise({books,terms,modal,replayRow,book:s.book,claim:s.claim,id,route:item.route})
    }
   }
   const test=omissions.find(o=>o.route===item.route)
   if(test){
    const detail=add(panel,'details','')
    detail.dataset.omission=item.route
    add(detail,'summary','Can the proof go through without '+(name?item.name:'this hypothesis')+'?')
    add(detail,'p','Yes, for this formal result. The unsigned report says the Lean kernel accepted the same proof with this input removed. All other assumptions were retained.')
    add(detail,'strong','Original statement')
    add(detail,'p',test.original)
    add(detail,'strong','Without this hypothesis')
    add(detail,'p',test.without)
    add(detail,'p','The article may still need the assumption to justify its model or another step. The archived theorem is unchanged.')
    if(interactive)add(detail,'button','Original proof binder →').dataset.route=test.binder
   }
   if(item.locals?.length){
    const details=add(panel,'details','')
    add(details,'summary','Local definitions in scope · '+item.locals.length)
    for(const local of item.locals){
     const definition=add(details,'p','')
     add(definition,'code',local.name+' := '+local.display)
     if(interactive)add(definition,'button','Inspect definition →').dataset.route=local.route
    }
   }
   if(interactive&&item.proposition&&!item.instance&&!item.branch){
    const trace=add(p,'button','Trace in proof')
    trace.onclick=event=>{
     event.stopPropagation()
     const result=document.createElement('span')
     result.setAttribute('role','status')
     trace.replaceWith(result)
     try{
      pairs??=readerInputs(z,sha).rows
      const pair=pairs.find(r=>r.statement+'/domain'===item.route)
      if(!pair){result.textContent=' No matching proof binder found.';return}
      const uses=binderUses(z,pair.proof)
      add(result,'button','Proof input →').dataset.route=pair.proof
      if(uses.total){
       add(result,'button','First of '+uses.total.toLocaleString('en-US')+' →').dataset.route=uses.at(1)
       result.append(' References include nested types. They do not prove necessity.')
      }else result.append(' No explicit reference. The theorem still assumes this input.')
      result.querySelector('button').focus()
     }catch{result.textContent=' Proof references unavailable.'}
    }
   }
   if(item.premises.length){
    p.append(document.createElement('br'),'Proposed source · ')
    for(const ref of item.premises){
     if(interactive)add(p,'button',ref.title).dataset.detour=ref.index
     else p.append(ref.title+' ')
    }
   }else if(item.proposition&&!item.instance)add(p,'span',' No direct passage link.')
  }
 }
 return panel
}
async function currentReport(){
  const tag=$('replayReport')
  if(!tag&&!config.replayEvidence)return null
  replay??=readReplay(tag)
  return replay
}
async function replayRow(id,t){
  const report=await currentReport()
  if(!report)return null
  const row=report.results[id]
  const source=report.mode==='source'
  if((!source&&report.mode!=='objects')||row.index!==id||row.name!==t.name||
     row.packet!==t.sha||(source?row.archived_object:row.object)!==t.hash)throw Error()
  return {report,row,source}
}
async function checkedCall(origin,call){
 const match=await replayRow(origin,terms[origin])
 if(!match?.report.call_checker_sha256)return null
 const found=match.row.call_types.filter(item=>item.route===call.head)
 if(!found.length)return null
 const [item]=found
 if(found.length!==1||item.origin!==origin||item.target!==call.id||
    item.arguments.length!==call.args.length)throw Error()
 for(const [i,pair] of item.arguments.entries()){
  if(pair.path!==call.args[i]||typeof pair.expected!=='string'||!pair.expected.trim()||
     typeof pair.actual!=='string'||!pair.actual.trim())throw Error()
 }
 return item.arguments
}
async function calledInputs(id){
 const match=await replayRow(id,terms[id])
 return match?.report.classifier_sha256?match.row.inputs:null
}
function helperLinks(panel,rows,z,book,claim,id,details){
 const fragment=document.createDocumentFragment()
 const add=(parent,tag,text)=>{
  const el=document.createElement(tag)
  el.textContent=text
  parent.append(el)
  return el
 }
 const groups=[[],[],[],[]]
 if(details){
  if(details.length!==rows.length)throw Error()
  add(fragment,'p','Lean reports the declaration type and module in the replay environment. Source lines match the selected name only. An internal name can still carry a useful result.')
 }else add(fragment,'p','Only theorem and axiom names in the scanned modules were compared. Matches can include generated declarations and unused terms. A name match alone cannot identify the defining module with certainty.')
 for(const [i,{name,route,candidates}] of rows.entries()){
  const {node}=follow(z,route)
  if(z.kind[node]!==4||z.payloads[node].name!==name||index.has(name))throw Error()
  const item=details?.[i]
  const entry=document.createElement('div')
  const label=route.startsWith('type')?'Statement':'Proof body'
  const owners=candidates.map(c=>c.kind+' in '+c.module).join(' or ')
  add(entry,'p',label+' · '+owners)
  if(item){
   const outside=!candidates.some(c=>c.module===item.module)
   if(outside!==Boolean(item.outside_scan)||outside&&item.source)throw Error()
   if(outside)add(entry,'p','The imported environment selected a supporting module outside the scan. Its object was not matched to the article. The original build may have selected a different module.')
   if(outside||candidates.length>1)add(entry,'p','Module in this replay · '+item.module)
   add(entry,'code',item.statement)
   if(item.source){
    const src=item.source
    add(entry,'p',src.file+' · L'+src.line)
    add(entry,'code',src.text)
   }
  }
  const link=add(add(entry,'p',''),'a',name+' ↗')
  link.dataset.helperRoute=route
  link.href='#'+new URLSearchParams({book,claim,id,mode:'lean',view:'tree',route})
  link.target='_blank'
  link.rel='noopener'
  groups[item?.outside_scan?3:item?.internal?2:item?.source?0:1].push(entry)
 }
 const titles=['Names located in source','Other names without a source match','Lean internal names','Module outside the scan']
 for(const [i,entries] of groups.entries()){
  if(!entries.length)continue
  if(!details){fragment.append(...entries);continue}
  const group=document.createElement('details')
  group.open=i===0||i===3
  group.dataset.helperGroup=String(i)
  add(group,'summary',titles[i]+' · '+entries.length)
  group.append(...entries)
  fragment.append(group)
 }
 panel.append(fragment)
}
async function expandAxiomRoutes(record,z){
 const deps=new Map()
 for(const {axioms,names} of record.groups)for(const name of names){
  if(deps.has(name)||!axioms.length)throw Error()
  deps.set(name,axioms)
 }
 const rows=[]
 for(const root of ['type','value']){
  const seen=new Set(),found=new Set()
  const queue=[[z[root],root]]
  for(const [node,route] of queue){
   if(seen.has(node))continue
   seen.add(node)
   const kind=z.kind[node]
   if(kind===4){
    const name=z.payloads[node].name
    if(deps.has(name)&&!found.has(name)){
     found.add(name)
     rows.push({name,route,axioms:deps.get(name)})
    }
   }
   z.children[node].forEach((child,i)=>queue.push([child,route+'/'+ports[kind][i]]))
  }
 }
 const paths=rows.map(({name,route,axioms})=>[name,route,axioms])
 if(await digest(JSON.stringify(paths))!==record.paths_sha256||new Set(rows.map(r=>r.name)).size!==deps.size)throw Error()
 return rows
}

async function axiomReferences(panel,row,z,book,claim,id){
 const archived=await axiomsOf(row.name,indexDigest)
 const union=new Set()
 const fragment=document.createDocumentFragment()
 const add=(parent,tag,text)=>{
  const el=document.createElement(tag)
  el.textContent=text
  parent.append(el)
  return el
 }
 const refs=await expandAxiomRoutes(row.axiom_routes,z)
 for(const item of refs){
  const {node}=follow(z,item.route)
  if(z.kind[node]!==4||z.payloads[node].name!==item.name||!item.axioms.length)throw Error()
  for(const name of item.axioms)union.add(name)
 }
 if(JSON.stringify([...union].sort())!==JSON.stringify([...archived].sort()))throw Error()
 if(!union.size){
  add(panel,'p','Lean reported no axiom dependencies in the statement or proof.')
  return
 }
 add(fragment,'p','Where do axioms enter? Each link visits one shortest occurrence of a referenced name. Proof terms also contain types. A dependency can be indirect and does not show that an axiom is necessary.')
 for(const axiom of [...union].sort()){
  const items=refs.filter(r=>r.axioms.includes(axiom))
  const group=add(fragment,'details','')
  group.dataset.axiom=axiom
  const statement=items.filter(r=>r.route.startsWith('type'))
  const proof=items.filter(r=>r.route.startsWith('value'))
  add(group,'summary',axiom+' · Statement '+statement.length+' · Proof '+proof.length)
  if(axiom==='sorryAx')add(group,'strong','Depends on an admitted step.')
  for(const [label,refs] of [['Statement',statement],['Proof term',proof]]){
   if(!refs.length)continue
   add(group,'p',label+' · '+refs.length+' names')
   for(const {name,route} of refs){
    const link=add(group,'a',name+' ↗')
    link.dataset.axiomRoute=route
    link.href='#'+new URLSearchParams({book,claim,id,mode:'lean',view:'tree',route})
    group.append(document.createElement('br'))
   }
  }
 }
 panel.append(fragment)
}

async function showReplay(host,id,t,z){
 const tag=$('replayReport')
 if(!tag&&!config.replayEvidence)return
 const panel=document.createElement('details')
 panel.className='axioms replay'
 const summary=document.createElement('summary')
 panel.append(summary)
 host.after(panel)
 try{
  const {book,claim}=s
  const {report,row,source}=await replayRow(id,t)
  summary.textContent='Unsigned replay report · '+(source?'Source recompiled':'Compiled object re-exported')
  const line=text=>{
   const p=document.createElement('p')
   p.textContent=text
   panel.append(p)
  }
  line(t.name+' · '+report.scope)
  if(source)line('Source selections checked · '+row.spans+'. Compiled object bytes '+(row.object_identical?'matched.':'differed despite matching expressions.'))
  line('This browser did not run Lean. The report cannot establish that the theorem expresses the article claim.')
  if(report.axiom_checker_sha256){
   await axiomReferences(panel,row,z??await fetchTerm(id,t),book,claim,id)
   summary.textContent+=' · Axiom references'
   line('Axiom checker SHA-256 · '+report.axiom_checker_sha256)
  }
  if(report.helper_scanner_sha256){
   const count=row.helpers.length
   if(count)summary.textContent+=' · Unindexed references · '+count
   line('Unindexed references in scanned modules · '+count)
   if(report.helper_details_sha256){
    if(!Array.isArray(row.helper_details))throw Error()
    const located=row.helper_details.filter(h=>h.source&&!h.internal).length
    if(located)summary.textContent+=' · Located in source · '+located
   }
   if(count)helperLinks(panel,row.helpers,z??await fetchTerm(id,t),book,claim,id,row.helper_details)
   if(report.helper_details_sha256)line('Helper details SHA-256 · '+report.helper_details_sha256)
   line('Helper scanner SHA-256 · '+report.helper_scanner_sha256)
  }
  if(report.result_checker_sha256)line('Returned type checker SHA-256 · '+report.result_checker_sha256)
  if(report.omission_checker_sha256)line('Omission checker SHA-256 · '+report.omission_checker_sha256)
  if(report.call_checker_sha256)line('Call type checker SHA-256 · '+report.call_checker_sha256)
  line(report.lean)
  line('Edition SHA-256 · '+report.manifest_sha256)
  line('Exporter SHA-256 · '+report.exporter_sha256)
  if(report.classifier_sha256){
   if(row.environment)line('Classification environment · '+row.environment+' · '+t.module)
   line('Input classifier SHA-256 · '+report.classifier_sha256)
   if(z){
    const targets=Object.keys(t.links.value).map(Number).filter(i=>
     report.results[i]?.inputs?.some(h=>h.proposition&&!h.instance&&!h.branch))
    if(targets.length>1)panel.after(sharedPanel(z,id,terms,locations,book,claim,targets,async i=>{
     const {row:record}=await replayRow(i,terms[i])
     return {packet:await fetchTerm(i,terms[i]),record}
    }))
   }
   if(row.inputs.length){
    const notes=await readingNotes(id,book,claim).catch(()=>null)
    panel.after(inputRoles(row.inputs,z,t.sha,id,notes,report.omission_checker_sha256?row.omissions:[],report.result_checker_sha256?row.returned:null))
   }
  }
 }catch{
  summary.textContent='Replay unavailable · report mismatch'
 }
}
const locations=terms.map(()=>[])
books.forEach((b,i)=>b.claims.concat(b.passages).forEach((x,j)=>x.ids.forEach(id=>locations[id].push([i,j]))))
const index=new Map(terms.map((t,i)=>[t.name,i]))
const preferred=config.preferred||[]
// Manuscripts are numbered only when there are several.
const part=i=>story.length>1?(['I','II','III'][i]??i+1)+' · ':''
let s,b,c,t,chapter,sequence=0,packet,readKey
let map,request,branch,landed,left='',facts
const graphLink=()=>window.bistro?.send
const openFact=id=>graphLink()('open',{kind:'node',id:'F:'+id})
const phone=matchMedia('(max-width:960px)')
function explore(level,book,claim,id,open=true){
 const x=books[book].claims.concat(books[book].passages)[claim]
 change({book,claim,id:id??x.ids.find(k=>terms[k].name.endsWith('.'+preferred[book]))??x.ids[0],explore:open?String(level):'',format:'read',view:s.view==='lean'?'lean':'read',route:'',focus:'claim'})
}
// Closing keeps the choice: the article opens on it and the evidence beside it.
function closeExplorer(){left=s.explore;change({explore:'',refs:'',fact:''})}
// A click in the tree chooses, in the small view and the large one alike. Answers whether the choice changed.
function pickNode(a){
 const open=s.explore!==''||phone.matches,was=location.hash
 if(a.fact)change({fact:a.fact,explore:s.explore||'2'})
 else if(a.level===0){if(open)explore(0,s.book,s.claim,s.id)}
 else explore(a.level,s.book,a.claim,a.term,open)
 if(location.hash===was)return false
 if(!open)left=String(a.level)
 return true
}
phone.onchange=()=>s&&showBranch()
function showBranch(){
 const on=s.mode==='geometry'&&s.explore!==''
 main.classList.toggle('exploring',on&&!phone.matches)
 $('expand').setAttribute('aria-pressed',String(on))
 $('expand').textContent=on?'Close':'Open larger'
 branch??=explorer($('branch'),{books,terms,story,go:explore,verdict,axioms:name=>axiomsOf(name,indexDigest),lean:id=>fetchTerm(id,terms[id]).then(z=>z.lean),close:closeExplorer,pick:id=>change({fact:id,explore:s.explore||'2'}),graph:config.factsInGraph&&graphLink()&&openFact,read:()=>{panel('article');land(true)}})
 branch.show({book:s.book,claim:s.claim,id:s.id,level:s.explore===''?2:+s.explore,facts:s.refs?facts:null,fact:s.fact},lit=>map?.light(on||phone.matches?lit:null,s.explore===''?2:+s.explore))
}
// Bring the article to the branch item that was chosen, and say where it landed.
function land(force){
 const level=s.explore||left
 force||=!!left;left=''
 if(level==='')return
 const key=[level,s.book,s.claim,s.id].join()
 if(key===landed&&!force)return
 landed=key
 const mark=level==='3'&&anchors(s.id)[0]
 const at=mark||$('reader').querySelector(level==='0'?'.question':'h1')
 if(!at)return
 // Scroll the article only: scrollIntoView would also move the page.
 const r=$('stream')
 if(mark)r.scrollTop+=mark.getBoundingClientRect().top-r.getBoundingClientRect().top-r.clientHeight/3
 else manuscript.jump()
 for(const old of r.querySelectorAll('.landed'))old.classList.remove('landed')
 void at.offsetWidth
 at.classList.add('landed')
}
async function updateGeometry(serial,all){
 if(s.mode!=='geometry'){
  map?.pause()
  showBranch()
  return
 }
 try{
  if(!map){
   const {pyramid}=await import('./graph.js')
   if(serial!==sequence)return
   map=pyramid($('graph'),pickNode,ev=>s.explore!==''&&branch.keys(ev))
   $('refs').hidden=!config.references
   $('refs').onclick=()=>change({refs:s.refs?'':'1',fact:'',explore:s.explore||'2'})
   $('expand').onclick=()=>s.explore===''?change({explore:'2'}):closeExplorer()
  }
  if(s.refs)facts??=await factsOf(books,terms,relations(books,terms))
  if(serial!==sequence)return
  map.facts=s.refs?facts.draw(s.book):null;map.fact=s.fact
  $('refs').classList.toggle('on',!!s.refs);$('refs').setAttribute('aria-pressed',String(!!s.refs));$('refKey').hidden=!s.refs
  map({...b,claims:all,label:story[s.book].question},b.passages.length?[...story[s.book].groups,[b.claims.length,'Additional passages']]:story[s.book].groups,terms,s.claim,s.id)
  showBranch()
 }catch{
  if(serial!==sequence)return
  $('tip').hidden=false
  $('tip').textContent='Geometry unavailable. You can still read the article and inspect Lean.'
 }
}
const main=document.querySelector('main')
const manuscript=continuous(terms,selectSection)
let selection
function cancelSelection(){
 selection?.abort()
 selection=null
 $('stream').removeAttribute('aria-busy')
}
async function selectSection(claim,inspect,target,alternate=false){
 if(!main.querySelector('#reading.flow')||$('dialog').open||$('citationNotice'))return
 // Passive section tracking must never supersede an explicit source click.
 if(!inspect&&(s.peek||selection?.inspecting))return
 cancelSelection()
 const current=claim===s.claim
 const links=inspect&&target?.dataset.links
 const ids=links?links.split(',').map(Number):b.claims[claim].ids
 if(!inspect&&current)return
 const controller=selection=new AbortController()
 controller.inspecting=inspect
 const position=$('stream').scrollTop
 let matched
 if(links&&target.dataset.query){
  $('stream').setAttribute('aria-busy','true')
  matched=await resolveFormula(target,terms,controller.signal,s.id,packet)
  if(controller.signal.aborted)return
 }
 const locationHint=links&&sourceLocation(target,alternate)
 const id=locationHint?locationHint.id:current&&ids.includes(s.id)?s.id:ids[0]
 const clause=links?target.dataset.clause:undefined
 const same=current&&id===s.id&&!!packet
 const preview=s.mode==='article'||s.layout==='paper'
 if(!locationHint&&inspect&&(!preview||s.peek)&&same&&s.view==='read'&&(!links||isSelected(target))){
  cancelSelection()
  const restore=manuscript.anchor(target)
  if(!preview)panel('evidence')
  restore()
  return
 }
 const source=!!locationHint||!!links&&!clause&&(preview||s.view==='lean'||!!target.dataset.query)
 const view=source||inspect&&!clause&&preview?'lean':(inspect||s.view==='tree'?'read':s.view)
 const next={book:s.book,claim,mode:s.mode,view}
 if(locationHint||candidateLines(target).length)next.fragment=target.dataset.fragment
 if(same&&s.route)next.route=s.route
 if(s.layout)next.layout=s.layout
 if(inspect&&preview)next.peek='1'
 if(id!=null)next.id=id
 if(links){next.phrase=links;if(clause)next.clause=clause}
 // Leave the previous coherent selection visible until the new files are checked.
 $('stream').setAttribute('aria-busy','true')
 const [article,result]=await Promise.all([
  current?null:checkedFragment(b,b.claims[claim],s.book+'-'+claim),
  same?packet:matched??((!inspect&&preview)||id==null?null:
   fetchTerm(id,forClaim(b,b.claims[claim],terms[id],id),controller.signal).catch(error=>({error})))
 ])
 if(controller.signal.aborted)return
 if(!inspect&&position!==$('stream').scrollTop)return cancelSelection()
 const restore=manuscript.anchor(inspect?target:null)
 if(inspect&&!preview)panel('evidence')
 if(links)clickedMark=target
 history.replaceState({readingPath:readingPath()},'','#'+new URLSearchParams(next))
 if(source&&same&&s.view==='lean'&&!s.clause&&!s.figure&&(!preview||s.peek)&&$('proof').querySelector('.sourceLine')){
  cancelSelection()
  s.phrase=links
  if(next.fragment)s.fragment=next.fragment
  else delete s.fragment
  paint()
  $('passagePreview')?.remove()
  passagePreview(anchors(id).filter(isSelected))
  $('witness').replaceWith(witness(ids))
  // Nothing in the paper changed size. Clamping a visible equation to
  // the old split-pane margin here used to move the last line on phones.
  revealSource(target)
  return
 }
 render(undefined,undefined,{article,result,restore,same})
}
const diagram=argumentMap($('argumentMap'),route=>{
 panel('evidence')
 change({view:'tree',route})
})
// Change visibility only. Both graph cameras and the current route survive.
function switchLeft(contents){
 $('left').classList.toggle('contentsOnly',contents)
 $('contentsTab').setAttribute('aria-pressed',String(contents))
 $('geometryTab').setAttribute('aria-pressed',String(!contents))
 if(contents){
  const outline=$('outline')
  const current=outline.querySelector('.chosen')
  if(current){
   current.closest('details').open=true
   const y=current.getBoundingClientRect().top-outline.getBoundingClientRect().top
   if(y<0||y+current.offsetHeight>outline.clientHeight)
    outline.scrollTop+=y-outline.clientHeight/3
  }
 }
}
$('contentsTab').onclick=()=>switchLeft(true)
$('geometryTab').onclick=()=>switchLeft(false)
let pyramid=false
function chooseMap(usePyramid){
 pyramid=usePyramid
 main.classList.toggle('pyramid',pyramid)
 $('pyramidTab').setAttribute('aria-pressed',String(pyramid))
 $('argumentTab').setAttribute('aria-pressed',String(!pyramid))
 if(!pyramid&&packet)diagram.show(packet,s.route)
}
$('pyramidTab').onclick=()=>chooseMap(true)
$('argumentTab').onclick=()=>{chooseMap(false);if(s.explore)closeExplorer()}
let hideTools
function tools(){
 document.body.classList.add('showTools')
 clearTimeout(hideTools)
 hideTools=setTimeout(()=>document.body.classList.remove('showTools'),3000)
}
$('tools').onclick=()=>{tools();$('browse').focus({preventScroll:true})}
for(const edge of document.querySelectorAll('.marginEdge'))edge.onpointerenter=tools
document.addEventListener('keydown',ev=>{
 if($('dialog').open||ev.target.matches('input:not([type=range]),textarea,select,[contenteditable]')||ev.metaKey||ev.ctrlKey)return
 if(ev.key.toLowerCase()==='m')$('tools').click()
 if(ev.key!=='Escape'||ev.repeat||ev.defaultPrevented||!s||$('citationNotice'))return
 ev.preventDefault()
 if(main.classList.contains('browsing'))return browse(false)
 if(s.peek)return closePeek()
 if(s.layout==='paper'&&$('paperTools').getAttribute('aria-expanded')==='true'){
  $('paperTools').click()
  return
 }
 if(s.explore)return closeExplorer()
 if(s.layout)return resizePane('')
 if(s.mode==='article'&&!showCoverage&&$('reading').classList.contains('flow')){
  $('tools').click()
  return
 }
 $('modes').firstElementChild.click()
})
function closePeek(){
 CSS.highlights?.delete('atlas-expression')
 cancelSelection()
 const mark=anchors(s.id).find(isSelected)
 const box=$('stream').getBoundingClientRect()
 const rect=mark?.getBoundingClientRect()
 const visible=rect&&rect.bottom>box.top&&rect.top<box.bottom
 const restore=manuscript.anchor(visible?mark:null)
 delete s.peek
 if(s.layout==='paper')deferredProof=true
 main.classList.remove('peeking')
 const url=new URLSearchParams(location.hash.slice(1))
 url.delete('peek')
 history.replaceState(history.state,'','#'+url)
 restore()
 ;(visible?mark:$('coverage')).focus({preventScroll:true})
}
$('dismissPeek').onclick=closePeek
let deferredProof=false
function displayPane(layout){
 const paper=layout==='paper'
 if(paper!==document.body.classList.contains('paperOnly')){
  document.body.classList.toggle('paperOnly',paper)
  $('paperTools').setAttribute('aria-expanded','false')
  $('paperTools').textContent=paper?'More':'Tools'
  $('paperTools').setAttribute('aria-label',paper?'More reading tools':'Article tools and PDF options')
  if(paper)$('paperTools').after($('restorePane'))
  else $('modes').before($('restorePane'))
 }
 main.dataset.expanded=layout||''
 $('restorePane').hidden=!layout
}
function resizePane(layout){
 if(s.peek)closePeek()
 // Change the visible panes without reconstructing the selected proof.
 const url=new URLSearchParams(location.hash.slice(1))
 if(layout){
  s.layout=layout
  url.set('layout',layout)
 }else{
  delete s.layout
  url.delete('layout')
 }
 displayPane(layout)
 history.replaceState(history.state,'','#'+url)
 if(deferredProof&&layout!=='paper')render()
}
$('restorePane').onclick=()=>resizePane('')
const showFigure=figurePanel({config,books,terms,reveal:()=>panel('evidence'),openProof:(id,route)=>change({id,route,view:'tree'}),address(state){
 // The open figure and its inputs are part of the address. The proof is not built again.
 const url=new URLSearchParams(location.hash.slice(1))
 for(const k of ['figure','at','figpin'])if(state[k]){s[k]=state[k];url.set(k,state[k])}else{delete s[k];url.delete(k)}
 if(state.figure)for(const k of ['book','claim','id','mode'])url.set(k,s[k])
 history.replaceState(history.state,'','#'+url)
}})
function panel(name){
 main.dataset.panel=name
 if(phone.matches&&s?.mode==='geometry'){
  for(const button of $('modes').children)button.classList.toggle('active',button.dataset.mode===(name==='map'?'geometry':name==='evidence'?'lean':'article'))
 }
 for(const button of $('panels').children)button.setAttribute('aria-pressed',String(button.dataset.panel===name))
}
function change(update,path=('claim' in update)?[]:readingPath(),tabScroll){
 const u={...s,...update}
 if('mode'in update||'claim'in update||'layout'in update||'format'in update)delete u.peek
 if(!u.layout)delete u.layout
 if('claim'in update&&!('fact'in update))u.fact=''
 if(['claim','id','view','route'].some(k=>k in update))for(const k of ['figure','at','figpin'])delete u[k]
 for(const k of ['refs','fact'])if(!u[k])delete u[k]      // the address stays as it was while references are off
 if('claim'in update||update.locate==='yes'||update.focus){delete u.phrase;delete u.clause}
 if('phrase'in update||'claim'in update||!u.phrase||u.id!==s.id)delete u.fragment
 const hash='#'+new URLSearchParams(u)
 if(path.length||tabScroll!==undefined){
  history.pushState({readingPath:path},'',hash)
  render(undefined,tabScroll)
 }else location.hash=hash
}
function select(book,claim,id=null,path=[]){
 panel('article')
 if(book===s.book&&claim===s.claim&&id===null&&s.format==='read'&&s.focus==='claim'){
  manuscript.jump()
  return
 }
 let bookData=books[book],x=bookData.claims.concat(bookData.passages)[claim]
 id??=x.ids.find(k=>terms[k].name.endsWith('.'+preferred[book]))??x.ids[0]
 change({book,claim,id,format:'read',view:s.view==='lean'?'lean':'read',route:'',focus:'claim',explore:s.explore&&'2'},path)
}
function detour(book,claim,link){
 if(!link)link=$('reader').querySelector('[data-strategy]')
 const hash='#'+new URLSearchParams(s)
 const path=rememberCitation($('reader'),s.book,s.claim,b.sha,link,hash)
 select(book,claim,null,path)
}
function returnToCaller(){
 const path=[...readingPath()]
 const origin=path.pop()
 if(!origin||books[origin.book]?.sha!==origin.edition)return
 history.pushState({readingPath:path,origin},'',origin.hash)
 panel('article')
 render()
}
function openTerm(id){
 panel('article')
 showCoverage=true
 let choices=locations[id]
 let [book,claim]=choices.find(([i,j])=>i===s.book&&s.claim===j)||choices.find(([i,j])=>books[i].claims.concat(books[i].passages)[j].id===terms[id].claim)||choices[0]
 change({book,claim,id,format:'read',view:'read',route:'',focus:'claim',mode:s.mode==='article'?'lean':s.mode,locate:'yes'})
}
const groupFor=(i,j)=>story[i].groups.findLastIndex(([start])=>j>=start)
const action=(text,attr,clazz='')=>'<button class="'+clazz+'" '+attr+'>'+text+'</button>'
function statement(i,j){
 let x=books[i].claims.concat(books[i].passages)[j]
 return action('<span>'+e(x.number)+'</span>'+e(x.title),'data-pick="'+i+','+j+'"','item '+(s.book===i&&s.claim===j?'chosen':''))
}
function reportButton(){return b.coverage?action('Coverage report','data-coverage-report'):''}
function outline(expanded=false){
 let html='<div class="sectionTitle"><b>Reading order</b>'+action('Overview','data-intro')+'</div>'
 if(config.pdf!==false)html+=action('Full article · from page 1','data-full-paper','fullPaper')
 html+=reportButton()
 story[s.book].groups.forEach(([start,title],n)=>{
   let end=story[s.book].groups[n+1]?.[0]??b.claims.length
   html+='<details '+(expanded||n===chapter?'open':'')+'><summary>'+e(title)+'</summary>'
   for(let j=start;j<end;j++)html+=statement(s.book,j)
   html+='</details>'
 })
 return html+'<details '+(expanded||s.claim>=b.claims.length?'open':'')+'><summary>Additional passages</summary>'+b.passages.map((x,j)=>statement(s.book,j+b.claims.length)).join('')+'</details>'
}
function modal(title,html){
 $('modalTitle').textContent=title;$('modal').innerHTML=html
 if(!$('dialog').open)$('dialog').showModal()
 $('modal').scrollTop=0
}
function intro(){
 const {title=story[0].title,lead='',links=[]}=config.intro||{}
 // Links lead only to pages of this atlas.
 const pages=links.filter(([to])=>/^[\w-]+\.html(#[\w-]+)?$/.test(to))
 modal(title,(lead?'<p>'+e(lead)+'</p>':'')+
  story.map((a,i)=>'<h3>'+e(part(i)+a.question)+'</h3><p>'+e(a.lead)+'</p>'+statement(i,a.start)).join('')+
  (tour.length?'<h3>Guided reading · '+tour.length+' stops</h3>'+tour.map(([i,j])=>statement(i,j)).join(''):'')+
  (story.length===1?'<h3>Sections</h3>'+story[0].groups.map(g=>'<p><b>'+e(g[1])+'</b><br>'+e(g[2])+'</p>').join(''):'')+
  (pages.length?'<h3>Other arguments</h3>'+pages.map(([to,label])=>'<p><a href="'+to+'">'+e(label)+' →</a></p>').join(''):'')+
  '<p>The pyramid groups statements by mathematical purpose. Lean links show direct constant occurrences between indexed theorem bodies. Neither placement nor a reference establishes logical necessity.'+(remarks.links?' '+e(remarks.links):'')+'</p>')
}
function termRow(id,caption=''){
 let x=terms[id]
 return action('<span>'+e(x.title)+'</span><small>'+e(caption||x.name)+'</small>','data-term="'+id+'"','termRow '+(id===s.id?'chosen':''))
}
function nearbyClaim(){
 if(s.format!=='full')return s.claim
 const page=Number($('page').value)||1
 const next=b.claims.findIndex(x=>x.spot[0]>=page)
 return next<0?Math.max(0,b.claims.length-1):next
}
function compare(initial=''){
 $('dialog').close()
 compareArticle(b,s.book,story[s.book].title,nearbyClaim(),s.id,terms,(claim,id)=>{
  panel('evidence')
  change({claim,id,mode:'lean',layout:'',format:'read',view:'lean',focus:'claim',route:'',explore:''})
 },initial,packet?.name===terms[s.id]?.name?packet?.lean:undefined)
}
$('compare').onclick=()=>compare()
$('paperTools').onclick=()=>{
 const button=$('paperTools')
 const open=button.getAttribute('aria-expanded')!=='true'
 button.setAttribute('aria-expanded',String(open))
 button.textContent=open?'Less':s.layout==='paper'?'More':'Tools'
}
function find(){
 modal('Find in indexed passages and proofs','<input id="query" placeholder="Statement, phrase, Lean name or dependency" type="search" aria-label="Search proofs"><button id="searchArticle">Compare with Lean →</button><div id="matches"></div>')
 let q=$('query');q.focus()
 const edition=b,book=s.book
 let pages,revision=0
 async function searchText(host,query){
  const n=++revision
  if(!query)return
  host.textContent='Searching article…'
  pages??=(async()=>{
   const out=[]
   for(const [j,c] of edition.claims.entries()){
    if(!q.isConnected)break
    const data=await checkedFragment(edition,c,book+'-'+j)
    out.push(data.problem?null:indexPassage(data))
    if(j%5===4)await new Promise(resolve=>setTimeout(resolve,0))
   }
   return out
  })()
  const texts=await pages
  if(n!==revision||!host.isConnected)return
  const hits=[]
  texts.forEach((entry,j)=>{
   if(!entry)return
   const {words,prose,glyphs,tex}=entry
   let pos=words.indexOf(query),line=prose
   if(pos<0){
    line=tex.find(formula=>searchable(formula).includes(query))
    if(!line&&!glyphs.includes(query))return
    line=line?.replace(/\s+/g,' ').trim()||query
    pos=searchable(line).indexOf(query)
   }
   if(searchable(line.slice(pos,pos+query.length))!==query)line=searchable(line)
   const excerpt=e(line.slice(Math.max(0,pos-36),pos))+'<mark>'+e(line.slice(pos,pos+query.length))+'</mark>'+e(line.slice(pos+query.length,pos+query.length+55))
   hits.push(action('<b>'+e(edition.claims[j].title)+'</b><small>'+excerpt+'</small>','data-pick="'+book+','+j+'"','termRow'))
  })
  const missing=texts.filter(x=>x===null).length
  host.innerHTML='<p>'+hits.length+(hits.length===1?' article passage':' article passages')+(missing?' · '+missing+' unavailable':'')+'</p>'+hits.join('')
 }
 $('searchArticle').onclick=()=>compare(q.value)
 guideSearch(q,$('matches'),index,reopenPosition,()=>{
   let raw=q.value.toLowerCase().trim(),match=v=>v.toLowerCase().includes(raw),hits=[]
   books.forEach((a,i)=>a.claims.concat(a.passages).forEach((x,j)=>{
    if(match(x.title+' '+x.id+' '+x.number+' '+x.scope))hits.push(statement(i,j))
   }))
   let ts=terms.flatMap((x,i)=>match(x.name+' '+x.title+' '+x.scope+' '+x.dep)?[i]:[])
   let start=0,all=hits.concat(ts.map(i=>termRow(i)))
   function show(){
    $('matches').innerHTML='<div id="articleHits"></div><p>'+hits.length+' title or scope matches · '+ts.length+' declarations</p>'+all.slice(0,start+=45).join('')+(start<all.length?'<button id="more">Show more</button>':'')
    searchText($('articleHits'),searchable(raw))
    if($('more'))$('more').onclick=show
   }show()
 })
}
let showCoverage=false
let selectionIds=[],selectionClause
document.addEventListener('selectionchange',()=>{
 const sel=getSelection(),prose=$('reader').querySelector('.prose')
 const inside=sel.rangeCount&&!sel.isCollapsed&&prose?.contains(sel.anchorNode)&&prose.contains(sel.focusNode)
 $('inspect').hidden=!inside
 if(!inside)return
 const range=sel.getRangeAt(0)
 const marks=[...prose.querySelectorAll('[data-links]')]
    .filter(el=>range.intersectsNode(el))
 selectionClause=marks.every(el=>el.dataset.clause===marks[0].dataset.clause)?marks[0]?.dataset.clause:undefined
 selectionIds=[...new Set(marks.flatMap(el=>el.dataset.links.split(',').map(Number)))]
})
$('inspect').onmousedown=ev=>ev.preventDefault()
$('inspect').onclick=()=>coverageList(selectionIds,'selection',selectionClause)

function unavailableEdition(problem,lines){
 const notice='<p role="alert">'+e(problem)+' Coverage and new reviews are unavailable.</p>'+
  action('Retry reading view','data-retry-edition')
 const original=lines?'<h3>Original TeX · statement</h3><pre>'+e(lines.slice(c.line-1,c.end).join('\n'))+'</pre>':''
 const host=$('reading').classList.contains('flow')?$('reader'):$('paper')
 host.innerHTML='<div class="paperInner"><h1>'+e(c.title)+'</h1>'+notice+original+'</div>'
 host.scrollTop=0
 $('step').innerHTML=notice
 $('content').innerHTML=action('Next argument →','data-next')
 $('coverage').setAttribute('aria-pressed','false')
 packet=null
}
function reviewKey(id,clause){
 return storage+b.sha+'/'+c.id+'/'+terms[id].sha+(c.correspondences?.find(r=>r.term===id)?.fingerprint||'')+(clause?'/clause-v1/'+clause:'')
}
function description(id,clause){
 const term=forClaim(b,c,terms[id],id)
 return {clause,clauseText:clause?clauseText($('reader'),clause):undefined,
  name:term.name,article:b.file,claim:c.id,moduleHash:term.hash,path:term.path,packetHash:term.sha,
  source:term.source,line:term.at,excerpt:term.quote,claimScope:c.scope,termScope:term.scope,
  interpretation:clause?clauseGuide(clause):undefined}
}
function notes(id,clause){
 return linkNotes(reviewKey(id,clause),()=>description(id,clause))
}
function verdict(id,clause){
 return judgment(notes(id,clause))
}
function anchors(id){
 if(!$('reading').classList.contains('flow'))return []
 return [...$('reader').querySelectorAll('[data-links]')].filter(el=>el.dataset.links.split(',').includes(String(id)))
}
function isSelected(el){
 if(s.fragment)return el.dataset.fragment===s.fragment&&el.dataset.links===s.phrase&&(!!sourceLocationFor(el,s.id)||candidateLines(el).length>0)
 return el.dataset.links===s.phrase&&el.dataset.clause===s.clause
}
function clauseMark(key){
 return $('reading').classList.contains('flow')&&$('reader').querySelector('[data-clause="'+key+'"]')
}
function showGuideClause(key,keepPosition=false){
 const mark=clauseMark(key)
 if(!mark)return
 $('dialog').close()
 panel('article')
 showCoverage=true
 paint()
 mark.scrollIntoView({block:'center'})
 mark.focus({preventScroll:true})
 const phrase=mark.dataset.links
 const ids=phrase.split(',').map(Number)
 if(keepPosition&&ids.includes(s.id)){
  change({phrase,clause:key,view:'tree',route:s.route||t.path,locate:'clause'})
 }else change({id:ids.includes(s.id)?s.id:ids[0],phrase,clause:key,view:'read',route:''})
}
function clauseGuide(key){
 const item=[...clauses,...crossingClauses].find(x=>x.key===key)
 return item?'<div class="clauseGuide"><b>'+e(item.title)+'</b><p>Editorial reading · '+e(item.scope)+'</p></div>':''
}
function reviewCounts(ids,clause){
 const results=ids.map(id=>verdict(id,clause))
 return {count:results.filter(x=>!['Needs review','Unreviewed'].includes(x)).length,
  verified:results.filter(x=>x==='Verified by reviewer').length,
  mixed:results.filter(x=>x==='Verdicts differ').length,
  disputed:results.filter(x=>x==='Disputed').length}
}
function clauseRows(){
 const items=clauseMark('root')?clauses:clauseMark('expansion')?crossingClauses:[]
 return items.map(({key,title})=>{
  const mark=clauseMark(key)
  const ids=mark.dataset.links.split(',').map(Number)
  return {key,title,level:mark.dataset.level,ids,...reviewCounts(ids,key)}
 })
}
function reviewSummary(rows){
 const groups=rows.length?rows:[{ids:c.ids,...reviewCounts(c.ids)}]
 const sum=k=>groups.reduce((n,row)=>n+row[k],0)
 const total=groups.reduce((n,row)=>n+row.ids.length,0)
 const count=sum('count')
 let text=count+'/'+total+(rows.length?' clause':' declaration')+' links reviewed'
 if(count)text+=' · '+sum('verified')+' marked verified'
 if(sum('mixed'))text+=' · '+sum('mixed')+' with differing verdicts'
 if(sum('disputed'))text+=' · '+sum('disputed')+' disputed'
 return text
}
function clauseIndex(){
 const rows=clauseRows()
 if(!rows.length)return ''
 const buttons=rows.map(({key,title,level,ids,count,mixed,disputed})=>{
  return action('<b>'+title+'</b><small>'+labels[level]+' · '+count+'/'+ids.length+' reviewed'+(mixed?' · Verdicts differ':'')+(disputed?' · Disputed':'')+'</small>','data-open-clause="'+key+'"','termRow')
 }).join('')
 return '<h3>'+reviewSummary(rows)+'</h3>'+buttons+'<h3>Declaration links</h3>'
}
function linkedClauses(){
 return [...clauses,...crossingClauses].filter(({key})=>{
  const mark=clauseMark(key)
  return mark&&mark.dataset.links.split(',').includes(String(s.id))
 })
}
function passagePicker(){
 const items=linkedClauses()
 if(!items.length)return
 const path=$('finder')?.querySelector('.termTree .active')?.dataset.route
 const rows=items.map(({key,title})=>{
  const mark=clauseMark(key)
  const scope=packet&&clauseScope(key,s.id,packet,t)
  const match=path&&packet&&(scope?.route===path?scope.position:crossingUse(packet,t,key,path))
  const reviews=notes(s.id,key)
  return '<section class="passageChoice">'+
   (match?'<small>Current Lean position · '+e(match)+'</small>':'')+
   action('<b>'+e(title)+'</b><span>'+e(linkRole(mark,s.id))+' · '+e(judgment(reviews))+'</span>',
          'data-passage-key="'+key+'"'+(key===s.clause?' aria-current="true"':''),'passageLink')+
   (reviews.length?'<details><summary>Local notes · '+reviews.length+'</summary>'+
    reviews.map(r=>'<p><b>'+e(r.reviewer)+' · '+e(r.status)+'</b><br>'+e(r.reason)+'</p>').join('')+'</details>':'')+
   '</section>'
 }).join('')
 modal('Linked passages · '+c.number,'<h3>'+e(t.title)+'</h3>'+
  '<p>Choose a passage to see it in the article. Each verdict concerns the link to this declaration. Reviewer identity and independence are unverified.</p>'+
  '<div id="linkedPassages">'+rows+'</div>'+
  '<p>Whole declaration link · '+e(verdict(s.id))+'</p>')
 for(const button of $('linkedPassages').querySelectorAll('[data-passage-key]')){
  const mark=clauseMark(button.dataset.passageKey)
  const preview=document.createElement('span')
  preview.className='passageQuote'
  const range=document.createRange()
  const marks=$('reader').querySelectorAll('[data-clause="'+button.dataset.passageKey+'"]')
  range.setStartBefore(mark)
  range.setEndAfter(marks[marks.length-1])
  preview.append(range.cloneContents())
  for(const copy of preview.querySelectorAll('[data-links]'))copy.replaceWith(...copy.childNodes)
  button.querySelector('b').after(preview)
 }
}
function selectPassage(key){
 if(!linkedClauses().some(item=>item.key===key))return
 const mark=clauseMark(key)
 $('dialog').close()
 panel('article')
 clickedMark=mark
 showCoverage=true
 paint()
 mark.focus({preventScroll:true})
 mark.scrollIntoView({block:'center'})
 if(!isSelected(mark))change({phrase:mark.dataset.links,clause:key,locate:'clause'})
}
function linkRole(mark,id){
 if(mark.dataset.clause==='branches'){
  if(terms[id].name==='JacobiFull.first_phase_pair')return 'Consequence · phase pair'
  if(terms[id].name==='JacobiFull.first_phase_count')return 'Consequence · phase count'
 }
 return labels[mark.dataset.level]
}
function paint(){
 manuscript.coverage(showCoverage)
 document.body.classList.toggle('marked',showCoverage)
 $('coverage').setAttribute('aria-pressed',String(showCoverage))
 $('reader').classList.toggle('covered',showCoverage)
 $('reader').querySelector('.legend [data-list]').textContent=clauseMark('expansion')?'3 proof steps · 4 links ↗':clauseMark('root')?'7 clauses · 3 matches · 3 related · 1 conditional ↗':config.guides&&c.id==='thm:first'?'Clause map unavailable · source links only ↗':level(c)+(c.ids.length?' · '+c.ids.filter(id=>anchors(id).length).length+'/'+c.ids.length+' results located ↗':'')
 const seen=new Set()
 for(const el of $('reader').querySelectorAll('[data-links]')){
  let ids=el.dataset.links.split(',').map(Number)
  el.classList.toggle('selectedLink',s.phrase?isSelected(el):ids.includes(s.id))
  el.title=showCoverage?ids.map(id=>linkRole(el,id)+' · '+forClaim(b,c,terms[id],id).title+' — '+verdict(id,el.dataset.clause)).join(' / '):''
  const group=(el.dataset.fragment||el.dataset.query||el.dataset.clause||'')+'/'+el.dataset.links
  if(showCoverage&&!seen.has(group)){
    el.tabIndex=0;el.setAttribute('role','button');seen.add(group)
  }else{el.removeAttribute('tabindex');el.removeAttribute('role')}
 }
}
function coverageList(ids=c.ids,kind='',clause){
 let title=kind?(kind==='selection'?'Selected text':labels[kind])+' · '+ids.length+(ids.length===1?' result':' results'):'Coverage · '+c.number
 if(clause==='branches'&&kind!=='selection')title='Inverse formula and consequences'
 let rows=ids.map(id=>{
  const x=forClaim(b,c,terms[id],id),marks=anchors(id).filter(el=>!clause||el.dataset.clause===clause)
  const label=x.fingerprint&&!c.correspondences.find(r=>r.term===id).first?'No exact range':marks.length?[...new Set(marks.map(m=>linkRole(m,id)))].join(' / '):'Exact excerpt'
  return action('<b>'+e(x.title)+'</b><small>'+label+' · L'+x.at+' · '+e(verdict(id,clause))+'</small><span>'+e(x.scope)+'</span>','data-locate="'+id+'"'+(clause?' data-open-clause="'+clause+'"':''),'termRow '+(id===s.id?'chosen':''))
 }).join('')
 let empty=ids.length?'':'<p><b>No inline link in this selection.</b> This leaves its status unknown. '+action('See all results for this statement','data-list')+'</p>'
 modal(title,empty+'<h3>'+e(c.title)+'</h3><p>'+e(c.scope)+'</p><p>The archive records a Lean reference for each result. Open one to check its packet and reference path. This check cannot establish that the prose follows. A source link locates a passage. A clause match is an editorial interpretation. Related results may cover only part of a claim. Unmarked text has no precise highlight here.</p><p>Each link counts once. Marked verified means all saved local judgments on that link agree on verification. Differing verdicts remain unresolved. Reviewer identities and independence are unverified.</p>'+(kind?clauseGuide(clause):clauseIndex())+rows)
 if(clause==='cut'&&clauseMark('cut'))$('modal').firstElementChild.after(cutConverse())
 if(ids.length)passageReviews($('modal').firstElementChild,b,c,kind?new Set(ids.map(id=>terms[id].name)):null,clause,reopenPosition)
}
function locate(id,wholeLink=false){
 panel('article')
 showCoverage=true
 if(!(wholeLink&&s.phrase)&&id===s.id&&c.kind!=='passage'&&s.format==='read'&&s.focus==='claim'&&s.mode!=='article'){
   paint();reveal()
 }else change({id,focus:'claim',format:'read',mode:s.mode==='article'?'lean':s.mode,route:'',view:s.view,locate:'yes'})
}
function reveal(){
 panel('article')
 if(!t)return
 const mark=anchors(s.id).find(el=>!s.phrase||isSelected(el))
 if(!mark||!$('reading').classList.contains('flow')){textEvidence();return}
 mark.scrollIntoView({block:'center',inline:'nearest'})
}
// One coverage link can occur in several separate passages.
let clickedMark
function passagePreview(marks){
 if(!clickedMark?.isConnected)clickedMark=null
 const start=marks.includes(clickedMark)?clickedMark:marks[0]
 if(!start)return
 const group=new Set(marks)
 const adjacent=(mark,direction)=>{
  let node=mark[direction]
  if(node?.nodeType===3&&!/[\p{L}\p{N}]/u.test(node.data))node=node[direction]
  return group.has(node)?node:null
 }
 let first=start
 while(adjacent(first,'previousSibling'))first=adjacent(first,'previousSibling')
 const preview=document.createElement('button')
 preview.id='passagePreview'
 preview.title='Return to this passage'
 const excerpt=document.createElement('span')
 let length=0
 for(let mark=first;mark;mark=adjacent(mark,'nextSibling')){
  const math=mark.querySelector('.katex')
  if(length>=140){excerpt.append('…');break}
  if(math){
   const source=math.querySelector('annotation')?.textContent
   if(source?.length>45)excerpt.append(source.length>100?source.slice(0,100)+'…':source)
   else excerpt.append(math.cloneNode(true))
   length+=source?.length||16
  }else{
   const text=mark.textContent
   excerpt.append(text.length>160?text.slice(0,160)+'…':text)
   length+=text.length
  }
  if(mark.nextSibling?.nodeType===3&&adjacent(mark,'nextSibling'))excerpt.append(mark.nextSibling.data)
 }
 const label=document.createElement('span')
 label.textContent='Return to text ↗'
 preview.append(excerpt,label)
 preview.onclick=()=>{
  panel('article')
  showCoverage=true
  paint()
  start.scrollIntoView({block:'center',inline:'nearest'})
  if(!start.hasAttribute('tabindex')){
   start.tabIndex=-1
   start.addEventListener('blur',()=>{if(start.tabIndex===-1)start.removeAttribute('tabindex')},{once:true})
  }
  start.focus({preventScroll:true})
 }
 $('proof').before(preview)
}
function chooseLink(el){
 selectSection(s.claim,true,el)
}
// The DOM contains syntax-highlight spans. Locate the exact UTF-16 offsets
// in the original line without changing the source text or copy behavior.
function highlightSpan(line,span){
 if(!CSS.highlights)return
 const range=new Range(),walker=document.createTreeWalker(line,NodeFilter.SHOW_TEXT)
 let at=0
 while(walker.nextNode()){
  const node=walker.currentNode,next=at+node.length
  if(at<=span.start&&span.start<next)range.setStart(node,span.start-at)
  if(at<span.end&&span.end<=next){
   range.setEnd(node,span.end-at)
   CSS.highlights.set('atlas-expression',new Highlight(range))
   return
  }
  at=next
 }
}
function revealSource(mark){
 CSS.highlights?.delete('atlas-expression')
 const proof=$('proof'),pane=$('evidence')
 proof.querySelectorAll('.sourceMatch').forEach(line=>line.classList.remove('sourceMatch'))
 $('sourceLocation')?.remove()
 if(!mark)return
 const hint=sourceLocationFor(mark,s.id)
 const note=document.createElement('div')
 note.id='sourceLocation'
 note.setAttribute('role','status')
 proof.querySelector('.tabs').after(note)
 const title=document.createElement('strong')
 const name=terms[s.id].name.split('.').at(-1)
 title.textContent=[c.number?c.kind[0].toUpperCase()+c.kind.slice(1)+' '+c.number:'',c.title,name].filter(Boolean).join(' · ')
 note.append(title)
 const options=candidateLines(mark)
 if(options.length){
  const menu=document.createElement('select')
  menu.setAttribute('aria-label','Possible Lean locations')
  menu.add(new Option(options.length+' possible matches · choose a line',''))
  options.forEach((item,index)=>{
   const name=terms[item.id].name.split('.').at(-1)
   menu.add(new Option(name+' · L'+item.span.row+' · column '+(item.span.start+1),String(index)))
  })
  menu.onchange=()=>{
   if(!menu.value)return
   pickCandidate(mark,Number(menu.value))
   selectSection(s.claim,true,mark)
  }
  note.append(menu)
 }
 if(!hint||!s.fragment){
  note.append('Declaration link only · no unique line assigned')
  return
 }
 const lines=hint.rows.map(row=>proof.querySelector('.sourceLine[data-row="'+row+'"]'))
 if(lines.some(line=>!line)){note.remove();return}
 const span=hint.span
 const prefix=span?packet.lean.split('\n')[span.row-1].slice(0,span.start):''
 const hypothesis=/\(\w+\s*:\s*$/.test(prefix)
 note.append((hypothesis?'Lean input · ':'')+hint.label+' · ')
 note.title=hint.automatic?'Unique notation match within linked excerpts. Variable scope may differ.':'Editorial link to lines in this Lean excerpt. The link is not a proof of equivalence.'
 function show(line){
  const y=line.getBoundingClientRect().top-pane.getBoundingClientRect().top
  pane.scrollTop+=y-Math.max(note.offsetHeight+proof.querySelector('.tabs').offsetHeight+(s.peek?54:15),pane.clientHeight*.3)
 }
 lines.forEach((line,i)=>{
  line.classList.add('sourceMatch')
  const button=document.createElement('button')
  button.textContent='L'+hint.rows[i]
  button.setAttribute('aria-label','Go to excerpt line '+hint.rows[i])
  button.onclick=()=>show(line)
  note.append(button)
 })
 const alternate=sourceLocation(mark,true)
 if(alternate){
  const button=document.createElement('button')
  const other=alternate.id!==s.id
  button.textContent=hint.other||(other?'Unfactored form':'Factored form')
  button.onclick=()=>selectSection(s.claim,true,mark,other)
  note.append(button)
 }
 if(terms[s.id].name.startsWith('JacobiCore.RiccatiDeficit.')){
  const legend=document.createElement('small')
  legend.textContent=s.fragment==='riccati-zeros'?'H(p) ↔ (A).H p · simplicity only, not the definition of H':
   'u′(p) ↔ deriv (lift J) p · p is the input'+(name==='squared_deficit'?' · weight J p is the prefactor':'')
  note.append(legend)
 }else if(span){
  const expression=packet.lean.split('\n')[span.row-1].slice(span.start,span.end)
  const text=expression.includes('drive (Z')?'λ₃(t) ↔ drive (Z t)':
   expression.includes('gram (Z')?'gram represents W² here':
   expression.includes('⟪(Z 0).2.2.2')?'c² is the squared norm of the momentum':
   expression==='n : ℕ'?'Nonnegativity is encoded by the natural-number type.':
   expression.includes('A.X p/A.ell')?'y ↔ A.X p / A.ell p':
   expression.includes('A.z p/A.Dz')?'r ↔ A.z p / A.Dz p':''
  if(text){
   const legend=document.createElement('small')
   legend.textContent=text
   note.append(legend)
  }
 }
 if(hint.span)highlightSpan(lines[0],hint.span)
 show(lines[0])
}
function witness(linked){
 const rest=c.ids.filter(id=>!linked.includes(id))
 const others=linked.filter(id=>id!==s.id)
 const n=others.length+rest.length
 const el=document.createElement('details')
 el.id='witness'
 el.dataset.id=s.id
 el.hidden=!n
 el.open=s.view==='read'&&n<7
 const row=id=>action(e(forClaim(b,c,terms[id],id).title),'data-witness="'+id+'"')
 el.innerHTML='<summary>'+(s.phrase&&others.length?'Also linked to the selected text · '+others.length:'Other Lean results here · '+n)+'</summary>'+others.map(row).join('')+
  (rest.length?(others.length?'<h4>Elsewhere in this argument</h4>':'')+rest.map(row).join(''):'')
 return el
}
function showEvidence(){
 $('evidence').scrollTop=0
}
$('reader').addEventListener('keydown',ev=>{
 const el=ev.target.closest('[data-links]')
 if(el&&showCoverage&&['Enter',' '].includes(ev.key)){ev.preventDefault();chooseLink(el)}
})
$('reader').addEventListener('click',ev=>{
 const el=ev.target.closest('[data-links]')
 if(el&&showCoverage&&getSelection().isCollapsed)chooseLink(el)
})
$('coverage').onclick=()=>{
 if(!$('reading').classList.contains('flow'))return coverageList()
 const restore=manuscript.anchor()
 cancelSelection()
 showCoverage=!showCoverage;paint()
 restore()
}
function key(){return reviewKey(s.id,s.clause)}
async function inspectSign(record){
 if(record&&!$('reader').querySelector('[data-sign]')){
  const trail=record.fromFinder||record.fromSearch?rememberCitation($('reader'),s.book,s.claim,b.sha,null,'#'+new URLSearchParams(s)):[]
  history.pushState({readingPath:trail},'','#book=1&claim=4&id=739&mode='+s.mode)
  panel('article')
  await render()
 }
 const book=books[1]
 const lines=await checkedSource(book).catch(()=>null)
 if(!lines||s.book!==1||s.claim!==4||!$('reader').querySelector('[data-sign]'))
  return modal('Guide unavailable','The manuscript edition could not be matched.')
 foldSign(modal,terms,book,lines,record,()=>panel('article'))
}
async function reopenPosition(record){
 $('dialog').close()
 const target=record.target
 const trail=()=>(record.fromSearch||record.fromPassage)?rememberCitation($('reader'),s.book,s.claim,b.sha,null,'#'+new URLSearchParams(s)):[]
 const inlineStep=stepGuides.some(spec=>spec.guide===target.guide)
 if(inlineStep||['incidence','clock','winding'].includes(target.guide)){
  const location=inlineStep?stepLocation(target,terms):target.guide==='incidence'?incidenceLocation(target):inversionLocation(target,terms)
  if(!location)return modal('Review unavailable','The saved position does not match the current proof edition.')
  history.pushState({readingPath:trail()},'','#'+new URLSearchParams({...location,mode:s.mode==='article'?'lean':s.mode}))
  panel('evidence')
  const next=sequence+1
  await render(record)
  if(sequence!==next)return
  const summary=document.querySelector(record.fromSearch?'#finder .positionReview > summary':'#finder .positionReview[open] > summary')
  if(!summary)return modal('Review unavailable','The manuscript or the saved use could not be matched. No review was applied.')
  summary.focus({preventScroll:true})
  summary.scrollIntoView({block:'center'})
  return
 }
 if(target.guide==='foldSign')return inspectSign(record)
 const guide=new Map(Object.entries({roots,continuity,branches,extrema})).get(target.guide)
 if(guide&&!(s.book===0&&s.claim===3&&clauseMark('root'))){
  const hash='#book=0&claim=3&id=591&mode='+s.mode
  history.pushState({readingPath:trail()},'',hash)
  panel('article')
  await render()
 }
 if(!guide||!clauseMark('root'))return modal('Review unavailable','The manuscript edition or proof guide could not be matched.')
 guide(modal,key=>showGuideClause(key,record.fromFinder),record)
}
function referenceStatus(message,failed=false){
 $('referenceStatus').toggleAttribute('data-failed',failed)
 $('referenceStatus').textContent=message
 const review=$('reviewReference')
 if(review?.dataset.sequence===String(sequence)){
  review.textContent=message
  review.toggleAttribute('data-failed',failed)
 }
}
function articleEvidence(previous){
 const bookId=previous?books.findIndex(x=>x.file===previous.article):s.book
 const book=books[bookId]
 const items=book?.claims.concat(book.passages)
 const start=previous?items?.findIndex(x=>x.id===previous.claim):s.claim
 if(!items?.[start])return modal('Article evidence','The saved statement is unavailable.')
 evidenceView({terms,books,book,bookId,start,modal,previous,checks:{checkedCall,calledInputs},current:s.book===bookId?s.claim:null,
  visit:i=>{$('dialog').close();detour(bookId,i)}})
}
function reviews(){
 if(!reviewsAvailable)return modal('Reviews unavailable','<p>Check the annotation plan, frequency CSVs and Lean support files. No local judgment was applied.</p>')
 const entries=readReviews()
 const listing=(reviewPlan?'<p>Reviews for this support plan only · <code>'+reviewPlan+'</code></p>':'')+'<h3>Local reviews · '+entries.length+'</h3>'+entries.map((x,i)=>action(e(x.status+' · '+(x.clause?x.clause+' · ':'')+x.reviewer+' · '+x.name),x.kind==='premise'?'data-premise-note="'+i+'"':x.kind==='article-evidence'?'data-evidence-note="'+i+'"':'data-return="'+e(x.url)+'"','termRow')).join('')+'<button id="export">Export reviews</button>'
 function attachList(){
  for(const button of $('modal').querySelectorAll('[data-premise-note]'))button.onclick=event=>{
   event.stopPropagation()
   const previous=entries[+button.dataset.premiseNote]
   const {book,claim,termIndex:id,route}=previous
   reviewPremise({books,terms,modal,replayRow,book,claim,id,route,previous})
  }
  for(const button of $('modal').querySelectorAll('[data-evidence-note]'))button.onclick=event=>{
   event.stopPropagation()
   articleEvidence(entries[+button.dataset.evidenceNote])
  }
  if(config.guides){
  const compare=document.createElement('a')
  compare.href='review-comparison.html'
  compare.target='_blank'
  compare.rel='noopener'
  compare.textContent='Compare two guide review files ↗'
  $('modal').prepend(compare)
  }
  if(config.guides&&!reviewPlan)reviewIndex($('modal'),reopenPosition)
  $('export').onclick=()=>{let a=document.createElement('a');a.download=config.key+'-reviews.json';a.href=URL.createObjectURL(new Blob([JSON.stringify(entries,null,2)]));a.click();URL.revokeObjectURL(a.href)}
 }
 if(!$('referenceStatus')){
  modal('Saved reviews',($('reader').dataset.key===s.book+'-'+s.claim&&s.format==='read'?
   action('Review article evidence →','data-evidence'):'<p>New reviews require a matched manuscript view.</p>')+listing)
  return attachList()
 }
 const target=description(s.id,s.clause)
 const initialKey=key()
 const history=notes(s.id,s.clause)
 const previous=history.map(r=>'<blockquote><strong>'+e(r.status)+'</strong><p>'+e(r.reviewer)+' · '+e(r.reason)+'</p><small>'+e(r.date)+'</small></blockquote>').join('')
 const older=entries.filter(r=>r.key===initialKey&&!history.includes(r))
 const archived=older.length?'<details><summary>Earlier or unmatched reviews · '+older.length+'</summary><p>These are excluded from the current verdict because the stored context differs or is incomplete.</p>'+
  older.map(r=>'<p>'+e(r.status+' · '+r.reviewer+' · '+r.reason)+'</p>').join('')+'</details>':''
 const excerpt=s.clause?clauseText($('reader'),s.clause):''
 const selected=excerpt?clauseGuide(s.clause)+'<pre>'+e(excerpt)+'</pre>':''
 const inspectedPath=document.querySelector('#finder .termTree .active')?.dataset.route||null
 const routes='<details><summary>Reference paths for this review</summary>Archived reference<code>'+e(t.path)+'</code>'+
  (inspectedPath?'Selected position<code>'+e(inspectedPath)+'</code>':'No position selected in the term viewer.')+'</details>'
 modal('Review the correspondence','<h3>'+e(c.title)+'</h3>'+selected+'<p>'+e(t.name)+'</p><p>'+e(t.scope)+'</p>'+
  '<p id="reviewReference" role="status" data-sequence="'+sequence+'">'+e($('referenceStatus').textContent)+'</p>'+
  (s.mode==='article'?'<button id="checkReview">Check selected Lean reference</button>':'')+
  axiomPanel+'<details><summary>Indexed manuscript excerpt · L'+t.at+'</summary><pre>'+e(t.quote)+'</pre></details>'+
  '<p>Compare the hypotheses and conclusion with the passage. This judgment covers the manuscript link to this declaration. The selected proof position is a bookmark.</p>'+routes+
  '<h3>Current link · '+e(judgment(history))+'</h3>'+previous+archived+
  '<form id="form"><label>Reviewer<input required name="reviewer" maxlength="100"></label>'+
  '<label>Verdict<select name="status" required><option value="">Choose a verdict</option>'+statuses.map(x=>'<option>'+x+'</option>').join('')+'</select></label>'+
  '<label>Reason and remaining assumptions<textarea required name="reason" maxlength="5000"></textarea></label>'+
  '<button class="primary">Add local review</button><p role="status"></p></form>'+
  listing)
 showAxioms($('modal').querySelector('.axioms'),t.name,indexDigest)
 showReplay($('modal').querySelector('.axioms'),s.id,t)
 $('reviewReference').toggleAttribute('data-failed',$('referenceStatus').hasAttribute('data-failed'))
 attachList()
 const check=$('checkReview')
 if(check){
  const serial=sequence
  check.onclick=async()=>{
   if(serial!==sequence)return
   check.disabled=true
   referenceStatus('Checking the Lean reference…')
   request?.abort()
   const current=request=new AbortController()
   try{
    await fetchTerm(s.id,t,current.signal)
    if(serial===sequence&&request===current)referenceStatus('Compiled in Lean, and matched to the archive.')
   }catch{
    if(serial===sequence&&request===current)referenceStatus('The Lean reference could not be checked.',true)
   }finally{
    check.disabled=false
   }
  }
 }
 const form=$('form')
 form.onsubmit=event=>{
  event.preventDefault()
  const message=form.querySelector('[role=status]')
  const reviewer=form.elements.reviewer.value.trim(),reason=form.elements.reason.value.trim()
  const status=form.elements.status.value
  if(!reviewer||!reason||!statuses.includes(status)){
   message.textContent='Enter a reviewer, verdict and reason.'
   return
  }
  if(key()!==initialKey||!$('referenceStatus')){
   message.textContent='The selected link changed. Reopen the review from the intended passage.'
   return
  }
  try{
   saveReview({...target,reviewer,status,reason,key:initialKey,url:location.hash||'#'+new URLSearchParams(s),inspectedPath})
  }catch{
   message.textContent='Unable to save on this browser. Your draft is still here.'
   return
  }
  $('dialog').close()
  render()
 }

}
function written(){
 if(!c.cites)return ''
 let refs=Object.entries(c.cites),uses=c.used||[]
 if(!refs.length&&!uses.length&&!c.proof&&c.status!=='open')return ''
 let q=c.proof&&config.pdf!==false?action((c.assembled?'See synthesis':'Read proof')+' · L'+c.proof[0],'data-written'):c.status==='open'?'<p>Open conjecture. The linked proofs use additional assumptions.</p>':''
 return '<details class="written"><summary>Article references</summary>'+q+
 refs.map(([j,line])=>statement(s.book,+j)+'<small>Source L'+line+'</small>').join('')+
 (uses.length?'<h4>Used in</h4>'+uses.map(j=>statement(s.book,j)).join(''):'')+
 '<p>References in the written argument. '+(remarks.references?e(remarks.references)+' ':'')+'A citation may provide context. Use the proof term for compiled uses.</p></details>'
}
// How the result meets the text: the kind of link, and the way to the passage. The verdict on it is said once, below.
function whereLine(){
 const marks=anchors(s.id).filter(el=>!s.phrase||isSelected(el)),linkedTo=linkedClauses(),many=linkedTo.length
 const kind=marks.length?[...new Set(marks.map(m=>linkRole(m,s.id)))].join(' / ')+' · ':''
 return '<p class="where">'+kind+action('Show in the text ↗','data-locate="'+s.id+'"'+(many===1?' data-passage-key="'+linkedTo[0].key+'"':''))+(many>1?' · '+action(many+' passages','data-passages'):'')+'</p>'
}
// Read binders from the compiled type, never from a colon in the source file.
// Each label leads to the full occurrence, including implicit arguments.
function statementOutline(z){
 const pairs=readerInputs(z,t.sha).rows
 let node=z.type,path='type',rows='',count=0
 function part(label,route){
  return '<button class="typePart" data-route="'+route+'"><span>'+e(label)+'</span><code>'+e(preview(z,route))+'</code></button>'
 }
 while(z.kind[node]===7&&count<16){
  const binder=z.payloads[node].binderName
  const pair=pairs.find(x=>x.statement===path)
  rows+='<div class="inputRow">'+part(binder&&binder!=='_'?binder:'Input '+(count+1),path+'/domain')+
   (pair?'<button data-uses="'+pair.proof+'">Find uses</button>':'')+'</div>'
  path+='/body'
  node=z.children[node][1]
  count++
 }
 const more=z.kind[node]===7
 return '<div class="typeOutline">'+(rows?'<details class="inputGroup"><summary>Inputs · '+count+(more?'+':'')+'</summary>'+rows+'</details>':'')+
  part(more?'Remaining type':'Conclusion',path)+
  '<small>Compiled type preview. Select a row for the exact term.'+
  (rows.includes(' *')||preview(z,path).includes(' *')?' * The preview did not verify the interpretation of an operator.':'')+'</small></div>'
}
function proof(scope){
 const history=notes(s.id,s.clause)
 let html=(s.view==='read'&&scope?scope.html:'')+'<h3 '+(c.title===t.title?'hidden':'')+' aria-live="polite">'+e(t.title)+'</h3>'+
  (s.view==='read'?'<p class="scope">'+e(t.scope)+'</p>':'')+(s.view==='tree'?'':whereLine())+
  '<div class="tabs">'+[['read','Overview'],['lean','Source'],['tree','Trace']].map(([id,title])=>action(title,'data-view="'+id+'"',s.view===id?'active':'')).join('')+'</div>'
 if(t.name==='JacobiConcrete.open_and_edge_Q_positive'&&$('reader').querySelector('[data-sign]')){
   html+='<div class="why"><small>One lemma, two calls</small>'+
    '<p>The interior uses p₀ &lt; p &lt; p₁. The edge needs 2E &lt; K at p₁.</p>'+
    action('Compare both calls →','data-sign')+'</div>'
 }
 if(s.view==='read'){
   const outline=mathematicalOutline(packet,t.sha)
   html+=(s.peek?outline.replace('class="mathOutline" open','class="mathOutline"'):outline)+statementOutline(packet)+'<div class="inputTrace" id="statementInputs"></div>'
   html+=stepGuide(packet,t)
   if(s.id===842&&readingPath().at(-1)?.pair)html+=action('Return to the crossing argument →','data-caller')
   if(!scope&&s.clause!=='cut')html+=clauseGuide(s.clause)
   if(s.clause==='root'||s.clause==='time')html+=rootButton
   if(s.clause==='branches')html+=branchButton
   if(s.clause==='extrema')html+=extremaButton
   if(s.clause==='continuity'&&s.id===590)html+=continuityButton
   html+=kernelStep(t,packet)
   if(clauseMark('expansion'))html+=crossingStep(packet,t,s.clause)
   if(s.clause==='cut')html+=cutStep(packet,t)
 }else if(s.view==='lean'){
   html+='<div class="sourceHead"><code>'+e(t.name)+'</code><a href="lean/'+e(t.module.split('.').at(-1))+'.lean" target="_blank">'+e(t.module)+' · L'+t.line+' ↗</a></div>'+
    '<pre>'+e(packet.lean)+'</pre><details class="scopeNote"><summary>Scope of this result</summary><p>'+e(t.scope)+'</p></details>'
 }else{
   html+='<div id="finder"></div>'+whereLine()
 }
 for(const rec of history){
  html+='<p>'+e(rec.status)+' · '+e(rec.reviewer)+' · '+e(rec.reason)+'</p>'
  if(rec.inspectedPath)html+=action('Position saved with review →','data-route="'+e(rec.inspectedPath)+'"')
 }
 let more='<div class="why"><small>Archived reference'+foldBranchLabel(t,packet,t.path)+'</small><p>'+e(index.has(t.dep)?terms[index.get(t.dep)].title:t.dep)+'</p>'+action('Inspect occurrence →','data-route="'+t.path+'"')+'</div>'
 more+='<details><summary>Source, hashes and limits</summary><p>'+(config.lean?'Lean '+e(config.lean)+' · m':'M')+'atched the referenced constant at the recorded path in the archived theorem body. This does not certify the surrounding prose or discharge additional hypotheses.</p><code>'+e(t.name)+'<br>'+e(t.path)+'<br>→ '+e(t.dep)+'</code><p>'+e(t.module)+' · L'+t.line+'</p><small>Compiled object SHA-256</small><code>'+t.hash+'</code><small>Expression packet SHA-256</small><code>'+t.sha+'</code><small>Article SHA-256</small><code>'+b.sha+'</code></details>'
 for(let side of ['value','type']){
   let list=Object.entries(t.links[side])
   if(list.length)more+='<details><summary>Indexed '+(side==='value'?'proof':'type')+' references · '+list.length+'</summary>'+list.map(([id,path])=>termRow(+id)+action('Show use'+foldBranchLabel(t,packet,side+path),'data-route="'+side+path+'"')).join('')+'</details>'
 }
 let users=terms.flatMap((x,i)=>s.id in x.links.value?[i]:[])
 if(users.length)more+='<details><summary>Used by · '+users.length+'</summary>'+users.map(i=>termRow(i)).join('')+'</details>'
 html+='<details class="technical"><summary>Technical details</summary>'+axiomPanel+more+action('Exact text it is linked to ↗','data-quote')+' '+(s.focus!=='claim'?action('Return to statement','data-main'):action('Locate proof line','data-proof'))+'</details>'
 return html
}
function textEvidence(){
 let other=books.find(a=>t.source===a.file)
 modal('Manuscript evidence','<h3>'+e(c.title)+'</h3><p>'+e(c.scope)+'</p><p>'+e(t.source)+' · line '+t.at+' · '+e(t.claim)+'</p><pre><mark>'+e(t.quote)+'</mark></pre>'+locations[s.id].filter(([i,j])=>i!==s.book||j!==s.claim).map(([i,j])=>action('Also linked to '+e(books[i].claims.concat(books[i].passages)[j].title),'data-cross="'+i+','+j+'"')).join('')+'<h3>'+e(t.title)+'</h3><p>'+e(t.scope)+'</p><p>Lean occurrence replayed · Human judgment · '+e(verdict(s.id,s.clause))+'</p>'+action('Review this correspondence','data-review')+'<p>'+e(remarks.marker||'The page marker uses nearby typesetting coordinates.')+' The excerpt above is exact.</p><a href="'+other.file+'" download>Download the pinned TeX</a><p>'+other.sha+'</p>'+termRow(s.id))
}
function choosePage(x){select(s.book,b.claims.concat(b.passages).indexOf(x))}
async function retryReference(){
 const checking=render()
 const current=sequence
 await checking
 if(sequence===current)$('proof').querySelector('button')?.focus({preventScroll:true})
}
async function render(requestedReview,tabScroll,passage){
 cancelSelection()
 let serial=++sequence
 const keep=!!passage
 manuscript.loading()
 if(!keep&&tabScroll===undefined)diagram.clear('Reading proof…')
 request?.abort()
 request=null
 const samePacket=tabScroll!==undefined||passage?.same?packet:null
 packet=null
 $('inspect').hidden=true
 const params=new URLSearchParams(location.hash.slice(1))
 const args=Object.fromEntries(params)
 let pinned
 const header=document.querySelector('body > header')
 if(params.has('anchor')){
  if($('dialog').open)$('dialog').close()
  main.style.display=header.style.display='none'
  const notice=$('citationNotice')||document.createElement('section')
  notice.id='citationNotice'
  notice.className='paperInner'
  notice.setAttribute('role','status')
  notice.textContent='Checking citation…'
  document.body.prepend(notice)
  try{
   pinned=await citation.resolve(params)
   if(serial!==sequence)return
  }catch{
   if(serial!==sequence)return
   notice.setAttribute('role','alert')
   notice.innerHTML='<h1>Citation unavailable</h1><p>The saved article, supporting files or Lean position could not be matched. Check the edition and the complete link.</p><a href="#">Open the current edition →</a>'
   return
  }
 }
 if($('citationNotice')){
  $('citationNotice').remove()
  main.style.removeProperty('display')
  header.style.removeProperty('display')
 }
 s={book:+args.book||0,claim:args.claim==null?0:+args.claim,id:+args.id,mode:args.mode||(args.route||args.explore||args.refs?'geometry':'article'),format:args.format||(!params.size&&config.pdf!==false?'full':'read'),view:args.view||'read',route:args.route||'',focus:args.focus||'claim',explore:/^[0-3]$/.test(args.explore)?args.explore:'',refs:config.references&&args.refs==='1'&&(/^[0-3]$/.test(args.explore)||phone.matches)?'1':'',fact:args.refs==='1'&&/^[\w.-]{1,80}$/.test(args.fact)?args.fact:''}
 for(const k of ['figure','at','figpin'])if(args[k])s[k]=args[k]
 if((serial===1||main.dataset.mode==='article')&&(s.mode==='lean'||(s.mode==='geometry'&&args.route))&&args.view)panel('evidence')
 if(['verify','paper'].includes(args.layout)&&['geometry','lean'].includes(s.mode)){
  s.layout=args.layout
  if(!args.view&&s.layout==='verify')s.view='lean'
  if(main.dataset.expanded!==s.layout)panel(s.layout==='verify'?'evidence':'article')
 }
 if(args.peek==='1'&&!pinned&&s.format==='read'&&(s.layout==='paper'||s.mode==='article')){
  s.peek='1'
  showCoverage=true
 }
 main.classList.toggle('peeking',!!s.peek)
 deferredProof=!s.peek&&s.layout==='paper'&&!pinned&&!args.explore&&s.focus==='claim'&&s.format==='read'
 displayPane(s.layout)
 b=books[s.book]||books[0];s.book=books.indexOf(b)
 let all=b.claims.concat(b.passages)
 if(!all[s.claim])s.claim=story[s.book].start
 c=all[s.claim]
 if(!c.ids.includes(s.id))s.id=c.ids.find(k=>terms[k].name.endsWith('.'+preferred[s.book]))??c.ids[0]
 t=forClaim(b,c,terms[s.id],s.id)

 if(s.mode==='article'||(s.mode!=='geometry'&&main.dataset.panel==='map'))panel('article')
 else panel(main.dataset.panel)
 if(!['geometry','article','lean'].includes(s.mode))s.mode='geometry'
 $('book').value=s.book;document.querySelector('main').dataset.mode=s.mode
 document.querySelectorAll('[data-mode]').forEach(x=>x.classList.toggle('active',x.dataset.mode===s.mode))
 if(s.explore){switchLeft(false);chooseMap(true)}
 else if(args.map==='pyramid'||args.map==='argument')chooseMap(args.map==='pyramid')
 if(!t)diagram.clear('No Lean result is linked to this passage. The pyramid shows its place in the manuscript.')
 if(phone.matches&&s.mode==='geometry')panel(main.dataset.panel)
 chapter=groupFor(s.book,s.claim)
 let group=story[s.book].groups[chapter],at=tour.findIndex(([i,j])=>i===s.book&&j===s.claim)
 const outlineKey=s.book+'-'+s.claim
 if($('outline').dataset.key!==outlineKey){
  $('outline').dataset.key=outlineKey
  $('outline').innerHTML=outline()
  $('outline').scrollTop=0
  let picked=$('outline').querySelector('.chosen')
  if(picked)$('outline').scrollTop=Math.max(0,picked.offsetTop-110)
 }
 if(deferredProof||s.peek)map?.pause()
 else if(!passage?.same&&tabScroll===undefined)updateGeometry(serial,all)
 // Keep enough room for the visible tab bar while reloading a packet.
 $('content').style.minHeight=tabScroll?($('evidence').clientHeight+tabScroll)+'px':''
 $('content').replaceChildren()
 $('step').replaceChildren()
 let primary=!!t&&s.focus==='proof',source=primary?books.find(x=>x.file===t.source):b
 let position=s.focus==='written'&&c.proof?c.proof[1]:primary?t.spot:c.spot
 const firstPage=s.format==='full'&&s.focus==='claim'
 let pageKey=source.file+position.join('-')+(firstPage?'-start':'')
 if(config.pdf===false){s.format='read';s.focus='claim'}
 let reflow=s.format==='read'&&c.kind!=='passage'&&s.focus==='claim'
 $('reading').classList.toggle('flow',reflow)
 main.classList.toggle('completePaper',firstPage&&config.pdf!==false)
 $('compare').disabled=!b.claims.length
 const caller=readingPath().at(-1)
 const back=$('returnPath')
 back.hidden=!caller||books[caller.book]?.sha!==caller.edition
 if(!back.hidden){
  const sourceClaim=books[caller.book].claims[caller.claim]
  back.innerHTML=action('← Return to '+e(sourceClaim.number+' · '+sourceClaim.title),'data-caller')
 }
 $('format').textContent=reflow?'Full page':firstPage?'Indexed passages':'Reading view'
 $('format').disabled=c.kind==='passage'
 // An atlas may come without the article's PDF.
 $('format').hidden=$('pdf').hidden=config.pdf===false
 $('pdf').href=source.file.replace('.tex','.pdf')+'#page='+position[0]
 // A PDF with the ideas, the article and Lean side by side, when the edition carries one. It opens at this statement.
 const copy=config.review?.[source.file]
 $('reviewCopy').hidden=!copy
 if(copy)$('reviewCopy').href=copy.file+(c.kind==='passage'?'':'#nameddest=claim'+s.claim)
 $('coverage').disabled=true
 if(reflow){
  // Keep the static section visible during asynchronous guide preparation.
  const mount=()=>manuscript.mount(b,s.book,s.claim,story[s.book],keep)
  let key=s.book+'-'+s.claim
  if(!keep)mount()
  const newArticle=!!pinned||$('reader').dataset.key!==key||$('reader').hasAttribute('data-pinned')
  if(newArticle){
    $('reader').dataset.key=''
    if(!keep)$('reader').textContent='Loading argument…'
    const {fragment,lines,problem,htmlHash}=pinned?.article??passage?.article??await checkedFragment(b,c,key)
    if(serial!==sequence)return
    if(problem){
     if(keep)mount()
     diagram.clear('Article unavailable.')
     return unavailableEdition(problem,lines)
    }
    const [edition,guide,winding,clock,kernel,rotation,slope]=await Promise.all([
     matchesEdition(fragment,lines,b,c.id),foldGuide(s.book,s.claim,fragment,lines,books),
     windingGuide(b,s.claim,terms,history.state?.origin?.windingWindow??caller?.windingWindow),
     clockGuide(b,c,fragment,terms,history.state?.origin?.sliceHeight??caller?.sliceHeight),
     kernelGuide(b,c,fragment,terms[155]),
     rotationGuide(b,c,fragment,terms,history.state?.origin?.turns??caller?.turns),
     slopeGuide(b,c,fragment,terms)
    ])
    if(clock||winding)await attachInversionReviews(clock||winding,b,terms,lines)
    if(serial!==sequence)return
    if(keep)mount()
    $('reader').dataset.key=key
    let idea=steps[c.id]||group[2]
    $('reader').innerHTML='<div class="paperInner"><div class="kicker">'+e(story[s.book].title)+' &nbsp; / &nbsp; '+c.number+'</div><h1>'+e(c.title)+'</h1><p class="question">'+e(story[s.book].question)+'</p><div id="callerUse"></div><p class="guide">'+e(idea)+'</p><button class="strategy" data-strategy>'+(terms.length?'Proof strategy &amp; references':'Reading guide')+' →</button> <button class="strategy" data-evidence>Article evidence →</button><div class="legend">'+reportButton()+'<button data-list>'+e(level(c))+' ↗</button><span>Linked</span><span>Selected</span>'+(config.guides&&c.id==='thm:first'?'<span>Conditional</span><span>Related</span>':'')+'</div><div class="prose">'+fragment+'</div><div class="continue">'+(t?action('See Lean evidence','data-mode="lean"'):'')+action('Next argument →','data-next')+'</div></div>'
    const foot=$('reader').querySelector('.continue')
    if(!config.guides)for(const button of $('reader').querySelectorAll('button.strategy'))foot.append(button)
    $('reader').toggleAttribute('data-pinned',!!pinned)
    currentFragment=fragment
    citation.button($('reader').querySelector('.continue'),modal,s.book,s.claim,fragment)
    if(pinned&&s.mode==='article')$('reader').querySelector('.kicker').append(' · Citation matched')
    annotateClaim($('reader').querySelector('.prose'),c,terms,lines,edition,htmlHash,b.sha)
    attachReversal($('reader').querySelector('.prose'),reviewSupport,c,terms)
    attachRates($('reader').querySelector('.prose'),reviewSupport,b,c,s.book,terms,modal,citation)
    attachRecords($('reader').querySelector('.prose'),reviewSupport,b,c,s.book,terms,modal,citation)
    attachChange($('reader'),c,terms)
    attachDetections($('reader'),c,terms)
    attachRounding($('reader'),config,terms,b,c)
    attachSubsets($('reader'),c,terms)
    const legend=$('reader').querySelector('.legend')
    showWorkedSteps(legend,s.book,s.claim)
    articleHypotheses(legend,s.book,s.claim,books,terms,{currentReport,replayRow,readingNotes,
     review:args=>reviewPremise({books,terms,modal,replayRow,...args})})
    if(clauseMark('continuity')){
     const guides=document.createElement('div')
     guides.className='guides'
     guides.setAttribute('role','group')
     guides.setAttribute('aria-label','Proof guides')
     guides.innerHTML=rootButton+continuityButton+branchButton+extremaButton
     const labels=['First root','Continuity','Branches','Extrema']
     for(const [i,button] of [...guides.children].entries()){
      button.title=button.textContent.replace(' →','')
      button.textContent=labels[i]
     }
     $('reader').querySelector('.strategy').after(guides)
    }
    const pathGuide=guide||incidenceGuide(s.book,s.claim,books,terms)
    if(pathGuide)$('reader').querySelector('.legend').insertAdjacentHTML('beforebegin',pathGuide)
    if(clock)$('reader').querySelector('.legend').before(clock)
    if(slope)$('reader').querySelector('.legend').before(slope)
    if(kernel)$('reader').querySelector('.legend').before(kernel,rankGuide(c,terms))
    if(rotation)$('reader').querySelector('.legend').before(rotation)
    if(winding)$('reader').querySelector('.legend').before(winding)
    if(clauseMark('expansion'))attachCrossing($('reader'))
  }
  if(keep&&!newArticle)mount()
  $('callerUse').innerHTML=useInCaller(back.hidden?null:caller,c)
  const clause=args.clause||undefined
  if(args.phrase&&anchors(s.id).some(el=>el.dataset.links===args.phrase&&el.dataset.clause===clause)){
   s.phrase=args.phrase
   if(args.fragment?.startsWith('formula-')){
    const [key,pick]=args.fragment.split('-pick-')
    const formula=anchors(s.id).find(el=>el.dataset.query===key&&el.dataset.links===args.phrase)
    if(formula&&!sourceLocation(formula)){
     const check=selection=new AbortController()
     await resolveFormula(formula,terms,check.signal,s.id,samePacket)
     if(serial!==sequence||check.signal.aborted)return
    }
    if(formula&&pick!==undefined&&/^\d+$/.test(pick))pickCandidate(formula,Number(pick))
   }
   if(args.fragment&&anchors(s.id).some(el=>el.dataset.links===s.phrase&&el.dataset.fragment===args.fragment&&(sourceLocationFor(el,s.id)||candidateLines(el).length))){
    s.fragment=args.fragment
    showCoverage=true
   }
   if(clause)s.clause=clause
  }
  $('coverage').disabled=false
  paint()
  manuscript.ready(keep)
  land()
  if(history.state?.origin)panel('article')
  const restored=restoreCitation($('reader'),s.book,s.claim,b.sha)
  passage?.restore()
  if(!keep&&newArticle&&!restored&&s.fragment){
   const selected=anchors(s.id).find(isSelected)
   if(selected){
    const stream=$('stream')
    stream.scrollTop+=selected.getBoundingClientRect().top-stream.getBoundingClientRect().top-stream.clientHeight*.4
   }
  }
  if(!keep&&newArticle&&!restored&&s.clause)clauseMark(s.clause).scrollIntoView({block:'center'})
  readKey=''
 }else if(pageKey!==readKey){
  readKey=''
  try{
   const {read}=await import('./paper.js')
   if(serial!==sequence)return
   await read(source,position,x=>select(books.indexOf(source),source.claims.concat(source.passages).indexOf(x)),firstPage)
  }catch{
   if(serial!==sequence)return
   return unavailableEdition('The full page could not be matched to the archived PDF and source.')
  }
  if(serial!==sequence)return
  readKey=pageKey
 }
 if(!reflow){
   $('coverage').disabled=firstPage
   $('coverage').setAttribute('aria-pressed','false')
 }
 if(args.compare==='1'&&reflow&&!$('articleReview')){
  const url=new URLSearchParams(location.hash.slice(1))
  url.delete('compare')
  history.replaceState(history.state,'','#'+url)
  compare()
 }
 if(args.locate==='yes'||args.locate==='clause'){
   const url=new URLSearchParams(location.hash.slice(1));url.delete('locate')
   history.replaceState(history.state,'','#'+url)
   reveal()
 }
 if(deferredProof)return
 if(s.mode==='article'&&!s.peek){
  $('step').innerHTML=t?'<small id="referenceStatus">Reference not checked in article mode.</small>':'<small>No Lean theorem is linked to this statement.</small>'
  return
 }
 const special=c.status==='open'?'Open conjecture':c.status==='conditional'?'Conditional on the conjecture':''
 $('step').innerHTML='<div class="sectionTitle"><h2>'+e(c.title)+'</h2>'+
  action('Next','data-next aria-label="Next claim"')+
  action('Expand Lean','data-enlarge="verify"','enlarge')+'</div>'+
  (special?'<p class="special">'+special+'</p>':'')
 showFigure(s.book,s.claim,args)
 // The article shows the idea above the statement; the full page and a passage do not.
 const idea=!reflow&&s.claim<b.claims.length?'<details class="idea"><summary>'+e(group[1])+'</summary><p>'+e(steps[c.id]||group[2])+'</p></details>':''
 if(!t){
  $('content').innerHTML='<p><b>No Lean theorem is linked to this statement.</b> Inspect its sources and assumptions under Article evidence in the reading view.</p><details class="idea" open><summary>'+e(group[1])+'</summary><p>'+e(steps[c.id]||group[2])+'</p></details>'+written()
  return
 }
 const linked=s.phrase?s.phrase.split(',').map(Number):c.ids
 const judged=verdict(s.id,s.clause),open=['Needs review','Unreviewed'].includes(judged)
 const marks=anchors(s.id).filter(el=>!s.phrase||isSelected(el))
 $('content').innerHTML='<div id="proof">Checking expression packet…</div>'+
  '<details class="verdict"><summary>Check correspondence</summary><p role="status" id="referenceStatus">Checking the Lean reference…</p><p>'+(open?(judged==='Needs review'?'Marked as needing review: ':'')+'Nobody has judged in this browser whether it says the same as the text.':'Does it say the same as the text? '+e(judged)+'.')+'</p>'+action(open?'Confirm or dispute':'See or add a judgment','data-review')+'</details>'+
  witness(linked).outerHTML+
  reportButton()+'<details class="about"><summary>What Lean covers in this statement</summary><p>'+e(c.scope)+'</p>'+action(reviewSummary(clauseRows())+' ↗','data-list')+'</details>'+idea+written()
 if(s.phrase){
  passagePreview(marks)
  if(s.view==='read')passageReviews($('witness'),b,c,new Set(linked.map(id=>terms[id].name)),s.clause,reopenPosition)
 }
 if(tabScroll===undefined&&s.mode!=='article'&&s.view==='tree'&&args.route&&!args.locate&&!history.state?.origin)panel('evidence')
 if(tabScroll===undefined)showEvidence()
 request=new AbortController()
 try{
  if(passage?.result?.error)throw passage.result.error
  let z=samePacket??passage?.result??pinned?.packet??await fetchTerm(s.id,t,request.signal)
  if(sequence!==serial)return
  packet=z
  if(s.mode==='geometry'&&!s.layout&&!pyramid&&!samePacket)diagram.show(z,s.route)
  referenceStatus('Compiled in Lean, and matched to the archive.')
  const scope=s.clause&&clauseScope(s.clause,s.id,z,t)
  $('proof').innerHTML=proof(scope);$('proof').dataset.ready=''
  $('content').append($('proof').querySelector('.technical'))
  if(scope&&args.returnScope==='yes'){
   const button=$('proof').querySelector('[data-statement]')
   button?.focus({preventScroll:true})
   button?.scrollIntoView({block:'nearest'})
  }
  if(clauseMark('cut'))$('proof').querySelector('.cutSteps')?.after(cutConverse())
  showAxioms($('content').querySelector('.axioms'),t.name,indexDigest)
  showReplay($('content').querySelector('.axioms'),s.id,t,z)
  if(args.reviewInput||args.replay)$('content').querySelector('.technical').open=true
  if(args.reviewInput){
   const evidence=$('replayReport')?.dataset??config.replayEvidence
   if(evidence?.sha256===args.reviewInput&&s.id===+args.id&&s.book===+args.book&&s.claim===+args.claim){
    const guide=args.guideKey===undefined?null:{key:args.guideKey,passage:Number(args.passage),start:Number(args.start),end:Number(args.end)}
    reviewPremise({books,terms,modal,replayRow,book:s.book,claim:s.claim,id:s.id,route:s.route,guide})
   }else modal('Review unavailable','The selected hypothesis belongs to a different edition or report.')
  }
  if($('statementInputs'))inputPanel($('statementInputs'),z,t.sha)
  if($('statementInputs'))marginGuide($('statementInputs').parentElement,z,t,args.comparison==='yes')
  const stepsHere=proofSteps(z,t)
  let stepPositions=[]
  if(stepsHere&&reflow){
   const lines=await checkedSource(b)
   if(sequence!==serial)return
   stepPositions=stepTargets(z,t,s.id,b,s.claim,lines)
  }
  const savedStep=args.step||args.cusp
  if(s.view==='read'&&!history.state?.origin&&stepPositions.some(item=>item.path===savedStep))panel('evidence')
  restoreStep($('proof'),z,t,savedStep,stepPositions)
  if($('finder')||s.view==='lean'){
   let annotations,premises,positions=[]
   try{
    if(reflow&&$('reader').querySelector('.incidence')){
     const lines=await checkedSource(b)
     if(sequence!==serial)return
     premises=premisePositions(z,t,b,lines)
     if(premises)positions=premises.targets
    }
    if(clauseMark('root'))annotations=guideLinks(z,t,s.id,b)
    if(s.book===1&&reflow&&[3,4].includes(s.claim)&&$('reader').querySelector('.foldPath')){
     const lines=await checkedSource(b)
     if(sequence!==serial)return
     annotations=guideLinks(z,t,s.id,b,lines)
    }
    if(s.book===2&&reflow)positions=inversionPositions($('reader'),z)
    if(stepsHere)positions=stepPositions
    if(annotations)positions=[...annotations.values()].flat()
   }catch{
    // A guide mismatch must not prevent inspection of the checked term itself.
    annotations=null
   }
   if(s.view==='lean'){
    const pre=$('proof').querySelector('pre')
    explanationList(pre,positions,true)
    if(!pre.childElementCount){
     // Preserve the packet text, including whitespace, when copying source.
     pre.innerHTML=leanMarkup(packet.lean,true)
     pre.setAttribute('aria-label','Lean source. Line numbers are relative to the excerpt.')
     if(s.phrase)revealSource(marks[0])
    }
    return
   }
   const explainCrossing=clauseMark('expansion')&&crossingContext(packet,t,showGuideClause)
   const showJudgments=await judgments(config.occurrenceEvidence,indexDigest,t,packet)
   if(sequence!==serial)return
   let openingUses=!!args.uses&&s.route===args.uses
   finder($('finder'),packet,t,s.route||t.path,route=>{
    if(s.route===route)return
    s.route=route
    if(s.mode==='geometry'&&!pyramid)diagram.show(packet,route)
    const method=openingUses?'replaceState':'pushState'
    openingUses=false
    history[method]({readingPath:readingPath(),tracePrev:true},'','#'+new URLSearchParams(s))
    if(!$('finder').querySelector('.tracePrevious')){
     const back=document.createElement('button')
     back.className='tracePrevious'
     back.textContent='← Previous position'
     back.onclick=()=>history.back()
     $('finder').prepend(back)
    }
   },(context,path)=>{
    showJudgments(context,path)
    if(scope){
     const atStatement=scope.route===path
     const label=atStatement?'<b>'+e(scope.position)+'</b>':action('Locate '+e(scope.position),'data-route="'+scope.route+'"')
     context.insertAdjacentHTML('afterbegin','<div class="scopeReturn">'+label+action('Back to the selected clause ↑','data-return-scope')+'</div>')
     if(atStatement)$('finder').querySelector('.termTree .active')?.setAttribute('aria-label',scope.position)
    }
    stepContext(context,stepsHere,path,positions,requestedReview)
    if(pinned&&path===args.route&&location.hash.includes('anchor=')){
     const status=document.createElement('p')
     status.textContent='Citation matched · Claim and Lean position'
     context.prepend(status)
    }
    if(reflow)citation.button(context,modal,s.book,s.claim,currentFragment,s.id,path)
    if(reflow)traceButton(context,$('reader'),path)
    if(explainCrossing)explainCrossing(context,path)
    marginContext(context,z,t,path)
    if(caller?.kernel&&s.id===155&&context.querySelector('.kernelCall')){
     context.querySelector('.kernelCall').insertAdjacentHTML('beforeend',action('Return to the pairings →','data-caller'))
    }
    if(reflow&&$('reader').querySelector('.slopeGuide'))slopeNote(context,z,s.id,t,path,caller)
    rankNote(context,caller,stepsHere,path,$('reader').querySelector('.rankGuide'))
    rotationNote(context,s.id,t,path,caller)
    if(reflow&&$('reader').querySelector('.windingLinks'))windingNote(context,s.id,t,path)
    if(reflow&&$('reader').querySelector('[data-clock]'))clockNote(context,z,s.id,t,path)
    if(s.book===2&&reflow)reviewInversionUse($('reader'),context,z,path,requestedReview,caller,returnToCaller)
    if(premises)explainPremise(context,premises,path,requestedReview)
    callInputs(context,z,t,path,terms,index,indexDigest,request.signal,calledInputs,locations,call=>checkedCall(s.id,call))
    if(caller?.countCall&&s.id===273){
     context.insertAdjacentHTML('beforeend',action('Return to the crossing argument →','data-caller'))
    }
    requestedReview=undefined
    if(annotations)showLinks(context,annotations.get(path),reopenPosition)
    else if(annotations===null)context.insertAdjacentHTML('beforeend','<p>Guide positions unavailable for this edition.</p>')
   },positions)
   if(args.uses&&s.route===args.uses&&$('finder').querySelector('.termTree .active')?.dataset.route===args.uses)
    $('finder').querySelector('.context [data-binder-search]')?.click()
   if(tabScroll===undefined&&s.mode!=='article'){
    if($('finder').getClientRects().length){
     const note=$('finder').querySelector('.crossingContext')
     const active=$('finder').querySelector('.termTree .active')
     if(note&&active)note.scrollIntoView({block:'start'})
     if(note&&active)active.scrollIntoView({block:'nearest'})
     if(active&&scope&&s.route===scope.route&&!args.locate){
      active.focus({preventScroll:true})
      active.scrollIntoView({block:'nearest'})
     }
    }
   }
  }
 }catch(err){
  if(serial!==sequence)return
  if(!packet)diagram.clear('Lean evidence unavailable for this selection.')
  if(!packet)referenceStatus('The Lean reference could not be checked.',true)
  $('proof').innerHTML='<p role="alert">'+e(err.message)+'</p>'+action('Retry reference check','data-retry-reference')
 }finally{
  if(serial===sequence&&tabScroll!==undefined){
   // A shorter tab must still allow the old toolbar offset. Limit the
   // spacer to the heading height when the sticky bar is already at the top.
   const offset=Math.min(tabScroll,$('step').offsetHeight+10)
   $('content').style.minHeight=offset?($('evidence').clientHeight+offset-$('step').offsetHeight)+'px':''
   $('evidence').scrollTop=offset
   $('proof')?.querySelector('.tabs .active')?.focus({preventScroll:true})
  }
 }
}
document.title=config.name+' · Proof Atlas'
document.querySelector('.division').textContent=config.name
$('book').innerHTML=story.map((a,i)=>'<option value="'+i+'">'+e(part(i)+a.title)+'</option>').join('')
$('book').onchange=event=>{
 const book=+event.target.value
 if(s.format==='full')return change({book,claim:0,id:'',focus:'claim',format:'full'})
 select(book,0)
}
$('search').onclick=find;$('review').onclick=reviews;$('close').onclick=()=>$('dialog').close()
function browse(open){
 const docked=s.mode==='geometry'&&!s.layout&&(!phone.matches||main.dataset.panel==='map')
 main.classList.toggle('browsing',open&&!docked)
 $('browse').setAttribute('aria-expanded',String(open&&!docked))
 $('closeContents').hidden=!open||docked
 if(open){
  switchLeft(true)
  $('outline').querySelector('.chosen')?.focus({preventScroll:true})
 }else{
  switchLeft(previousContents)
  $('browse').focus({preventScroll:true})
 }
}
$('closeContents').onclick=()=>browse(false)
let previousContents=false
$('browse').onclick=()=>{
 const open=!main.classList.contains('browsing')
 if(open)previousContents=$('left').classList.contains('contentsOnly')
 browse(open)
}
document.addEventListener('click',ev=>{
 if(!main.classList.contains('browsing')||ev.target.closest('#browse,#closeContents,#outline summary'))return
 browse(false)
},true)
document.addEventListener('keydown',ev=>{if(!$('citationNotice')&&ev.key==='/'&&!ev.target.matches('input,textarea,select')){ev.preventDefault();find()}})
document.addEventListener('click',ev=>{
 let el=ev.target.closest('button,a[data-pick]');if(!el)return
 if(el.tagName==='A'){
  if(ev.metaKey||ev.ctrlKey||ev.shiftKey||ev.altKey)return
  ev.preventDefault()
 }
 let a=el.dataset
 if('fullPaper'in a){
  panel('article')
  return change({mode:'article',format:'full',layout:'',explore:'',focus:'claim',route:'',view:'read'})
 }
 if('coverageReport'in a)return coverageReport(b,s.claim,{modal,e,action})
 if('claimLink'in a){
  $('dialog').close()
  const claim=+a.claimLink
  if(!a.result)return select(s.book,claim)
  panel('evidence')
  return change({claim,id:+a.result,mode:'lean',format:'read',view:'read',focus:'claim',route:'',phrase:'',clause:'',explore:''})
 }
 if('witness'in a){
  const id=+a.witness
  if(s.phrase&&s.phrase.split(',').includes(a.witness))return change({id,route:''})
  if(matchMedia('(max-width:960px)').matches)return change({id,route:'',phrase:'',clause:''})
  return locate(id)
 }
 if('passages'in a)return passagePicker()
 if('passageKey'in a)return selectPassage(a.passageKey)
 if('statement'in a)return change({view:'tree',route:a.statement})
 if('returnScope'in a)return change({view:'read',route:'',returnScope:'yes'})
 if('retryEdition'in a)return render()
 if('retryReference'in a)return retryReference()
 if('caller'in a)return returnToCaller()
 if('roots'in a)return roots(modal,showGuideClause)
 if('branches'in a)return branches(modal,showGuideClause)
 if('extrema'in a)return extrema(modal,showGuideClause)
 if('continuity'in a)return continuity(modal,showGuideClause)
 if('evidence'in a)return articleEvidence()
 if('strategy'in a)return modal('Proof strategy · '+c.number,strategy(b,c,story[s.book],story[s.book].groups[chapter],steps,e,!!clauseMark('root')))
 if('sign'in a)return inspectSign()
 if('showPremise'in a){
  panel('article')
  const guide=$('reader').querySelector('.incidence')
  guide.open=true
  guide.querySelector('[data-premise]').focus({preventScroll:true})
  guide.querySelector('[aria-current]').scrollIntoView({block:'center'})
  return
 }
 if('premise'in a){
  panel('evidence')
  $('evidence').scrollTop=0
  return change({...premise(s.claim),view:'tree',mode:s.mode==='article'?'lean':s.mode,phrase:'',clause:''})
 }
 if('slope'in a){
  const trail=rememberCitation($('reader'),s.book,s.claim,b.sha,el,'#'+new URLSearchParams(s))
  panel('evidence')
  return change({...slopePosition(+a.slope),mode:s.mode==='article'?'lean':s.mode},trail)
 }
 if('clock'in a){
  const trail=rememberCitation($('reader'),s.book,s.claim,b.sha,el,'#'+new URLSearchParams(s))
  panel('evidence')
  return change({...clockPosition(+a.clock,terms),mode:s.mode==='article'?'lean':s.mode},trail)
 }
 if('clockBack'in a){
  panel('article')
  const guide=$('reader').querySelector('.clockGap')
  guide.open=true
  guide.querySelector('input').focus({preventScroll:true})
  guide.querySelector('svg').scrollIntoView({block:'center'})
  return
 }
 if('countCall'in a){
  const trail=rememberCitation($('reader'),s.book,s.claim,b.sha,el,'#'+new URLSearchParams(s))
  panel('evidence')
  return change({id:273,view:'tree',route:'value'+terms[273].links.value[847],phrase:'',clause:'',mode:s.mode==='article'?'lean':s.mode},trail)
 }
 if(a.showRank){
  const button=$('reader').querySelector('[data-rank-step="'+a.showRank+'"]')
  if(!button)return
  panel('article')
  button.closest('details').open=true
  button.focus({preventScroll:true})
  button.scrollIntoView({block:'center'})
  return
 }
 if(a.rankStep){
  const step=rankStep(a.rankStep,terms)
  if(!step||!c.ids.includes(step.id))return
  const trail=rememberCitation($('reader'),s.book,s.claim,b.sha,el,'#'+new URLSearchParams(s))
  panel('evidence')
  return change({id:step.id,view:'tree',route:step.route,phrase:'',clause:'',mode:s.mode==='article'?'lean':s.mode},trail)
 }
 if(a.rotation||a.kernel||'pair'in a){
  const id='pair'in a?842:a.kernel?155:Number(a.rotation)
  const route='pair'in a?'':a.kernel==='7'?'value'+'/body'.repeat(14)+'/arg'+'/fn'.repeat(6):terms[id].path
  const trail=rememberCitation($('reader'),s.book,s.claim,b.sha,el,'#'+new URLSearchParams(s))
  panel('evidence')
  return change({id,view:'pair'in a?'read':'tree',route,phrase:'',clause:'',mode:s.mode==='article'?'lean':s.mode},trail)
 }
 if(a.winding){
  const target=windingPosition(+a.winding)
  const trail=rememberCitation($('reader'),s.book,s.claim,b.sha,el,'#'+new URLSearchParams(s))
  panel('evidence')
  return change({...target,route:terms[target.id].path,mode:s.mode==='article'?'lean':s.mode},trail)
 }
 if(a.showWinding){
  panel('article')
  const guide=$('reader').querySelector('.winding')
  guide.open=true
  guide.querySelector('select').focus({preventScroll:true})
  guide.querySelector('.window').scrollIntoView({block:'center'})
  return
 }
 if(a.fold){
  const [book,claim]=a.fold.split(',').map(Number)
  return detour(book,claim,el)
 }
 if('detour'in a){
  $('dialog').close()
  return detour(s.book,+a.detour)
 }
 if(a.pick&&el.closest('.prose')){
  const [book,claim]=a.pick.split(',').map(Number)
  if(book!==s.book||claim!==s.claim)return detour(book,claim,el)
 }
 if(a.panel)return panel(a.panel)
 if('review'in a)return reviews()
 if('intro'in a)return intro()
 if('quote'in a)return textEvidence()
 if('list'in a)return coverageList()
 if('testCrossing'in a){
  panel('article')
  $('crossing').open=true
  $('crossing').querySelector('summary').focus({preventScroll:true})
  $('crossing').scrollIntoView({block:'start'})
  return
 }
 if('cutCite'in a){
  const cite=[...$('reader').querySelectorAll('.proof .citation')].find(x=>x.textContent==='[Sachkov 2010, Theorem 3.3]')
  if(!cite)return
  panel('article')
  cite.tabIndex=-1
  cite.focus({preventScroll:true})
  cite.scrollIntoView({block:'center'})
  return
 }
 if(a.openClause){
  $('dialog').close()
  const mark=clauseMark(a.openClause)
  const id=Number(a.locate||mark.dataset.links.split(',')[0])
  showCoverage=true
  mark.scrollIntoView({block:'center'})
  if(matchMedia('(max-width:960px)').matches)panel('evidence')
  if(s.id===id&&isSelected(mark)&&s.view==='read'&&s.mode!=='article'){paint();return showEvidence()}
  return change({id,phrase:mark.dataset.links,clause:a.openClause,view:'read',route:'',mode:s.mode==='article'?'lean':s.mode})
 }
 if('locate'in a){$('dialog').close();return locate(+a.locate,!!el.closest('#modal'))}
 if(!Object.keys(a).length)return
 $('dialog').close()
 if('return'in a)location.hash=a.return
 if(a.cross){const [book,claim]=a.cross.split(',').map(Number);change({book,claim,focus:'claim',format:'read',locate:'yes'})}
 if(a.pick)select(...a.pick.split(',').map(Number))
 if('term'in a)openTerm(+a.term)
 if(a.enlarge)return resizePane(a.enlarge)
 if('mode'in a){
  if(a.mode==='article'&&s.format==='full')return
  if(s.format==='full'&&a.mode!=='article'){
   const claim=nearbyClaim()
   panel(a.mode==='geometry'?'map':'evidence')
   return change({mode:a.mode,claim,id:b.claims[claim]?.ids[0]??'',format:'read',view:'lean',layout:'',focus:'claim',route:'',explore:''})
  }
  if(phone.matches&&s.mode==='geometry'&&a.mode!=='article'&&!s.layout){
   panel(a.mode==='geometry'?'map':'evidence')
   return
  }
  panel(a.mode==='geometry'?'map':a.mode==='lean'?'evidence':'article')
  if(a.mode==='article'){
   document.body.classList.remove('showTools','marked')
   showCoverage=false
   el.blur()
   if(s.mode==='article'&&$('reading').classList.contains('flow')&&$('reader').querySelector('.legend'))paint()
  }
  change({mode:a.mode,layout:'',explore:'',refs:'',fact:'',...(a.mode==='lean'&&s.mode==='article'?{view:'lean'}:{}),...(a.mode==='article'?{view:'read',route:'',clause:'',phrase:''}:{})})
 }
 if('backStep'in a)return change({view:'read',route:'',step:a.backStep})
 if('backComparison'in a)return change({view:'read',route:'',comparison:'yes'})
 if('view'in a){
  if(a.view===s.view)return
  return change({view:a.view},readingPath(),$('evidence').scrollTop)
 }
 if(a.uses){
  panel('evidence')
  return change({route:a.uses,view:'tree',uses:a.uses})
 }
 if('route'in a)change({route:a.route,view:'tree'})
 if('main'in a)change({focus:'claim'})
 if('written'in a||'proof'in a||'main'in a)panel('article')
 if('written'in a)change({focus:'written'})
 if('proof'in a)change({focus:'proof'})
 if('next'in a){
  let i=tour.findIndex(([book,claim])=>s.book===book&&s.claim===claim)
  if(i>=0)select(...tour[(i+1)%tour.length])
  else select(s.book,(s.claim+1)%(b.claims.length+b.passages.length))
 }
})
$('format').onclick=()=>{
 if(s.format==='full')return select(s.book,nearbyClaim())
 change({format:$('reading').classList.contains('flow')?'pdf':'read',focus:'claim'})
}
window.onhashchange=()=>{
 // A guide belongs to the manuscript that opened it.
 if($('dialog').open&&$('modal').querySelector('#roots,#continuity,#branches,#extrema,#foldSign'))$('dialog').close()
 render()
}
// Before this line a tap would have been lost.
document.body.inert=false
render()
}
