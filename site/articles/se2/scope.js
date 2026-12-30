import {searchForm,searchTree} from './scope-search.js'
const searching=new URLSearchParams(location.search).get('reconstruct')==='1'
let prompts
import {escape as e,follow,ports} from './term.js'
import {rewriteLesson,enableExplorer} from './rewrite.js'
const $=id=>document.getElementById(id)
const packet='1ae43daf253b84ff31cf7acc0dc62a012c19231b342157423b095a2f0d0623f8'
const judgments='e03b09673a4e07ab21ef509443dd7273bb9b7d416e8f3fd6b8386a733e597f34'
const pairs={
 A:['type/body/arg/arg','value/body/body/arg'],
 B:['value/body/body/fn/fn/fn/arg/fn/arg/fn/arg','value/body/body/fn/fn/fn/arg/arg/fn/arg'],
 C:['value/body/value/fn/fn/fn/arg','value/body/body/fn/fn/fn/arg/arg/fn/arg']
}
const address=path=>'root.'+path.replaceAll('/','.')
const responses={}
let z,keys,lesson
async function read(filename,expected,compressed=true){
 const response=await fetch(filename)
 const bytes=await response.arrayBuffer()
 const digest=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),b=>b.toString(16).padStart(2,'0')).join('')
 if(!response.ok||digest!==expected)throw Error('Archive mismatch in '+filename)
 if(!compressed)return JSON.parse(new TextDecoder().decode(bytes))
 return new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'))).json()
}
function resolve(path,archive){
 const {node,scope}=follow(z,path)
 const index=z.payloads[node].index
 const target=scope[index]
 const prefixes=[]
 const route=[]
 let cursor=''
 for(const field of path.split('/')){
  if(cursor)route.push(ports[z.kind[follow(z,cursor).node]].indexOf(field))
  cursor=cursor?cursor+'/'+field:field
  prefixes.push(address(cursor))
 }
 const records=archive.entries.filter(x=>x.path===address(path))
 const direct=records[0]
 const args=archive.entries.flatMap(x=>x.arguments).filter(x=>x.path===address(path))
 const record=direct||args[0]
 if(!target||z.kind[node]!==0||!record||[...records,...args].some(x=>
    x.node!==node||x.route.root!==Number(path.startsWith('value'))||
    x.route.slots.join()!==route.join()||x.typeRoot!==record.typeRoot))throw Error('Inconsistent occurrence at '+path)
 const binder=address(target.path)
 return {path,prefixes,node,index,route,binder,entry:binder+'.body',
  name:z.payloads[target.node].binderName||z.payloads[target.node].declName,
  type:direct?direct.typeText+' · primary type root '+direct.typeRoot:'Argument trace only · type root '+record.typeRoot}
}
function fields(x,i){
 const options='<option value="">Unsure</option>'+x.prefixes.map(p=>'<option>'+e(p)+'</option>').join('')
 return '<fieldset><legend>Use '+(i+1)+' · node '+x.node+' · index '+x.index+'</legend>'+
  '<code>'+e(address(x.path))+'</code><label>Slots in order<input name="route'+i+'" placeholder="Separate with spaces" pattern="[012 ]*"></label>'+
  '<label>Binder address<select name="binder'+i+'">'+options+'</select></label>'+
  '<label>First address in scope<select name="entry'+i+'">'+options+'</select></label></fieldset>'
}
function show(html){
 $('work').innerHTML=html
 const title=$('work').querySelector('h2')
 title.tabIndex=-1
 title.focus({preventScroll:true})
 title.scrollIntoView({block:'start'})
}
function ask(id){
 const pair=keys[id]
 const next={A:'B',B:'C'}[id]
 show('<h2>Pair '+id+' · Same binder?</h2><p>Proposed claim · Both uses refer to the same binder occurrence.</p>'+
  '<a href="#argument">Return to the positivity argument ↑</a><form id="answer">'+
  (searching?searchForm(prompts[id]):'<div class="uses">'+pair.map(fields).join('')+'</div>')+
  '<label>Verdict<select name="verdict" required><option value="">Choose…</option><option value="same">Same</option><option value="different">Different</option><option value="unsure">Unsure</option></select></label>'+
  '<label>What does each use contribute to the proof of 0 &lt; E?<textarea rows="4" name="explanation"></textarea></label>'+
  '<button class="primary">'+(next?'Lock answer and open pair '+next:'Lock answers and inspect evidence')+'</button></form>')
 const marked=searching?searchTree($('searchScope'),z):null
 let returns=0
 if(searching){
  const resume=$('resumeScope')
  resume.hidden=true
  $('work').querySelector('a[href="#argument"]').onclick=event=>{
   event.preventDefault()
   resume.hidden=false
   $('argument').focus({preventScroll:true})
   $('argument').scrollIntoView({block:'start'})
  }
  resume.onclick=()=>{
   resume.hidden=true
   returns++
   const current=$('scopeTree').querySelector('code')
   current.tabIndex=-1
   current.focus({preventScroll:true})
   current.scrollIntoView({block:'center'})
  }
 }
 const start=performance.now()
 $('answer').onsubmit=event=>{
  event.preventDefault()
  const data=new FormData(event.target)
  const answers=marked||pair.map((_,i)=>({
   route:Array.from(data.get('route'+i).replaceAll(' ',''),Number),
   binder:data.get('binder'+i),entry:data.get('entry'+i)
  }))
  responses[id]={answers,verdict:data.get('verdict'),explanation:data.get('explanation'),seconds:(performance.now()-start)/1000}
  if(searching){
   responses[id].returns=returns
   $('resumeScope').hidden=true
  }
  if(next)ask(next)
  else review()
 }
}
function score(pair,response){
 const same=pair[0].binder===pair[1].binder
 const correct=response.verdict===(same?'same':'different')
 const locations=pair.map((x,i)=>{
  const a=response.answers[i]
  return {route:(!searching||a.path===address(x.path))&&x.route.join()===a.route.join(),binder:x.binder===a.binder,entry:x.entry===a.entry}
 })
 const complete=correct&&locations.every(row=>Object.values(row).every(Boolean))
 return {correct,falseAcceptance:response.verdict==='same'&&!same,locations,complete,
  withinTenMinutes:complete&&response.seconds<=600,explanation:'awaiting independent grading'}
}
// These mathematical labels describe the pinned argument positions only.
const roles={
 A:['J in the endpoint E(J) of the statement','The inequality passed to the rewrite'],
 B:['J supplying ε in ε(0)','J supplying ε in ε(K)'],
 C:['J supplying strict increase','J supplying ε in ε(K)']
}
const lessons={
 A:'The statement quantifies over J. The final argument in the proof is the local inequality called “this”. The same stored variable has different meanings in those two contexts.',
 B:'Both occurrences reach past “this” to the proof input J. The first supplies the function ε on the left of ε(0) < ε(K). The second supplies that same function on the right. Only the argument changes.',
 C:'While establishing “this”, strict monotonicity comes from the outer J. The new proof is still being built. In the body, the new proof takes index zero, so J moves to index one. Its binder stays fixed.'
}
function review(){
 const scores={}
 let rows=''
 for(const [id,pair] of Object.entries(keys)){
  const r=responses[id],result=score(pair,r)
  scores[id]=result
  const same=pair[0].binder===pair[1].binder
  rows+='<section><h3>Pair '+id+' · '+(same?'Same':'Different')+' binder</h3><p>Your verdict · '+e(r.verdict)+' · '+(result.correct?'correct':'no verdict credit')+' · '+Math.round(r.seconds)+' s</p>'+
   '<p>'+lessons[id]+'</p><div class="uses">'+pair.map((x,i)=>{
    const a=r.answers[i]
    const line=(label,field,value,given)=>'<p><b>'+label+'</b> · '+(result.locations[i][field]?'matched':'your answer was '+e(given||'blank'))+'</p><code>'+e(value)+'</code>'
    return '<div><h4>Use '+(i+1)+' · '+e(x.name)+'</h4><p>'+e(roles[id][i])+'</p><small>'+e(x.type)+'</small>'+
      (searching?line('Occurrence','route',address(x.path),a.path):'')+
      line('Slots','route',x.route.join(' '),a.route.join(' '))+line('Binder','binder',x.binder,a.binder)+line('Scope begins','entry',x.entry,a.entry)+
      '<button data-inspect="'+x.path+'">Inspect use '+(i+1)+' →</button></div>'
   }).join('')+'</div><details><summary>Your explanation · ungraded</summary><p>'+e(r.explanation||'No explanation saved')+'</p></details></section>'
 }
 show('<h2>Compare your reasoning</h2><p>Locations are checked against the archive. The explanations below are editorial. Your prose needs independent review.</p>'+
 '<button id="save">Download local answers and scores</button>'+rows+'<a href="#argument">Return to the positivity argument ↑</a>')
 $('save').onclick=()=>{
  const record=searching?{version:2,interface:'scope-search-2',prompts,packet,judgments,responses,scores}:
   {version:1,interface:'scope-practice-1',packet,judgments,responses,scores}
  const link=document.createElement('a')
  link.download=searching?'scope-search.json':'scope-answers.json'
  link.href=URL.createObjectURL(new Blob([JSON.stringify(record,null,2)],{type:'application/json'}))
  link.click()
  setTimeout(()=>URL.revokeObjectURL(link.href),1000)
 }
 $('work').insertAdjacentHTML('beforeend',lesson)
 enableExplorer($('work'),z)
}
try{
 const [term,archive]=await Promise.all([read('scope-term.gz',packet),read('scope-types.gz',judgments)])
 z={...term,type:term.roots[0],value:term.roots[1]}
 if(term.source.moduleSha256!==archive.source.sourceSha256||!archive.nativeDagMatchesPacket||
    !archive.sourceModuleHashVerified||archive.entries.some(x=>x.kernelCheck!=='PASS'||!x.contextWellFormed))
  throw Error('Archive checks failed')
 keys=Object.fromEntries(Object.entries(pairs).map(([id,paths])=>[id,paths.map(p=>resolve(p,archive))]))
 $('status').textContent='Published-15 · Lean '+archive.leanVersion+' · '+archive.entries.length+' archived judgments. No fresh Lean run.'
 if(searching){
  prompts=await read('scope-search.json','b48c2d79346cdbee661e001f5d025934e364959f226d7574a747a912d5c4dbd9',false)
  $('start').querySelector('p').textContent='Find six uses in the statement and proof, two per pair. For each, save its address, the binder and the start of its scope. Switch between the two descriptions to check your selections. Leave uncertain fields blank. All three pairs lock before feedback.'
  $('otherExercise').href='scope.html'
  $('otherExercise').textContent='Try the guided version with addresses supplied'
 }
 lesson=rewriteLesson(z,archive)
 if(location.hash==='#rewrite'){
  $('work').innerHTML=lesson
  enableExplorer($('work'),z)
  $('rules').hidden=true
 }else $('start').hidden=false
 $('begin').onclick=()=>{$('start').hidden=true;ask('A')}
}catch(err){$('status').textContent='Exercise unavailable. '+err.message}
