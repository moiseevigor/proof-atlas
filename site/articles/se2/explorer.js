// The branch column beside the pyramid: what the current branch says, its neighbours, and what it rests on or supports.
import {escape as e} from './term.js'

const short=name=>name.split('.').at(-1)
const roman=['I','II','III']

// Kinds of link, never mixed: the paper's own citations and assumptions, and constants used inside Lean proofs.
export function relations(books,terms){
 const all=books.map(b=>b.claims.concat(b.passages))
 const homes=terms.map(()=>[])
 all.forEach((list,i)=>list.forEach((c,j)=>c.ids.forEach(id=>homes[id].push([i,j]))))
 const down=terms.map(t=>Object.keys(t.links.value).map(Number)),up=terms.map(()=>[])
 down.forEach((list,i)=>list.forEach(j=>up[j].push(i)))
 // What a statement's proof cites or its hypotheses assume, both ways; and what its wording only names.
 const both=list=>{
  const rests=list.map(c=>[...new Set([...Object.keys(c.cites||{}).map(Number),...c.assumes||[]])]),supports=list.map(()=>[])
  rests.forEach((to,i)=>to.forEach(j=>supports[j].push(i)))
  return {rests,supports}
 }
 const cited=all.map(both)
 const named=all.map(list=>{
  const rests=list.map(c=>Object.keys(c.named||{}).map(Number).filter(j=>!c.cites[j]&&!(c.assumes||[]).includes(j))),supports=list.map(()=>[])
  rests.forEach((to,i)=>to.forEach(j=>supports[j].push(i)))
  return {rests,supports}
 })
 function walk(starts,next,deep){
  const seen=new Set(starts),edges=[],found=[]
  let front=starts
  do{
   const more=[]
   for(const a of front)for(const b of next(a)){
    edges.push([a,b])
    if(!seen.has(b)){seen.add(b);found.push(b);more.push(b)}
   }
   front=more
  }while(deep&&front.length)
  return {found,edges}
 }
 const lean=(id,way,deep)=>walk([id],x=>(way==='rests'?down:up)[x],deep)
 function statement(book,claim,way,deep){
  const list=all[book],out=new Map(),key=(b,c)=>b+','+c
  const add=(b,c,kind)=>{if(b!==book||c!==claim)out.set(key(b,c),{...out.get(key(b,c)),[kind]:true})}
  const paper=walk([claim],x=>cited[book][way][x],deep)
  const assumed=c=>way==='rests'?(list[claim].assumes||[]).includes(c):(list[c].assumes||[]).includes(claim)
  paper.found.forEach(c=>add(book,c,assumed(c)?'assumed':'paper'))
  const own=list[claim].ids,next=x=>(way==='rests'?down:up)[x]
  for(const id of walk(own,next,deep).found)homes[id].forEach(([b,c])=>{
   // A result placed under both statements is no link between them: start from the others.
   const theirs=all[b][c].ids
   if(!own.some(x=>theirs.includes(x))||walk(own.filter(x=>!theirs.includes(x)),next,deep).found.some(x=>theirs.includes(x)&&!own.includes(x)))add(b,c,'lean')
  })
  return {out,paper:paper.edges,named:named[book][way][claim]}
 }
 return {all,homes,lean,statement}
}

export function explorer(host,{books,terms,story,go,verdict,axioms,lean,close,read,pick,graph}){
 const rel=relations(books,terms)
 let state,deep=false,query='',more=new Set()
 host.innerHTML='<p class="says" role="status"></p><div class="seek"><input type="search" aria-label="Search statements and Lean results" placeholder="Search statements and Lean results"><button data-close aria-label="Close the explorer">✕</button></div><div class="walk"></div><button class="read" data-read>Read in the article →</button>'
 const input=host.querySelector('input'),body=host.querySelector('.walk')
 const groupsOf=book=>books[book].passages.length?[...story[book].groups,[books[book].claims.length,'Additional passages','Passages the paper states outside its numbered results.']]:story[book].groups
 function family(){
  const {book,claim,id}=state,groups=groupsOf(book),g=groups.findLastIndex(([start])=>claim>=start)
  const end=groups[g+1]?.[0]??rel.all[book].length
  const statements=[];for(let j=groups[g][0];j<end;j++)statements.push(j)
  const ids=rel.all[book][claim].ids
  return {groups,g,statements,ids,c:rel.all[book][claim],t:terms[id]}
 }
 const target=(level,book,claim,id='')=>'data-go="'+[level,book,claim,id].join()+'"'
 const main=book=>rel.all[book][story[book].start].ids[0]
 // Every step has its siblings: [previous, next] and a position.
 function siblings(level){
  const {book,claim,id}=state,f=family()
  const list=[
   books.map((_,i)=>[0,i,story[i].start,'']),
   f.groups.map(([start])=>[1,book,start,'']),
   f.statements.map(j=>[2,book,j,'']),
   f.ids.map(k=>[3,book,claim,k])][level]
  const at=[book,f.g,f.statements.indexOf(claim),f.ids.indexOf(id)][level]
  return {list,at}
 }
 const tag=c=>c.status==='open'?'<em class="open">Open conjecture</em>':c.status==='conditional'?'<em class="open">Conditional on the conjecture</em>':''
 function statementRow(book,j,kinds){
  const c=rel.all[book][j]
  const why=kinds?'<small>'+[kinds.assumed&&'assumed, not proved',kinds.paper&&'cited in the paper',kinds.lean&&'through Lean'].filter(Boolean).join(' · ')+'</small>':'<small>'+c.kind+' · '+c.ids.length+' Lean</small>'
  return '<button class="row" '+target(2,book,j)+'><b>'+(book!==state.book?roman[book]+' · ':'')+e(c.number)+'</b><span>'+e(c.title)+tag(c)+why+'</span></button>'
 }
 function leanRow(id,n){
  const here=rel.homes[id].find(([b])=>b===state.book)??rel.homes[id][0],[b,j]=here
  return '<button class="row" '+target(3,b,j,id)+'><b>'+(b!==state.book?roman[b]+' · ':'')+(n||e(rel.all[b][j].number))+'</b><span>'+e(terms[id].scope||terms[id].title)+'<code>'+e(short(terms[id].name))+'</code></span></button>'
 }
 function list(name,title,rows,empty){
  const open=more.has(name),n=open?rows.length:8
  return '<section class="'+name+'"><h4>'+title+' <i>'+rows.length+'</i></h4>'+(rows.length?rows.slice(0,n).join(''):'<p class="none">'+empty+'</p>')+(rows.length>n?'<button class="all" data-more="'+name+'">Show all '+rows.length+'</button>':'')+'</section>'
 }
 const depth=()=>'<div class="depth" role="group" aria-label="How far to follow links"><button data-deep="" aria-pressed="'+!deep+'">Direct links</button><button data-deep="1" aria-pressed="'+deep+'">All the way</button></div>'
 function detail(level){
  const {book,claim,id}=state,f=family()
  if(level===0)return '<p>'+e(story[book].lead)+'</p>'+(state.facts?factList('Outside facts it uses',state.facts.draw(book).map(f=>f.id)):'')+list('kids','Ideas',f.groups.map(([start,title],i)=>'<button class="row" '+target(1,book,start)+'><b>'+(i+1)+'</b><span>'+e(title)+'</span></button>'))
  if(level===1)return '<p>'+e(f.groups[f.g][2])+'</p>'+list('kids','Statements',f.statements.map(j=>statementRow(book,j)))
  if(level===2){
   const side=way=>[...rel.statement(book,claim,way,deep).out].map(([k,kinds])=>statementRow(...k.split(',').map(Number),kinds))
   // A name in the wording may only point ahead, so it is shown apart and never followed.
   const names=(title,way)=>{const found=rel.statement(book,claim,way,false).named;return found.length?list('named-'+way,title,found.map(j=>statementRow(book,j))):''}
   const reviewed=f.ids.filter(k=>!['Unreviewed','Needs review'].includes(verdict(k))).length
   return (f.c.scope?'<p><small>What Lean covers here</small>'+e(f.c.scope)+'</p>':'')+
    '<dl><dt>Checked by a machine</dt><dd>'+f.ids.length+' Lean '+(f.ids.length===1?'result':'results')+' in the archive</dd><dt>Prose matches Lean</dt><dd>'+(reviewed?reviewed+' of '+f.ids.length+' links judged by you, in this browser':'Not judged in this browser')+'</dd></dl>'+
    list('kids','Lean results',f.ids.map((k,i)=>leanRow(k,i+1)))+(state.facts?factList('Outside facts it uses',state.facts.of(book,claim)):'')+depth()+
    list('rests','Rests on',side('rests'),'No link recorded.')+list('supports','Supports',side('supports'),'No link recorded.')+names('Named in its wording','rests')+names('Named by','supports')
  }
  const ids=way=>rel.lean(id,way,deep).found.map(k=>leanRow(k))
  const reached=new Map()
  for(const k of rel.lean(id,'supports',true).found)for(const [b,j] of rel.homes[k])if(b!==book||j!==claim)reached.set(b+','+j,[b,j])
  const chips=[...reached.values()]
  return '<p><code>'+e(f.t.name)+'</code></p><pre data-lean>Loading the Lean statement…</pre><dl><dt>Checked by a machine</dt><dd data-axioms>Checking the archived axioms…</dd><dt>Prose matches Lean</dt><dd>'+e(verdict(id)==='Unreviewed'?'Not judged in this browser':verdict(id)+', in this browser')+'</dd></dl>'+depth()+
   list('rests','Rests on',ids('rests'),'No other result of this archive. Mathlib and unlisted helper lemmas are not recorded.')+
   list('supports','Supports',ids('supports'),'No other result of this archive uses it.')+
   (chips.length?'<section><h4>Statements it reaches <i>'+chips.length+'</i></h4><div class="chips">'+chips.map(([b,j])=>'<button '+target(2,b,j)+' title="'+e(rel.all[b][j].title)+'">'+(b!==book?roman[b]+' · ':'')+e(rel.all[b][j].number)+'</button>').join('')+'</div></section>':'')
 }
 const factRow=id=>{const f=state.facts.get(id);return '<button class="row" data-fact="'+id+'"><b><i class="sq'+(f.kind==='library'?' lib':'')+'"></i></b><span>'+e(state.facts.name(f))+'<small>'+(f.kind==='library'?'library theorem, use checked by Lean':'reported by its source, not checked here'+(f.says?'':' · wording not captured yet'))+'</small></span></button>'}
 const factList=(title,ids)=>list('facts',title,ids.map(factRow),'None recorded.')
 // One outside fact: what its source says, how that stands, and every place this atlas uses it.
 function factCard(){
  const {facts}=state,f=facts.get(state.fact),w=facts.work(f),lib=f.kind==='library',places=facts.places(f).sort((a,b)=>(b.book===state.book)-(a.book===state.book)||a.book-b.book||a.claim-b.claim)
  const here=places.filter(p=>p.book===state.book),far=new Set()
  for(const p of here)for(const k of rel.statement(p.book,p.claim,'supports',true).out.keys())if(!here.some(q=>k===q.book+','+q.claim))far.add(k)
  return '<div class="fact"><button class="back" data-nofact>‹ Back to '+e(family().c.kind+' '+family().c.number)+'</button><small class="eyebrow"><i class="sq'+(lib?' lib':'')+'"></i>'+(lib?'Theorem of Lean\u2019s library':'Outside fact')+'</small><h3 tabindex="-1">'+e(facts.name(f))+'</h3>'+
   (w?'<p class="work">'+e(w.authors)+', <cite>'+e(w.title)+'</cite>, '+e(w.venue)+', '+w.year+'.</p>':'')+
   '<section><h4>'+(lib?'What it says':'What the source says')+'</h4>'+(f.says?'<p class="says-it">'+e(f.says)+'</p><p class="none">Our own short restatement'+(lib?', for orientation; the exact statement is in the library.':'. Read by an AI agent in the '+e(f.read)+'; not yet confirmed by a person.')+'</p>':'<p class="none">Not captured yet. '+e(f.note??'')+'</p>')+(f.says&&f.note?'<p class="none">'+e(f.note)+'</p>':'')+'</section>'+
   '<dl><dt>Standing</dt><dd>'+(lib?'Proved in Lean\u2019s library. The compiler checked this use.':'Reported by its source. Not checked here.')+'</dd></dl>'+
   '<div class="acts">'+(w?.url?'<a href="'+e(w.url)+'" target="_blank" rel="noopener noreferrer">Open the source ↗</a>':'')+(graph?'<button data-graph>Open in the knowledge graph</button>':'')+'</div>'+
   '<section class="uses"><h4>Used in <i>'+places.length+(places.length===1?' statement':' statements')+'</i></h4>'+places.map(p=>{const c=rel.all[p.book][p.claim];return '<div class="use">'+statementRow(p.book,p.claim)+p.how.slice(0,3).map(u=>u.quote?'<blockquote>'+u.quote+'</blockquote><p class="none">'+(u.part==='proof'?'In its proof':'In its wording')+', line '+u.line+' of the LaTeX source</p>':'<p class="none">Through '+e(terms[u.term].scope||terms[u.term].title)+' <code>'+e(u.names.join(', '))+'</code></p>').join('')+(p.how.length>3?'<p class="none">and '+(p.how.length-3)+' more Lean results of this statement</p>':'')+'</div>'}).join('')+'</section>'+
   (far.size?'<p class="none">Through these, '+far.size+' more '+(far.size===1?'statement':'statements')+' of the atlas rest on it. Citations and Lean links only show what is recorded, not how much a proof needs it.</p>':'')+'</div>'
 }
 function matches(){
  const words=query.toLowerCase().split(/\s+/).filter(Boolean),hit=text=>words.every(w=>text.toLowerCase().includes(w))
  const statements=[],lean=[]
  rel.all.forEach((l,b)=>l.forEach((c,j)=>{if(hit(c.number+' '+c.title+' '+c.kind+' '+c.scope))statements.push([b,j])}))
  terms.forEach((t,i)=>{if(hit(t.name+' '+t.title+' '+t.scope))lean.push(i)})
  return {statements,lean}
 }
 function draw(){
  const {book,claim,level}=state,f=family()
  if(state.fact&&!query){body.innerHTML=factCard();return}
  if(query){
   const m=matches()
   body.innerHTML='<div class="found" role="status">'+m.statements.length+' statements · '+m.lean.length+' Lean '+(m.lean.length===1?'result':'results')+(books.length>1?', in every paper':'')+'</div>'+list('kids','Statements',m.statements.map(([b,j])=>statementRow(b,j)),'None.')+list('leans','Lean results',m.lean.map(k=>leanRow(k)),'None.')+(state.facts?factList('Outside facts',state.facts.search(query)):'')
   return
  }
  const cards=[
   ['Question',books.length>1?'Paper '+roman[book]:'',story[book].question,target(0,book,claim,state.id)],
   ['Idea','',f.groups[f.g][1],target(1,book,f.groups[f.g][0])],
   ['Statement',f.c.kind+' '+f.c.number,f.c.title,target(2,book,claim,state.id)],
   ...f.t?[['Lean result','',f.t.scope||f.t.title,target(3,book,claim,state.id)]]:[]]
  body.innerHTML='<ol>'+cards.map(([name,more,text,go],i)=>{
   const {list,at}=siblings(i)
   const step=(d,sign,word)=>{const to=list[at+d];return '<button '+(to?'data-go="'+to.join()+'"':'disabled')+' aria-label="'+word+' '+name.toLowerCase()+'">'+sign+'</button>'}
   return '<li class="l'+i+(i===level?' focus':'')+'"><div class="head"><small>'+name+(more?' · '+e(more):'')+'</small><span>'+step(-1,'‹','Previous')+(at+1)+' of '+list.length+step(1,'›','Next')+'</span></div><button class="name" '+go+(i===level?' aria-current="step"':'')+'>'+e(text)+(i===2?tag(f.c):'')+(i===3?'<code>'+e(short(f.t.name))+'</code>':'')+'</button>'+(i===level?'<div class="detail">'+detail(i)+'</div>':'')+'</li>'
  }).join('')+'</ol>'
  // The statement alone: everything before the proof.
  const code=body.querySelector('[data-lean]')
  if(code)lean(state.id).then(text=>{code.textContent=text.split(/\s*:=(?=\s*(?:by\b|$))/m)[0]},()=>{code.textContent='Lean statement unavailable.'})
  const note=body.querySelector('[data-axioms]')
  if(note)axioms(f.t.name).then(names=>{note.textContent=names.includes('sorryAx')?'Compiled, with an admitted step (sorry)':'Compiled, no admitted step'}).catch(()=>{note.textContent='Archived axioms unavailable: status unknown'})
 }
 // What the pyramid should light for this focus: pairs of node keys.
 function lit(){
  const {book,claim,id,level}=state
  if(query){
   const m=matches()
   return {rests:[],supports:[],hits:new Set([...m.statements.filter(([b])=>b===book).map(([,j])=>'s'+j),...m.lean.map(k=>'t'+k)])}
  }
  const edgesOf=(claim,way,deep)=>{
   const {out,paper}=rel.statement(book,claim,way,deep),edges=paper.map(([a,b])=>['s'+a,'s'+b])
   for(const [k,kinds] of out){const [b,j]=k.split(',').map(Number);if(b===book&&kinds.lean&&!kinds.paper&&!kinds.assumed)edges.push(['s'+claim,'s'+j])}
   return edges
  }
  // An outside fact lights the statements that use it, and dashed, everything that rests on those.
  if(state.fact)return {rests:[],supports:state.facts.places(state.facts.get(state.fact)).filter(p=>p.book===book).flatMap(p=>edgesOf(p.claim,'supports',true))}
  if(level===3)return Object.fromEntries(['rests','supports'].map(way=>[way,rel.lean(id,way,deep).edges.map(([a,b])=>['t'+a,'t'+b])]))
  if(level===2)return Object.fromEntries(['rests','supports'].map(way=>[way,edgesOf(claim,way,deep)]))
  return {rests:[],supports:[]}
 }
 let painted=()=>{}
 const refresh=()=>{draw();painted(lit())}
 function step(dx,dy){
  if(dy){
   const level=Math.max(0,Math.min(family().t?3:2,state.level+dy))
   return go(level,state.book,state.claim,state.id)
  }
  const {list,at}=siblings(state.level),to=list[at+dx]
  if(to)go(...to)
 }
 function keys(ev){
  if(ev.key==='Escape'){ev.stopPropagation();return query?(query=input.value='',refresh()):state.fact?pick(''):close()}
  if(ev.shiftKey||ev.metaKey||ev.ctrlKey||ev.altKey||ev.target===input)return
  const move={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[ev.key]
  if(move){ev.preventDefault();ev.stopPropagation();step(...move)}
 }
 host.onkeydown=keys
 input.oninput=()=>{query=input.value.trim();more.clear();refresh()}
 host.onclick=ev=>{
  const b=ev.target.closest('button');if(!b)return
  ev.stopPropagation()
  const d=b.dataset
  if('close'in d)return close()
  if('fact'in d){query=input.value='';return pick(d.fact)}
  if('nofact'in d)return pick('')
  if('graph'in d)return graph(state.fact)
  if('read'in d)return read()
  if('more'in d){more.add(d.more);return refresh()}
  if('deep'in d){deep=!!d.deep;return refresh()}
  if(d.go){
   const [level,book,claim,id]=d.go.split(',')
   query=input.value=''
   go(+level,+book,+claim,id===''?null:+id)
  }
 }
 return {keys,show(next,paint){
  const moved=!state||['book','claim','id','level','fact'].some(k=>state[k]!==next[k])
  const held=host.contains(document.activeElement)&&document.activeElement!==input
  if(next.fact&&!next.facts?.get(next.fact))next.fact=''
  state=next.level===3&&!terms[next.id]?{...next,level:2}:next;painted=paint
  if(moved)more.clear()
  refresh()
  if(moved){
   if(state.fact){host.querySelector('.says').textContent='Outside fact: '+body.querySelector('h3').textContent;body.scrollTop=0;if(held)body.querySelector('h3').focus({preventScroll:true});return}
   host.querySelector('.says').textContent=['Question','Idea','Statement','Lean result'][next.level]+': '+(body.querySelector('.focus .name')?.textContent??'')
   body.scrollTop=0
   const name=body.querySelector('.focus .name')
   if(name)body.scrollTop=Math.max(0,name.closest('li').offsetTop-body.clientHeight/2)
   if(held)name?.focus({preventScroll:true})
  }
 }}
}
