import {standardArithmetic} from './standard-arithmetic.js'
import {applicationSpine} from './call-inputs.js'
import {binderUses} from './locate.js'
import {follow,ports} from './term.js'

// Zero-based argument positions in fully applied Lean constants. Count the
// saturated prefix once, even when its result is itself applied.
import {catalogue} from './recursors.js'

const labels=new Map([['Nat.zero','Zero'],['Nat.succ','Successor'],['Or.inl','Left'],['Or.inr','Right'],
 ['Decidable.isFalse','False'],['Decidable.isTrue','True']])
// Library combinators outside the permutation exporter.
const rules=new Map([...catalogue,
 ['Or.elim',[6,3,[[4,'Left',['input']],[5,'Right',['input']]]]],
 ['False.elim',[2,1,[]]],
 ['Eq.ndrec',[6,5,[[3,'Transported premise',[]]]]],
 ['ite',[5,1,[[3,'Then',[]],[4,'Else',[]]]]],
 ['dite',[5,1,[[3,'Then',['input']],[4,'Else',['input']]]]]
].map(([name,[arity,major,branches]])=>[name,{name,arity,major,branches}]))

function spine(z,node){
 const args=[]
 while(z.kind[node]===5 && args.length<7){
  const [fn,arg]=z.children[node]
  args.push(arg)
  node=fn
 }
 return {node,name:z.kind[node]===4?z.payloads[node].name:null,args:args.reverse()}
}

// Index the stored graph once. Unrank a path by subtracting whole subtrees.
// Sharing changes the number of occurrences, never the identity of a route.
export function stepIndex(z){
 const cases=[],reductions=[],locals=[],pending=new Map(),matches=new Map()
 const ruleAt=i=>matches.get(i)
 for(let i=0;i<z.kind.length;i++){
  if(z.kind[i]===4){
   const rule=rules.get(z.payloads[i].name)
   if(rule)pending.set(i,{rule,count:0})
  }else if(z.kind[i]===5){
   const prefix=pending.get(z.children[i][0])
   if(prefix){
    const {rule,count}=prefix
    if(count+1===rule.arity)matches.set(i,rule)
    else pending.set(i,{rule,count:count+1})
   }
  }
  let splits=ruleAt(i)?.branches.length>1?1n:0n
  let others=ruleAt(i)?.branches.length<=1?1n:0n
  let lets=z.kind[i]===8?1n:0n
  for(const child of z.children[i]){
   if(!Number.isInteger(child)||child<0||child>=i)throw Error('Invalid proof graph')
   splits+=cases[child]
   others+=reductions[child]
   lets+=locals[child]
  }
  cases.push(splits)
  reductions.push(others)
  locals.push(lets)
 }
 function index(counts,match){
  const total=counts[z.value]
  function at(rank){
   if(rank<1n||rank>total)throw Error('Invalid proof position')
   let node=z.value
   const path=['value']
   while(true){
    if(match(node)&&--rank===0n)return path.join('/')
    const slot=z.children[node].findIndex(child=>{
     if(rank<=counts[child])return true
     rank-=counts[child]
     return false
    })
    path.push(ports[z.kind[node]][slot])
    node=z.children[node][slot]
   }
  }
  function enclosing(route){
   const [root,...steps]=route.split('/')
   if(root!=='value')return null
   let node=z.value,rank=0n,found=null
   for(let i=0;i<=steps.length;i++){
    if(match(node))found=++rank
    if(i===steps.length)break
    const slot=ports[z.kind[node]].indexOf(steps[i])
    for(const child of z.children[node].slice(0,slot))rank+=counts[child]
    node=z.children[node][slot]
   }
   return found
  }
  function firstInside(path){
   const {node}=follow(z,path)
   if(!counts[node])return null
   let current=node
   while(!match(current)){
    const slot=z.children[current].findIndex(child=>counts[child]>0n)
    path+='/'+ports[z.kind[current]][slot]
    current=z.children[current][slot]
   }
   return path
  }
  return {total,at,enclosing,firstInside}
 }
 return {ruleAt,cases:index(cases,i=>ruleAt(i)?.branches.length>1),
  reductions:index(reductions,i=>ruleAt(i)?.branches.length<=1),locals:index(locals,i=>z.kind[i]===8)}
}

const binary=new Map([
 ['Eq',[3,'=']],['Ne',[3,'≠']],['LT.lt',[4,'<']],['LE.le',[4,'≤']],['GT.gt',[4,'>']],['GE.ge',[4,'≥']],
 ['And',[2,'∧']],['Or',[2,'∨']],['Iff',[2,'↔']],['HMod.hMod',[6,'%']],
 ['HSub.hSub',[6,'−']],['HDiv.hDiv',[6,'/']],['HAdd.hAdd',[6,'+']],['HMul.hMul',[6,'×']],['HPow.hPow',[6,'^']]
])
const propositions=new Map([['Eq',3],['Ne',3],['LT.lt',4],['LE.le',4],['GT.gt',4],['GE.ge',4],['And',2],['Or',2],['Iff',2],['Not',1],['Exists',2],['True',0],['False',0]])
function localName(z,node){
 const p=z.payloads[node]
 return (p.binderName||p.declName||'_').split('._@.')[0]
}

// Small structural previews only. Keep the actual term one click away.
// An operation whose instance is not in the arithmetic list still shows its
// operands. One * at the end says that its meaning was not checked here.
export function preview(z,path,maxDepth=6){
 const {node,scope}=follow(z,path)
 let unchecked=false
 function show(i,depth){
  if(depth===0)return '…'
  const {name,args}=spine(z,i)
  const sub=j=>show(j,depth-1)
  const p=z.payloads[i]
  switch(z.kind[i]){
   case 0:return scope[p.index]?localName(z,scope[p.index].node):'#'+p.index
   case 9:return String(p.value)
   case 10:return sub(z.children[i][0])
   case 6:return 'λ '+localName(z,i)+' → …'
   case 7:return '∀ '+localName(z,i)+' → …'
   case 8:return 'let '+localName(z,i)
  }
  const op=binary.get(name)
  const arity=name==='OfNat.ofNat'||name==='Neg.neg'?3:operators.has(name)||relations.has(name)?op[0]:0
  if(arity){
   if(args.length!==arity)return name+' …'
   if(!dictionary(z,name,args))unchecked=true
   if(name==='OfNat.ofNat')return sub(args[1])
   if(name==='Neg.neg')return depth===maxDepth?'−'+sub(args[2]):'(−'+sub(args[2])+')'
  }
  if(name==='Or'&&depth<6&&args.length===2)return '('+sub(args[0])+' ∨ …)'
  if(op&&args.length===op[0]){
   const text=sub(args.at(-2))+' '+op[1]+' '+sub(args.at(-1))
   return depth===maxDepth?text:'('+text+')'
  }
  if(name==='Not'&&args.length===1)return '¬ '+sub(args[0])
  if(name&&args.length&&args.length<=2&&depth>=4){
   const text=name+' '+args.map(sub).join(' ')
   return depth===maxDepth?text:'('+text+')'
  }
  if(name)return name+(args.length?' …':'')
  if(z.kind[i]===5){
   let head=i
   while(z.kind[head]===5)head=z.children[head][0]
   if(z.kind[head]===4)return z.payloads[head].name+' …'
   if(z.kind[head]===0)return sub(head)+' …'
   return 'Application'
  }
  return 'Expression'
 }
 const text=show(node,maxDepth)
 return unchecked?text+' *':text
}

// Follow only recorded proof edges. A local use and its definition remain
// separate destinations, even when a summary skips the wrapper buttons.
export function rewriteTrail(byRoute,step){
 const result=[]
 const wrappers=new Set(['id','congrArg',"congrFun'"])
 while(step&&['Eq.mp','Eq.mpr'].includes(step.name)&&result.length<12){
  let reason=byRoute.get(step.edges[0].target)
  while(reason&&wrappers.has(reason.name))reason=byRoute.get(reason.edges[0].target)
  if(!reason)break
  const definition=reason.edges.find(e=>e.role==='Definition')
  result.push({step,reason,definition})
  step=byRoute.get(step.edges[1].target)
 }
 return result
}

// The traversal is bounded. Never expand a large shared term to explain
// its denominator: the index supports random access by occurrence rank.
export function splitCoverage(z,index,rows){
 const reached=new Set(rows.filter(r=>r.elimination&&rules.get(r.name).branches.length>1).map(r=>r.route))
 const {total,at}=index.cases
 const samples=[]
 for(let n=1n;n<=total&&n<=64n;n++){
  const route=at(n)
  const {node}=follow(z,route)
  const name=index.ruleAt(node).name
  samples.push({route,node,name,reached:reached.has(route)})
 }
 return {total,count:reached.size,samples}
}

export function proofFlow(host,z,inputs,visit){
 const index=stepIndex(z)
 // Keep arithmetic interpretation restricted to its original premise rules.
 const arithmetic=composition(z)
 const argument=composition(z,1536,index)
 const certificates=arithmetic.rows.filter(r=>r.name===linear+'lt_irrefl').map(r=>certificate(z,r.route)).filter(Boolean)
 const strategies=new Map()
 for(const c of certificates){
  try{strategies.set(c,strategy(z,arithmetic,c))}catch{strategies.set(c,null)}
 }
 const byRoute=new Map(argument.rows.map(row=>[row.route,row]))
 const coverage=splitCoverage(z,index,argument.rows)
 const squares=argument.rows.filter(row=>row.name==='sq_nonneg')
 const consumers=new Map()
 const sources=new Map()
 for(const step of argument.rows){
  for(const edge of step.edges){
   if(byRoute.has(edge.target)){
    if(!consumers.has(edge.target))consumers.set(edge.target,[])
    consumers.get(edge.target).push({parent:step,role:edge.role})
   }
   if(edge.role!=='Function'&&edge.role!=='Binder')continue
   const ref=follow(z,edge.role==='Function'?edge.path:step.route)
   const binder=ref.scope[z.payloads[ref.node].index]
   if(binder&&z.kind[binder.node]===6&&!sources.has(binder.path))sources.set(binder.path,step.route)
  }
 }
 const selected={reductions:1n,cases:1n,locals:1n}
 let current,selection
 // Lists the reader opened or closed, by their titles. Every selection
 // rebuilds the panel, so their state is kept here.
 const folds=new Map()
 const foldKey=fold=>{
  const titles=[]
  for(let d=fold;d!==host;d=d.parentElement.closest('details'))titles.unshift(d.firstChild.textContent)
  return titles.join(' / ')
 }
 const listed=()=>[...host.querySelectorAll('details')].filter(d=>!d.closest('.flowCall'))
 host.onclick=event=>{
  const fold=event.target.closest('summary')?.parentElement
  if(fold&&fold!==host&&!fold.closest('.flowCall'))folds.set(foldKey(fold),!fold.open)
 }
 function add(parent,tag,text){
  const element=document.createElement(tag)
  element.textContent=text
  parent.append(element)
  return element
 }
 function link(parent,role,label,path){
  const button=add(parent,'button','')
  button.type='button'
  button.dataset.route=path
  button.title=path
  add(button,'small',role)
  add(button,'span',label)
  if(path===current)button.setAttribute('aria-current','location')
  else if(parent.closest('.flowBranches')&&current.startsWith(path+'/'))button.className='containsPosition'
  return button
 }
 function references(parent,path){
  const {node,scope}=selection
  const isUse=z.kind[node]===0&&scope[z.payloads[node].index]?.path===path
  if(current!==path&&!isUse)return
  const panel=add(parent,'div','')
  panel.className='flowRefs'
  const name=localName(z,follow(z,path).node)
  if(isUse)link(panel,'Bound by',name,path)
  const trace=add(panel,'button','Trace uses of '+name)
  trace.type='button'
  trace.onclick=()=>{
   try{
    const hits=binderUses(z,path)
    trace.remove()
    add(panel,'p',hits.total.toLocaleString()+' references in the body, including types.')
    if(!hits.total)return
    const form=add(panel,'form','')
    const rank=add(form,'input','')
    rank.type='number'
    rank.min='1'
    rank.max=String(hits.total)
    rank.value='1'
    rank.required=true
    rank.setAttribute('aria-label','Use number for '+name)
    const open=add(form,'button','Go to use')
    open.type='submit'
    form.onsubmit=event=>{
     event.preventDefault()
     visit(hits.at(rank.valueAsNumber))
     host.querySelector('.flowSelection')?.focus()
    }
    rank.focus()
   }catch{
    trace.textContent='Reference count unavailable'
    trace.disabled=true
   }
  }
 }
 function section(key,title){
  const group=add(host,'section','')
  const bar=add(group,'div','')
  bar.className='flowBar'
  add(bar,'b',title)
  const {total,at}=index[key]
  const rank=selected[key]
  add(bar,'span',rank.toLocaleString()+' / '+total.toLocaleString())
  for(const [delta,text,label] of [[-1n,'←','Previous'],[1n,'→','Next']]){
   const b=add(bar,'button',text)
   b.type='button'
   b.setAttribute('aria-label',label+' '+title.toLowerCase())
   b.disabled=rank+delta<1n||rank+delta>total
   if(!b.disabled)b.dataset.route=at(rank+delta)
  }
  return [group,at(rank)]
 }
 function showCall(route){
  const call=applicationSpine(z,route)
  if(!call)return
  const panel=add(host,'section','')
  panel.className='flowCall'
  add(panel,'b','Selected application')
  link(panel,'Function',call.name,call.head)
  const args=add(panel,'details','')
  add(args,'summary',call.args.length+' arguments, including implicit inputs')
  let offset=0
  function page(){
   args.querySelector('button.moreArgs')?.remove()
   const stop=Math.min(offset+6,call.args.length)
   for(;offset<stop;offset++){
    const path=call.args[offset]
    link(args,'Argument '+(offset+1),preview(z,path),path)
   }
   if(offset<call.args.length){
    const more=add(args,'button','Show more arguments')
    more.type='button'
    more.className='moreArgs'
    more.onclick=page
   }
  }
  args.ontoggle=()=>{
   if(args.open&&!offset)page()
  }
 }
 function showStrategy(group,c){
  const s=strategies.get(c)
  if(!s)return
  const panel=add(group,'div','')
  panel.className='strategy'
  add(panel,'b','Argument behind the sum')
  add(panel,'p','Rearrangement of the compiled contradiction. The original hypotheses and local proof context still apply.')
  link(panel,'Goal',s.lower+(s.strict?' < ':' ≤ ')+s.upper,s.root)
  const opposite=s.parts.filter(p=>p.kind==='Opposite bound')
  if(s.independent){
   add(panel,'b','Contradiction without the goal')
   add(panel,'p','The proof derives a contradiction without using the opposite bound. Check the hypotheses below.')
   link(panel,'Unused assumption',preview(z,s.contrary+'/domain'),s.contrary)
  }else link(panel,'Assume the opposite',s.upper+(s.strict?' ≤ ':' < ')+s.lower,s.contrary)
  const groups=new Map()
  for(const p of s.parts){
   if(!groups.has(p.kind))groups.set(p.kind,[])
   groups.get(p.kind).push(p)
  }
  const witnesses=s.parts.flatMap(p=>p.bases.map(b=>({...b,number:p.term.number})))
  if(witnesses.length){
   const list=add(panel,'details','')
   add(list,'summary','Where squares enter · '+witnesses.length)
   for(const w of witnesses)link(list,'Supports term '+w.number,'0 ≤ ('+w.label+')²',w.route)
  }
  const strict=s.parts.filter(p=>p.term.sign==='<').map(p=>p.term.number)
  if(!s.independent)add(panel,'p',opposite.length===1?'The opposite bound enters term '+opposite[0].term.number+'.':opposite.length?'The opposite bound enters terms '+opposite.map(p=>p.term.number).join(', ')+'.':'No direct use of the opposite bound was traced.')
  const support=s.parts.filter(p=>p.kind!=='Opposite bound')
  const eligible=support.filter(p=>p.term.sign!=='=')
  const explained=eligible.filter(p=>p.reason)
  if(explained.length){
   const list=add(panel,'details','')
   add(list,'summary','Why the contributions are nonnegative · '+explained.length+' of '+eligible.length)
   add(list,'p','Each product uses squares, numerals or bounds from the hypotheses. Select a product for its original sign proof.')
   for(const p of explained){
    link(list,'Term '+p.term.number,p.reason.text+(p.reason.strict?' > 0':' ≥ 0'),p.term.proof)
    const evidence=new Set()
    function sources(q){
     if(q.children)q.children.forEach(sources)
     else if(q.rule==='Hypothesis'&&!evidence.has(q.route)){
      evidence.add(q.route)
      link(list,'Hypothesis',q.lower+(q.strict?' < ':' ≤ ')+q.upper,q.route)
     }
    }
    sources(p.reason)
   }
  }
  if(s.factor){
   const {weights,expression}=s.factor
   const fold=add(panel,'details','')
   fold.className='factor'
   fold.open=true
   add(fold,'summary',s.factor.witness?'Why the multiplier is positive':'One difference in '+weights.length+' terms')
   add(fold,'p',expression+' = R')
   const positive=support.filter(p=>p.term.sign!=='=').length
   add(fold,'p','R adds '+positive+' nonnegative contributions. '+(support.length>positive?'The remaining identities contribute zero. ':'')+(s.factor.witness?'':'Keep the multiplier intact. Its sign has not been established separately.'))
   if(s.factor.witness){
    const seenFacts=new Set()
    if(s.factor.witness.normalized){
     add(fold,'b','Equivalent multiplier')
     add(fold,'p',s.factor.witness.text)
    }
    const cycle=s.factor.witness.cyclic
    if(cycle)add(fold,'p','The multiplier is unchanged by '+cycle.concat(cycle[0]).join(' → ')+'.')
    const showSign=p=>{
     if(p.children){p.children.forEach(showSign);return}
     if(p.rule==='Numeral'||seenFacts.has(p.route))return
     if(p.derived){add(fold,'p','Square from expansion · '+p.text+' ≥ 0');return}
     seenFacts.add(p.route)
     link(fold,p.rule,p.rule==='Hypothesis'?p.lower+(p.strict?' < ':' ≤ ')+p.upper:p.text+' ≥ 0',p.route)
    }
    showSign(s.factor.witness)
    const strictSupport=support.find(p=>p.term.sign==='<')
    if(s.strict&&strictSupport)link(fold,'Strict contribution','Term '+strictSupport.term.number+' gives R > 0.',strictSupport.term.proof)
    const conclusion=!preservesConclusion(s.strict,s.strict,support.map(p=>p.term),true)?'Strict positivity of R is unresolved.':'Divide by it to get '+s.factor.base+(s.strict?' > 0.':' ≥ 0.')
    add(fold,'p','The multiplier '+(s.factor.witness.normalized?'':s.factor.witness.text+' ')+'is positive. '+conclusion)
   }
   for(const w of weights)link(fold,'Shared factor in '+w.number+' · weight',w.text,w.path)
  }
  const explicit=support.filter(p=>p.square)
  if(explicit.length){
   const squares=add(panel,'details','')
   const direct=opposite.length===1&&explicit.length===support.length
   squares.open=direct&&explicit.length<=4
   add(squares,'summary',direct?'Sum of squares · '+explicit.length:'Weighted squares · '+explicit.length)
   add(squares,'p',direct?'The isolated term equals the sum of these squares, with the displayed weights.':'These squares contribute to the rearranged sum. Other terms are listed separately.')
   for(const {square,term} of explicit){
    const coefficient=square.weight==='1'?'':square.weight+' × '
    link(squares,'From term '+term.number,coefficient+'('+square.base+')²',square.route)
   }
  }
  if(opposite.length&&support.length&&!s.parts.some(p=>p.contribution.includes('…'))){
   const single=opposite.length===1
   const gap=add(panel,'details','')
   gap.open=support.length+opposite.length<=5
   add(gap,'summary','Rearrange the cancellation')
   if(!single)add(gap,'p','Add the terms that use the opposite bound.')
   for(const {term:t} of opposite)link(gap,'Isolate term '+t.number,formula(z,t.expr),t.proof)
   add(gap,'p','This equals the sum below. Every contribution is nonnegative.')
   for(const p of support){
    const t=p.term
    link(gap,'From term '+t.number,p.contribution+' '+({'=':'=','≤':'≥','<':'>'}[t.sign])+' 0',t.proof)
   }
  }
  for(const [kind,parts] of groups){
   const fold=add(panel,'details','')
   fold.open=parts.some(p=>current===p.term.proof||current.startsWith(p.term.proof+'/'))
   add(fold,'summary',kind+' · '+parts.length)
   for(const {term:t,facts,bases} of parts){
    const row=add(fold,'div','')
    link(row,'Term '+t.number,formula(z,t.expr)+' '+t.sign+' 0',t.proof)
    for(const f of facts)link(row,f.binder===s.contrary?'Contrary assumption':'Use of '+f.label,preview(z,f.binder+'/domain'),f.route)
    for(const b of bases)link(row,'Square bound','0 ≤ ('+b.label+')²',b.route)
   }
  }
  link(panel,'Why the sum is negative',strict.length===1?'Term '+strict[0]+' is strictly negative.':'Strict terms · '+strict.join(', '),c.tree.proof)
  link(panel,'Why the sum vanishes','The terms cancel. Inspect the equality.',c.identity)
  add(panel,'p','Groups show traced uses. A term can depend on several facts. The signed sum below retains Lean’s order.')
 }
 function showCertificate(group,step){
  if(!certificates.length){
   if(step.name===linear+'lt_irrefl')add(group,'p','Arithmetic interpretation unavailable. Inspect the original Lean arguments.')
   return
  }
  const panel=add(group,'div','')
  panel.className='balance'
  const selected=certificates.filter(c=>step.route===c.route||step.route.startsWith(c.route+'/')).at(-1)||certificates[0]
  const pos=certificates.indexOf(selected)
  showStrategy(panel,selected)
  add(panel,'b','Arithmetic contradiction · '+(pos+1)+' / '+certificates.length)
  if(pos)link(panel,'Previous certificate','← '+pos,certificates[pos-1].route)
  if(pos+1<certificates.length)link(panel,'Next certificate',(pos+2)+' →',certificates[pos+1].route)
  add(panel,'p',selected.terms.length===1?'The expression is strictly negative, yet simplifies to zero.':'Each row is nonpositive. At least one is strictly negative. Select a row for its proof.')
  const list=add(panel,'div','')
  function branch(term,parent,depth){
   const below=current===term.proof||current.startsWith(term.proof+'/')
   if(!term.children){
    const row=link(parent,'Term '+term.number,formula(z,term.expr)+' '+term.sign+' 0',term.proof)
    if(term.sign==='<')row.className='strict'
    return
   }
   const fold=add(parent,'details','')
   fold.className='sumBranch'
   const label='Terms '+term.first+'–'+term.last
   add(fold,'summary',label+' · sum '+term.sign+' 0')
   fold.open=depth===0||below||current===term.expr||term.last-term.first<3
   link(fold,'Combine bounds',term.children.map(child=>child.sign+' 0').join('  and  ')+'  ⇒  sum '+term.sign+' 0',term.proof)
   link(fold,'Subtotal',label,term.expr)
   for(const child of term.children)branch(child,fold,depth+1)
  }
  branch(selected.tree,list,0)
  if(selected.tree.children){
   const toggle=add(panel,'button',folds.get('all terms')?'Collapse terms':'Expand all terms')
   toggle.type='button'
   toggle.onclick=()=>{
    const expand=toggle.textContent==='Expand all terms'
    for(const fold of list.querySelectorAll('details')){
     fold.open=expand||fold.parentNode===list
     folds.set(foldKey(fold),fold.open)
    }
    folds.set('all terms',expand)
    toggle.textContent=expand?'Collapse terms':'Expand all terms'
   }
  }
  link(panel,'Cancellation','Sum = 0',selected.identity)
  const equalities=add(panel,'details','')
  add(equalities,'summary','How the sum is rewritten')
  let remaining=63
  function identity(parent,path){
   const call=applicationSpine(z,path)
   const name=call?.name
   const args=call?.args
   const chain=name==='Eq.trans'&&args.length===6
   const lifted=name==='congrArg'&&args.length===6
   const reverse=name==='Eq.symm'&&args.length===4
   const normal=name==='Mathlib.Tactic.Ring.of_eq'&&args.length===6
   if(remaining--<=0||(!chain&&!lifted&&!reverse&&!normal)){
    link(parent,'Inspect equality',name||preview(z,path),path)
    return
   }
   const detail=add(parent,'details','')
   detail.className='sumBranch'
   detail.open=parent===equalities||current.startsWith(path+'/')
   if(normal){
    add(detail,'summary','Both sides reduce to the same expression')
    link(detail,'Common normal form',preview(z,args[3]),args[3])
    link(detail,'Left side',preview(z,args[1]),args[1])
    link(detail,'Left normalization','Inspect proof',args[4])
    link(detail,'Right side',preview(z,args[2]),args[2])
    link(detail,'Right normalization','Inspect proof',args[5])
    return
   }
   add(detail,'summary',chain?'Chain two equalities':lifted?'Apply the same function':'Reverse an equality')
   link(detail,'Rule',name,path)
   if(chain){
    link(detail,'Intermediate expression',preview(z,args[2]),args[2])
    identity(detail,args[4])
   }
   identity(detail,args.at(-1))
  }
  identity(equalities,selected.identity)
  equalities.open=current===selected.identity||current.startsWith(selected.identity+'/')
  link(panel,'Contradiction','0 < 0',selected.route)
  add(panel,'p','The equality link opens the rewrite. Ellipses mark omitted expressions.')
 }
 function showComposition(){
  const {rows,truncated}=argument
  if(!rows[0].title)return
  const group=add(host,'section','')
  group.className='composition'
  add(group,'b','Proof composition')
  let step=rows[0]
  for(const row of rows){
   if((current===row.route||current.startsWith(row.route+'/'))&&row.route.length>=step.route.length)step=row
  }
  const parents=consumers.get(step.route)||[]
  if(parents.length===1){
   const {parent,role}=parents[0]
   link(group,'Return to inference · '+role,parent.title,parent.route)
  }else if(parents.length){
   const list=add(group,'details','')
   list.open=true
   add(list,'summary','Uses reached · '+parents.length)
   parents.forEach(({parent,role},i)=>link(list,'Use '+(i+1)+' · '+role,parent.title,parent.route))
  }
  link(group,step.title||'Unresolved inference',step.name||step.opaque||preview(z,step.route),step.route)
  if(step.name){
   const {args}=applicationSpine(z,step.route)
   const term=i=>'('+preview(z,args[i])+')'
   if(step.name==='Eq.trans')add(group,'p',term(1)+' = '+term(2)+' = '+term(3))
   if(step.name==='sq_nonneg')add(group,'p','0 ≤ '+term(6)+'²')
   if(step.name==='le_of_not_gt')add(group,'p',term(2)+' ≤ '+term(3))
   if(step.name==='Mathlib.Tactic.Linarith.lt_irrefl')add(group,'p',term(2)+' < '+term(2))
  }
  if(step.route!==rows[0].route)link(group,'Return to result',rows[0].title,rows[0].route)
  if(step.elimination){
   const [major,...branches]=step.edges
   link(group,major.role,preview(z,major.path),major.path)
   if(branches.length){
    const fork=add(group,'div','')
    fork.className='flowBranches'
    if(branches.length!==2)fork.dataset.layout='stack'
    for(const {role,path,target} of branches){
     const column=add(fork,'div','')
     const row=byRoute.get(target)
     link(column,role,row?.title||row?.opaque||preview(z,target),target)
     if(path!==target)link(column,'Branch inputs',preview(z,path),path)
    }
   }else add(group,'p','No constructor branches.')
  }else if(step.edges.length){
   const premises=add(group,'div','')
   premises.className='premiseList'
   for(const {role,path,target} of step.edges){
    const row=byRoute.get(target)
    const label=row?.title||row?.opaque||preview(z,target)
    link(premises,role,label,target)
    if(path!==target)link(premises,'Full premise',preview(z,path),path)
   }
  }
  const trail=rewriteTrail(byRoute,step)
  if(trail.length){
   const list=add(group,'details','')
   list.open=trail.length>1
   add(list,'summary','Rewrite evidence · '+trail.length+(trail.length===12?' shown':''))
   for(const [j,{step:rewrite,reason,definition}] of trail.entries()){
    const name=reason.name||reason.title||reason.opaque
    const {args}=applicationSpine(z,rewrite.route)
    const next=args[rewrite.name==='Eq.mpr'?1:0]
    link(list,'Rewrite '+(j+1)+' · evidence',name,reason.route)
    link(list,'Remaining goal',preview(z,next,9),next)
    if(definition)link(list,'Open local proof',preview(z,definition.path.replace(/\/value$/,'/type')),definition.path)
   }
  }
  if(coverage.total){
   const list=add(group,'details','')
   add(list,'summary','Split occurrences · '+coverage.count+' of '+coverage.total.toLocaleString()+' reached')
   add(list,'p','The index includes conditional expressions in types and motives. Repeated nodes retain separate routes.')
   for(const [j,item] of coverage.samples.entries()){
    const label=item.reached?'Reached':item.name==='ite'||item.name==='dite'?'Conditional · index only':'Index only'
    link(list,(j+1)+' · '+label,item.name+' · node '+item.node,item.route)
   }
   if(coverage.total>64n)add(list,'p','First 64 shown. Use the case navigator for the rest.')
  }
  if(step.opaque)add(group,'p','The rule for this term is unknown. Inspect the application below.')
  showCertificate(group,step)
  if(sources.size){
   const list=add(group,'details','')
   add(list,'summary','Inputs reached · '+sources.size)
   for(const [path,use] of sources){
    const binder=follow(z,path).node
    link(list,'Referenced input',localName(z,binder)+' : '+preview(z,path+'/domain'),use)
   }
  }
  if(squares.length){
   const facts=add(group,'details','')
   add(facts,'summary','Nonnegative squares · '+squares.length+' uses')
   for(const row of squares){
    link(facts,'Square bound','0 ≤ ('+preview(z,row.edges[0].path)+')²',row.route)
   }
  }
  if(truncated)add(group,'p','Showing the first 1,536 steps. Further terms remain in the tree.')
 }
 function render(route){
  current=route
  selection=follow(z,route)
  for(const key of ['cases','reductions','locals'])selected[key]=index[key].enclosing(route)??selected[key]
  host.replaceChildren()
  add(host,'summary','Proof structure')
  const start=add(host,'section','')
  add(start,'b','Inputs and assumptions')
  if(!inputs.rows.length)link(start,'Full statement','No paired inputs','type')
  const selectedInput=inputs.rows.findIndex(row=>row.proof===current)
  const offset=selectedInput<0?0:Math.floor(selectedInput/6)*6
  for(const row of inputs.rows.slice(offset,offset+6)){
   const domain=row.proof+'/domain'
   const {node}=follow(z,domain)
   const domainHead=spine(z,node)
   const role=propositions.get(domainHead.name)===domainHead.args.length?'Assumption':'Input'
   const name=localName(z,follow(z,row.proof).node)
   link(start,role,name+' : '+preview(z,domain),row.proof)
   references(start,row.proof)
  }
  if(offset)link(start,'Earlier inputs','← '+offset+' preceding',inputs.rows[offset-6].proof)
  if(offset+6<inputs.rows.length)link(start,'More inputs','Next →',inputs.rows[offset+6].proof)
  if(inputs.remaining)link(start,'Statement','Inspect unpaired inputs','type')
  showComposition()
  let localGroup,localPath
  if(index.locals.total){
   const [group,path]=section('locals','Local step')
   localGroup=group
   localPath=path
   const name=localName(z,follow(z,path).node)
   link(group,'Binding',name+' : '+preview(z,path+'/type'),path)
   references(group,path)
   link(group,'Value',preview(z,path+'/value'),path+'/value')
  }
  for(const key of ['reductions','cases']){
   if(!index[key].total)continue
   const [group,path]=section(key,key==='cases'?'Case split':'Non-branching elimination')
   const rule=index.ruleAt(follow(z,path).node)
   const size=rule.branches.length
   if(size<2)add(group,'b',!size?'Empty elimination':rule.name.startsWith('Eq.')?'Equality transport':'Single case')
   const arg=i=>path+'/fn'.repeat(rule.arity-1-i)+'/arg'
   link(group,'Rule',rule.name,path)
   link(group,size>1?'Split on':'Major premise',preview(z,arg(rule.major)),arg(rule.major))
   const branches=add(group,'div','')
   branches.className='flowBranches'
   if(!size)add(group,'p','No constructors. There are no cases to prove.')
   if(size!==2)branches.dataset.layout='stack'
   if(!size)branches.remove()
   for(const [slot,ctor,roles] of rule.branches){
    const label=labels.get(ctor)||ctor
    const target=arg(slot)
    const {node}=follow(z,target)
    const text=roles.length&&z.kind[node]===6?localName(z,node)+' : '+preview(z,target+'/domain'):preview(z,target)
    const column=add(branches,'div','')
    if(size>1&&localPath&&(localPath===target||localPath.startsWith(target+'/'))){
     host.append(localGroup)
     const origin=link(localGroup,'Inside '+label.toLowerCase()+' branch',rule.name,target)
     localGroup.querySelector('.flowBar').after(origin)
    }
    link(column,label,text,target)
    let body=target
    for(const [i,role] of roles.entries()){
     const binder=follow(z,body).node
     if(z.kind[binder]!==6)break
     if(i){
      const kind=role==='ih'?(ctor==='Nat.succ'?'Induction hypothesis':'Recursive result'):'Case input'
      link(column,kind,localName(z,binder)+' : '+preview(z,body+'/domain'),body)
     }
     references(column,body)
     body+='/body'
    }
    const nested=index.cases.firstInside(body)??index.reductions.firstInside(body)
    if(body!==target)link(column,nested===body?'Nested elimination':'Body',preview(z,body),body)
    if(nested&&nested!==body)link(column,'Nested elimination',index.ruleAt(follow(z,nested).node).name,nested)
   }
  }
  if(localPath){
   const parent=index.cases.enclosing(localPath)
   if(parent&&parent!==selected.cases&&!localPath.startsWith(index.cases.at(selected.cases)+'/')){
    const owner=index.cases.at(parent)
    const origin=link(localGroup,'Enclosing elimination',index.ruleAt(follow(z,owner).node).name,owner)
    localGroup.querySelector('.flowBar').after(origin)
   }
  }
  const end=add(host,'section','')
  let goal='type'
  let node=z.type
  while(z.kind[node]===7||z.kind[node]===8){
   goal+='/body'
   node=z.children[node].at(-1)
  }
  link(end,'Conclusion',preview(z,goal),goal)
  let result=inputs.result?.proof||inputs.stop||'value'
  let body=follow(z,result).node
  while(z.kind[body]===8){
   result+='/body'
   body=z.children[body][2]
  }
  link(end,'Proof body',preview(z,result),result)
  if(z.kind[selection.node]===0){
   const binder=selection.scope[z.payloads[selection.node].index]
   if(binder){
    const back=link(end,'Selected use · return to binder',localName(z,binder.node),binder.path)
    back.className='flowSelection'
   }
  }
  showCall(current)
  const position=add(host,'details','')
  add(position,'summary','Exact route · node '+selection.node)
  add(position,'code',current)
  add(host,'p','Structural previews omit arguments. A label ending in * contains an operation whose definition was not checked here. Counts include nested types. Only recognized eliminations are shown. Slots use Lean 4.33.1 conventions. Select any label to inspect its exact term.')
  for(const fold of listed()){
   const open=folds.get(foldKey(fold))
   if(open!==undefined)fold.open=open||!!fold.querySelector('[aria-current]')
  }
 }
 return render
}

// Follow only explicit premise positions. Stop at unfamiliar calls, even if
// a familiar proof constant occurs somewhere in their arguments.
const compositionRules=new Map()
function register(name,arity,title,...roles){
 compositionRules.set(name,{arity,title,roles})
}
register('Exists.intro',4,'Give a witness','Witness','Verify')
register('Iff.intro',4,'Prove both implications','Forward','Reverse')
register('And.intro',4,'Prove the conjunction','Left fact','Right fact')
register('Not.intro',2,'Prove a negation','Derivation')
register('le_of_not_gt',5,'Exclude the strict reverse inequality','Contradiction')
register('lt_of_not_ge',5,'Exclude the reverse bound','Contradiction')
register('of_eq_true',2,'Reduce the proposition to True','Equality')
register('Eq.trans',6,'Chain equalities','First equality','Second equality')
register('Eq.mp',4,'Rewrite a proof','Type equality','Original proof')
register('Eq.mpr',4,'Rewrite a proof backwards','Type equality','Original proof')
register('Eq.symm',4,'Reverse equality','Equality')
register('Iff.mp',4,'Use equivalence forwards','Equivalence','Premise')
register('Iff.mpr',4,'Use equivalence backwards','Equivalence','Premise')
register('congrArg',6,'Apply a function to equal inputs','Input equality')
register('congr',8,'Replace function and input','Function equality','Input equality')
register('sq_nonneg',7,'Square is nonnegative','Base')
register('mul_pos',8,'Positive product','Left factor positive','Right factor positive')
function arithmetic(name,n,title,...roles){
 register('Mathlib.Tactic.Linarith.'+name,n,title,...roles)
}
arithmetic('eq_of_eq_of_eq',6,'Add equalities','First equality','Second equality')
register('pow_pos',8,'Positive power','Positive base','Exponent')
register('mul_nonneg',8,'Product of nonnegative factors','First bound','Second bound')
register('LT.lt.le',5,'Weaken a strict inequality','Strict bound')
arithmetic('eq_of_not_lt_of_not_gt',6,'Exclude both strict inequalities','Exclude <','Exclude >')
arithmetic('lt_irrefl',4,'Contradiction by irreflexivity','Strict self-inequality')
for(const [name,n] of [['add_lt_of_neg_of_le',9],['add_lt_of_le_of_neg',9],['add_nonpos',8],['add_neg',8]]){
 arithmetic(name,n,'Add bounds','First bound','Second bound')
}
for(const name of ['lt_of_lt_of_eq','le_of_le_of_eq','lt_of_eq_of_lt','le_of_eq_of_le']){
 arithmetic(name,7,'Combine a bound and an equality','First fact','Second fact')
}
for(const name of ['mul_nonpos','mul_neg','mul_eq']){
 arithmetic(name,8,'Scale a relation','Relation','Coefficient sign')
}
for(const name of ['sub_nonpos_of_le','sub_neg_of_lt']){
 arithmetic(name,7,'Move terms to one side','Bound')
}

register('mul_nonneg_of_nonpos_of_nonpos',11,'Product of nonpositive factors','First bound','Second bound')
register('mul_pos_of_neg_of_neg',11,'Product of negative factors','First bound','Second bound')
register('sub_eq_zero_of_eq',5,'Subtract equal terms','Equality')
register('le_of_lt',5,'Weaken a strict inequality','Strict bound')
register('eq_self',2,'Reflexivity','Term')
register('eq_true',2,'Prove a proposition true','Proof')
register('Real.sq_sqrt',2,'Square a square root','Nonnegative input')
register('Mathlib.Tactic.Ring.of_eq',6,'Compare ring normal forms','Left normalization','Right normalization')
register('Mathlib.Tactic.CancelDenoms.derive_trans',8,'Clear denominators','First equality','Second equality')
register('Mathlib.Tactic.CancelDenoms.sub_subst',9,'Substitute in a difference','First substitution','Second substitution')
register('Mathlib.Tactic.Linarith.mul_zero_eq',7,'Zero product','First fact','Second fact')
register('Mathlib.Tactic.Linarith.zero_mul_eq',7,'Zero product','First fact','Second fact')
register('Int.emod_eq_of_lt',4,'Reduce the remainder','Lower bound','Upper bound')
register('Mathlib.Tactic.CancelDenoms.add_subst',9,'Substitute in a sum','First substitution','Second substitution')

register("congrFun'",6,'Apply equal functions','Function equality','Input')
register('Finset.sum_congr',9,'Compare finite sums','Same index set','Pointwise equality')
register('Mathlib.Tactic.FieldSimp.eq_eq_cancel_eq',11,'Cancel a common denominator','Left rewrite','Right rewrite','Nonzero denominator')
register('Mathlib.Tactic.FieldSimp.eq_mul_of_eq_eq_eq_mul',12,'Rewrite a product','First equality','Second equality','Third equality','Product identity')
register('Mathlib.Tactic.FieldSimp.subst_add',13,'Rewrite a sum of fractions','First rewrite','Second rewrite','Third rewrite','Fourth rewrite')

// Routes, not node IDs, distinguish repeated uses under different binders.
export function composition(z,limit=1536,index=null){
 const rows=[],seen=new Set()
 function descend(path){
  let node=follow(z,path).node
  while([6,8,10].includes(z.kind[node])){
   path+=z.kind[node]===10?'/expr':'/body'
   node=z.children[node].at(-1)
  }
  return path
 }
 function enqueue(path,parent,role){
  const route=descend(path)
  if(seen.has(route))return route
  seen.add(route)
  rows.push({route,parent,role,edges:[]})
  return route
 }
 enqueue('value',null,'Result')
 let truncated=false
 for(const row of rows){
  const {route,edges}=row
  const {node,scope}=follow(z,route)
  const call=applicationSpine(z,route)
  const rule=call&&compositionRules.get(call.name)
  // Only saturated occurrences in the same packet may introduce branches.
  const elimination=index?.ruleAt(node)
  function edge(role,path,recurse=true){
   if(recurse&&rows.length>=limit)truncated=true
   const target=recurse&&rows.length<limit?enqueue(path,route,role):path
   edges.push({role,path,target})
  }
  if(z.kind[node]===0){
   const binder=scope[z.payloads[node].index]
   if(binder&&z.kind[binder.node]===8){
    row.title='Use local fact '+localName(z,binder.node)
    edge('Definition',binder.path+'/value')
   }else if(binder){
    row.title='Use '+localName(z,binder.node)
    edge('Binder',binder.path,false)
   }
  }else if(z.kind[node]===5&&!call){
   let head=node,path=route
   while(z.kind[head]===5){
    head=z.children[head][0]
    path+='/fn'
   }
   if(z.kind[head]===6&&path===route+'/fn'){
    row.title='Apply an anonymous function'
    edge('Function body',path+'/body')
    edge('Input',route+'/arg',false)
   }else if(z.kind[head]===0){
    const binder=scope[z.payloads[head].index]
    if(binder){
     row.title='Apply '+localName(z,binder.node)
     edge('Function',path,false)
     edge('Last input',route+'/arg',false)
    }
   }
  }else if(index&&call?.name==='id'&&call.args.length===2){
   row.name=call.name
   row.title='Pass the supplied term through'
   edge('Supplied term',call.args[1])
  }else if(index&&call?.name==='Eq.refl'&&call.args.length===2){
   row.name=call.name
   row.title='Reflexivity'
   edge('Equal sides',call.args[1],false)
  }else if(index&&call?.name==='Decidable.byContradiction'&&call.args.length===3){
   row.name=call.name
   row.title='Derive a contradiction'
   edge('Assume the negation',call.args[2])
  }else if(index&&['if_pos','if_neg'].includes(call?.name)&&call.args.length===6){
   row.name=call.name
   const positive=call.name==='if_pos'
   row.title=positive?'Select the then expression':'Select the else expression'
   edge('Condition',call.args[0],false)
   edge(positive?'Condition holds':'Condition fails',call.args[2])
   edge('Selected expression',call.args[positive?4:5],false)
  }else if(elimination){
   const {name,arity,major,branches}=elimination
   const arg=i=>route+'/fn'.repeat(arity-1-i)+'/arg'
   row.name=name
   row.elimination=true
   const induction=branches.some(([, ,roles])=>roles.includes('ih'))
   row.title=!branches.length?'Empty elimination':
    induction&&name.startsWith('Nat.')?'Induction on a natural number':
    induction?'Recursive elimination':branches.length>1?'Split into cases':
    name.startsWith('Eq.')?'Transport along equality':'Single case'
   edge(branches.length>1?'Split on':'Major premise',arg(major))
   for(const [slot,ctor] of branches)edge(labels.get(ctor)||ctor,arg(slot))
  }else if(index&&call&&rules.has(call.name)&&call.args.length>rules.get(call.name).arity){
   // Further application is separate from the saturated elimination.
   const extra=call.args.length-rules.get(call.name).arity
   const prefix=route+'/fn'.repeat(extra)
   row.title='Apply the elimination result'
   edge('Elimination',prefix)
   edge('Last input',route+'/arg',false)
  }else if(call?.name==='Mathlib.Tactic.FieldSimp.NF.eval_cons_mul_eval_cons_neg'&&call.args.length===9){
   row.title='Cancel opposite powers'
   row.name=call.name
   edge('Nonzero base',call.args[4])
   edge('Remaining product',call.args[8])
  }else if(rule&&rule.arity===call.args.length){
   row.title=rule.title
   row.name=call.name
   if(call.name==='Eq.trans')edge('Middle term',call.args[2],false)
   for(const [i,role] of rule.roles.entries()){
    edge(role,call.args[call.args.length-rule.roles.length+i],!['Witness','Base','Term','Input','Exponent'].includes(role))
   }
  }
  if(!row.title)row.opaque=call?.name||preview(z,route)
 }
 return {rows,truncated}
}

// Compare arithmetic syntax while ignoring instance dictionaries. Keep the
// syntactic operands and type parameters. Unknown heads require node identity.
const operators=new Map([['HAdd.hAdd','+'],['HSub.hSub','−'],['HMul.hMul','×'],['HDiv.hDiv','/'],['HPow.hPow','^']])
function sameArithmetic(z,a,b){
 const stack=[[a,b]]
 for(let budget=512;stack.length&&budget>0;budget--){
  const [i,j]=stack.pop()
  if(i===j)continue
  const x=spine(z,i),y=spine(z,j)
  if(!x.name||x.name!==y.name||x.args.length!==y.args.length)return false
  if(!dictionary(z,x.name,x.args)||!dictionary(z,y.name,y.args))return false
  let slots
  if(operators.has(x.name)&&x.args.length===6)slots=[0,1,2,4,5]
  else if(x.name==='Neg.neg'&&x.args.length===3)slots=[0,2]
  else if(x.name==='OfNat.ofNat'&&x.args.length===3)slots=[0,1]
  else return false
  for(const slot of slots)stack.push([x.args[slot],y.args[slot]])
 }
 return !stack.length
}

const relations=new Set(['LE.le','LT.lt','GE.ge','GT.gt'])
function dictionary(z,name,args){
 const slots=name==='OfNat.ofNat'?3:operators.has(name)||name==='Int.floor'?4:2
 if(args.length!==(name==='OfNat.ofNat'?3:slots+(operators.has(name)||relations.has(name)?2:1)))return
 let budget=256
 function shape(i){
  if(--budget<0)return '?'
  if(z.kind[i]===9&&z.payloads[i].literalKind==='natVal')return '#'
  const {name:h,args:a}=spine(z,i)
  if(!h||!/^[_a-zA-Z0-9.]+$/.test(h))return '?'
  return h+(a.length?'('+a.map(shape).join(',')+')':'')
 }
 const key=name+':'+args.slice(0,slots).map(shape).join(',')
 return standardArithmetic.has(key)?key:undefined
}

// Bindings are identified by their introducing occurrence, never by label.
// Unknown operations do not inherit ordinary arithmetic notation.
export function arithmeticTree(z,path){
 const {node,scope}=follow(z,path)
 let budget=4096
 function read(i){
  if(--budget<0)return
  const p=z.payloads[i]
  if(z.kind[i]===0){
   const b=scope[p.index]
   if(!b)return
   const label=localName(z,b.node)
   if(!/^[\p{L}_][\p{L}\p{N}_]*$/u.test(label))return
   const duplicate=scope.slice(Number(p.index)+1).some(x=>localName(z,x.node)===label)
   const type=spine(z,z.children[b.node][0]).name
   if(!['Real','Int','Nat'].includes(type))return
   return {op:'var',binder:b.path,type,label:duplicate?label+'_'+b.path.split('/').length:label}
  }
  if(z.kind[i]===9&&p.literalKind==='natVal')return {op:'nat',value:String(p.value)}
  const {name,args}=spine(z,i)
  if(['Real.exp','Real.sin','Real.cos','Real.sqrt'].includes(name)&&args.length===1){
   const arg=read(args[0])
   if(arg)return {op:name,args:[arg]}
   return
  }
  const instance=dictionary(z,name,args)
  if(!instance)return
  if(name==='OfNat.ofNat'){
   const n=read(args[1])
   if(n?.op==='nat')return {op:name,instance,value:n.value}
   return
  }
  const children=args.slice(operators.has(name)||relations.has(name)?-2:-1).map(read)
  if(children.every(Boolean))return {op:name,instance,args:children}
 }
 return read(node)
}

const comparisonSymbols={'LE.le':'≤','GE.ge':'≥','GT.gt':'>','LT.lt':'<'}
export function displayArithmetic(t){
 if(!t)return '…'
 if(t.op==='var')return t.label
 if(t.value!==undefined)return t.value
 const [a,b]=t.args.map(displayArithmetic)
 if(t.op==='Neg.neg')return '(−('+a+'))'
 if(t.op.startsWith('Real.'))return t.op.slice(5)+'('+a+')'
 if(t.op.startsWith('Int.'))return t.op.slice(4)+'('+a+')'
 return '('+a+' '+(operators.get(t.op)||comparisonSymbols[t.op])+' '+b+')'
}
export function formula(z,path){
 return displayArithmetic(arithmeticTree(z,path))
}
// Check a proposed occurrence against the actual packet, including the
// ordered paths through addition and the binder reached at each use.
export function preservesTerm(z,root,t,candidate){
 if(!t.expr.startsWith(root.expr+'/')&&t.expr!==root.expr)return false
 if(t.proof!==root.proof+t.expr.slice(root.expr.length))return false
 let expected=root
 while(expected.children){
  const next=expected.children.find(c=>t.expr===c.expr||t.expr.startsWith(c.expr+'/'))
  if(!next)return false
  expected=next
 }
 if(expected.expr!==t.expr||expected.sign!==t.sign)return false
 function check(i,scope,x){
  if(!x)return false
  if(z.kind[i]===0){
   const b=scope[z.payloads[i].index]
   return x.op==='var'&&b?.path===x.binder&&spine(z,z.children[b.node][0]).name===x.type
  }
  if(z.kind[i]===9)return x.op==='nat'&&String(z.payloads[i].value)===x.value
  const {name,args}=spine(z,i)
  if(!name||name!==x.op)return false
  const unary=['Real.sqrt','Real.exp','Real.cos','Real.sin'].includes(name)
  if(!unary&&(!x.instance||dictionary(z,name,args)!==x.instance))return false
  if(name==='OfNat.ofNat')return String(z.payloads[args[1]].value)===x.value
  const n=operators.has(name)?2:1
  return x.args?.length===n&&args.slice(-n).every((j,k)=>check(j,scope,x.args[k]))
 }
 const {node,scope}=follow(z,t.expr)
 return check(node,scope,candidate)
}

export function preservesConclusion(strict,proposedStrict,support,divide){
 return strict===proposedStrict&&(!divide||!strict||support.some(t=>t.sign==='<'))
}

// Pair a linear arithmetic derivation with the actual left expression of
// the strict bound. Split only when both sides agree on the two summands.
const additions=new Map([
 ['eq_of_eq_of_eq',[6,'=','=','=']],['le_of_eq_of_le',[7,'≤','=','≤']],
 ['lt_of_eq_of_lt',[7,'<','=','<']],['le_of_le_of_eq',[7,'≤','≤','=']],
 ['lt_of_lt_of_eq',[7,'<','<','=']],['add_nonpos',[8,'≤','≤','≤']],
 ['add_lt_of_le_of_neg',[9,'<','≤','<']],['add_lt_of_neg_of_le',[9,'<','<','≤']],
 ['add_neg',[8,'<','<','<']]
])
const linear='Mathlib.Tactic.Linarith.'
export function certificate(z,route){
 const at=p=>follow(z,p).node
 function match(path,name,n){
  const c=applicationSpine(z,path)
  return c?.name===name&&c.args.length===n?c.args:null
 }
 const root=match(route,linear+'lt_irrefl',4)
 if(!root)return
 const zero=match(root[2],'OfNat.ofNat',3)
 if(!zero||z.payloads[at(zero[1])].value!=='0')return
 function sameZero(path){
  const rhs=match(path,'OfNat.ofNat',3)
  return rhs&&arithmeticTree(z,path)&&at(rhs[0])===at(zero[0])&&at(rhs[1])===at(zero[1])
 }
 const rewrite=match(root[3],'Eq.mp',4)
 if(!rewrite)return
 const bound=match(rewrite[0],'LT.lt',4)
 if(!bound||!sameZero(bound[3])||!arithmeticTree(z,rewrite[0]))return
 const tree={expr:bound[2],proof:rewrite[3],sign:'<'}
 const terms=[],pending=[tree],levels=[]
 while(pending.length){
  if(terms.length+pending.length>128)return
  const term=pending.pop()
  const call=applicationSpine(z,term.proof)
  const rule=call?.name.startsWith(linear)&&additions.get(call.name.slice(linear.length))
  if(!rule){
   if(term.other&&!sameArithmetic(z,at(term.expr),at(term.other)))return
   if(!preservesTerm(z,tree,term,arithmeticTree(z,term.expr)))return
   term.number=terms.length+1
   terms.push(term)
   continue
  }
  const [arity,sign,left,right]=rule
  const args=call.args
  const sum=match(term.expr,'HAdd.hAdd',6)
  if(!sum||sign!==term.sign||args.length!==arity)return
  const [a,b]=call.name===linear+'add_lt_of_le_of_neg'?[5,4]:[arity===6?2:arity===7?3:4,arity===6?3:arity===7?4:5]
  if(arity===9&&!sameZero(args[6]))return
  const other=term.other?match(term.other,'HAdd.hAdd',6):null
  if(term.other&&(!other||!sameArithmetic(z,at(other[4]),at(args[a]))||!sameArithmetic(z,at(other[5]),at(args[b]))))return
  term.children=[{expr:sum[4],other:args[a],proof:args.at(-2),sign:left},
                 {expr:sum[5],other:args[b],proof:args.at(-1),sign:right}]
  levels.push(term)
  pending.push(term.children[1],term.children[0])
 }
 if(!terms.some(t=>t.sign==='<'))return
 for(const term of levels.reverse()){
  term.first=term.children[0].number??term.children[0].first
  term.last=term.children[1].number??term.children[1].last
 }
 return {route,tree,terms,identity:rewrite[2],sum:bound[2]}
}

// Recognize only literal positive integer multiples of 0 − b². The
// coefficient and base come from the signed expression, and the witness
// must use the same base in the same binder scope.
function weightedSquare(z,term,bases){
 if(term.sign!=='≤'||!bases.length)return
 const {node,scope}=follow(z,term.expr)
 let power=node,weight='1'
 function numeral(i){
  const n=spine(z,i)
  if(n.name==='OfNat.ofNat'&&n.args.length===3&&z.kind[n.args[1]]===9)return z.payloads[n.args[1]].value
 }
 const product=spine(z,node)
 if(product.name==='HMul.hMul'&&product.args.length===6){
  weight=numeral(product.args[4])
  if(!weight||!/^[1-9][0-9]*$/.test(weight))return
  power=product.args[5]
 }
 const diff=spine(z,power)
 if(diff.name!=='HSub.hSub'||diff.args.length!==6||numeral(diff.args[4])!=='0')return
 const square=spine(z,diff.args[5])
 if(square.name!=='HPow.hPow'||square.args.length!==6||numeral(square.args[5])!=='2')return
 for(const b of bases){
  const witness=follow(z,b.base)
  if(witness.scope.length!==scope.length||!scope.every((v,i)=>v.path===witness.scope[i].path))continue
  if(!b.label.includes('…')&&sameArithmetic(z,witness.node,square.args[4]))return {weight,base:b.label,route:b.route}
 }
}

// Compare arithmetic across binder depths by binder route, never by name.
function signReader(z,inputs){
 let budget=12000
 const key=path=>{
  if(--budget<0)return
  const {node,scope}=follow(z,path)
  if(z.kind[node]===0)return scope[z.payloads[node].index]?.path
  const {name,args}=spine(z,node)
  if(name==='OfNat.ofNat'&&args.length===3&&z.kind[args[1]]===9)return String(z.payloads[args[1]].value)
  if(name==='Real.sqrt'&&args.length===1){
   const operand=key(path+'/arg')
   if(operand)return 'sqrt('+operand+')'
  }
  if(operators.has(name)&&args.length===6){
   const a=key(path+'/fn/arg'),b=key(path+'/arg')
   if(a&&b)return '('+a+operators.get(name)+b+')'
  }
 }
 const facts=[]
 for(const route of inputs){
  const domain=applicationSpine(z,route+'/domain')
  if(domain.args.length!==4||!['LT.lt','GT.gt','LE.le','GE.ge'].includes(domain.name))continue
  if(spine(z,follow(z,domain.args[0]).node).name!=='Real')continue
  const [lo,hi]=domain.name.startsWith('G')?domain.args.slice(2).reverse():domain.args.slice(2)
  if(!arithmeticTree(z,route+'/domain'))continue
  const l=key(lo),h=key(hi)
  if(l&&h)facts.push({route,lo,hi,l,h,strict:domain.name.includes('T.')})
 }
 function sign(path,reverse=false){
  if(--budget<0)return
  const k=key(path)
  if(!k)return
  const text=formula(z,path)
  const a=path+'/fn/arg',b=path+'/arg'
  const {name}=spine(z,follow(z,path).node)
  const l=name==='HSub.hSub'?key(reverse?b:a):k
  const r=name==='HSub.hSub'?key(reverse?a:b):'0'
  if(reverse&&name!=='HSub.hSub')return
  const term=reverse?'−('+text+')':text
  const fact=facts.find(f=>f.h===l&&f.l===r)
  if(fact)return {rule:'Hypothesis',text:term,route:fact.route,strict:fact.strict,
   lower:formula(z,fact.lo),upper:formula(z,fact.hi)}
  if(reverse)return
  if(/^\d+$/.test(k))return {rule:'Numeral',text,route:path,strict:k!=='0'}
  if((name==='HPow.hPow'&&key(b)==='2')||(name==='HMul.hMul'&&key(a)===key(b)&&budget>0))
   return {rule:'Square',route:path,text,strict:false,base:formula(z,a)}
  if(name==='HAdd.hAdd'||name==='HMul.hMul'){
   const x=sign(a),y=sign(b)
   if(x&&y)return combine(name==='HAdd.hAdd'?'Sum':'Product',[x,y])
  }
 }
 function combine(rule,children){
  const sum=rule==='Sum'
  return {rule,children,text:'('+children.map(c=>c.text).join(sum?' + ':' × ')+')',
   strict:sum?children.some(c=>c.strict):children.every(c=>c.strict)}
 }
 function weight(atoms,negative){
  if(!atoms.length)return
  const signs=[]
  for(let i=0;i<atoms.length;i++){
   const a=atoms[i],b=atoms[i+1]
   if(b&&a.text===b.text&&sameArithmetic(z,a.node,b.node)){
    signs.push({rule:'Square',derived:true,origin:a.path,text:'('+a.text+') ^ 2',base:a.text,strict:false})
    i++
    continue
   }
   let proof=sign(a.path)
   if(!proof){
    proof=sign(a.path,true)
    if(!proof)return
    negative=!negative
   }
   signs.push(proof)
  }
  if(!negative)return signs.length===1?signs[0]:combine('Product',signs)
 }
 return {weight,combine,key,sign}
}

// Distribute signs only through real products and subtraction from zero.
// Keep each occurrence, including a second copy of the same factor.
function signedProduct(z,t){
 const real=i=>spine(z,i).name==='Real'
 const zero=i=>{
  const {name,args}=spine(z,i)
  return name==='OfNat.ofNat'&&args.length===3&&z.kind[args[1]]===9&&String(z.payloads[args[1]].value)==='0'
 }

  const atoms=[],pending=[t.expr]
  let negative=false
  while(pending.length){
   if(atoms.length+pending.length>64)return
   const path=pending.pop()
   const {node}=follow(z,path)
   const {name,args}=spine(z,node)
   if(args.length===6&&args.slice(0,3).every(real)){
    if(name==='HMul.hMul'){
     pending.push(path+'/arg',path+'/fn/arg')
     continue
    }
    if(name==='HSub.hSub'&&(zero(args[4])||(zero(args[5])&&spine(z,args[4]).name==='HMul.hMul'))){
     const reverse=zero(args[4])
     if(reverse)negative=!negative
     pending.push(path+(reverse?'/arg':'/fn/arg'))
     continue
    }
   }
   if(name==='Neg.neg'&&args.length===3&&real(args[0])){
    negative=!negative
    pending.push(path+'/arg')
    continue
   }
   atoms.push({node,path,text:formula(z,path)})
  }
  return {atoms,negative,number:t.number}
}

// Sparse integer polynomials over positive real binders. A monomial is a
// sorted string of variable IDs. Abort on unsupported syntax or size limits.
function normalizeWeight(z,signs,products,route){
 const limit=Symbol('unsupported')
 let budget=16000
 const vars=new Map()
 const unit=new Map([['',1n]])
 function put(p,m,c){
  if(--budget<0||m.length>16||p.size>128||c.toString().length>100)throw limit
  const next=(p.get(m)||0n)+c
  if(next)p.set(m,next)
  else p.delete(m)
 }
 function add(p,q,k=1n){
  const out=new Map(p)
  for(const [m,c] of q)put(out,m,c*k)
  return out
 }
 function mul(p,q){
  const out=new Map()
  for(const [x,a] of p)for(const [y,b] of q)put(out,[...x+y].sort().join(''),a*b)
  return out
 }
 function read(path){
  if(--budget<0)throw limit
  const {node,scope}=follow(z,path)
  if(z.kind[node]===0){
   const binder=scope[z.payloads[node].index]?.path
   if(!binder)throw limit
   if(!vars.has(binder)){
    const proof=signs.sign(path)
    if(!proof?.strict||proof.rule!=='Hypothesis'||vars.size>=8||
       [...vars.values()].some(v=>v.proof.text===proof.text))throw limit
    vars.set(binder,{id:String(vars.size),proof})
   }
   return new Map([[vars.get(binder).id,1n]])
  }
  const {name,args}=spine(z,node)
  if(name==='OfNat.ofNat'&&args.length===3&&z.kind[args[1]]===9){
   const value=String(z.payloads[args[1]].value)
   if(!/^\d{1,40}$/.test(value))throw limit
   return add(new Map(),unit,BigInt(value))
  }
  if(name==='Neg.neg'&&args.length===3)return add(new Map(),read(path+'/arg'),-1n)
  if(args.length!==6||!operators.has(name))throw limit
  const a=read(path+'/fn/arg'),b=read(path+'/arg')
  if(name==='HAdd.hAdd')return add(a,b)
  if(name==='HSub.hSub')return add(a,b,-1n)
  if(name==='HMul.hMul')return mul(a,b)
  if(name==='HPow.hPow'&&b.size===1&&b.get('')>=1n&&b.get('')<=8n){
   let power=unit
   for(let i=0n;i<b.get('');i++)power=mul(power,a)
   return power
  }
  throw limit
 }
 function half(m){
  let root=''
  for(let i=0;i<m.length;i+=2){
   if(m[i]!==m[i+1])return
   root+=m[i]
  }
  return root
 }
 // Cover negative cross terms with k (u ΣXᵢ − v Y)². Accept only if
 // coefficient subtraction leaves an entirely nonnegative polynomial.
 function split(p){
  const negatives=[...p].filter(([,c])=>c<0n)
  if(!negatives.length)return {rest:p}
  const roots=[...p].filter(([,c])=>c>0n).map(([m])=>half(m)).filter(m=>m!==undefined)
  for(const y of roots){
   const xs=roots.filter(x=>x!==y&&p.get([...x+y].sort().join(''))<0n)
   if(xs.length!==negatives.length)continue
   const need=negatives.reduce((k,[,c])=>k> -c?k:-c,0n)
   for(let u=1n;u<=6n;u++)for(let v=1n;v<=8n;v++){
    const d=2n*u*v,k=(need+d-1n)/d
    const base=new Map(xs.map(x=>[x,u]))
    base.set(y,-v)
    const rest=add(p,mul(base,base),-k)
    if(rest.size&&[...rest.values()].every(c=>c>0n))return {rest,xs,y,u,v,k}
   }
  }
 }
 try{
  let p=new Map()
  for(const {rest,negative} of products){
   let term=unit
   for(const a of rest)term=mul(term,read(a.path))
   p=add(p,term,negative?-1n:1n)
  }
  const result=split(p)
  if(!result||!result.rest.size||!vars.size)return
  const leaves=[...vars.values()].map(v=>v.proof)
  const numeral=n=>({rule:'Numeral',text:String(n),strict:true,derived:true,origin:route})
  const monomial=m=>[...m].map(i=>leaves[i].text).join(' × ')||'1'
  const terms=[]
  if(result.xs){
   const {xs,y,u,v,k}=result
   const base='('+u+' × ('+xs.map(monomial).join(' + ')+') − '+v+' × '+monomial(y)+')'
   terms.push(signs.combine('Product',[numeral(k),{rule:'Square',base,text:base+' ^ 2',origin:route,strict:false,derived:true}]))
  }
  for(const [m,c] of result.rest){
   const factors=[...m].map(i=>leaves[i])
   if(c!==1n||!m)factors.unshift(numeral(c))
   terms.push(factors.length===1?factors[0]:signs.combine('Product',factors))
  }
  const witness=signs.combine('Sum',terms)
  if(witness.text.length>2000)return
  const cyclic=vars.size===3&&[...p].some(([m])=>m)&&[...p].every(([m,c])=>
   p.get([...m].map(i=>String((Number(i)+1)%3)).sort().join(''))===c)
  return {...witness,normalized:true,cyclic:cyclic?leaves.map(v=>v.text):undefined}
 }catch(error){
  if(error!==limit)throw error
 }
}

function factorOpposite(z,parts,inputs,call,preferExpansion){
 const terms=parts.filter(p=>p.kind==='Opposite bound').map(p=>p.term)
 if(!terms.length||terms.length===parts.length||parts.some(p=>p.contribution.includes('…')))return
 const products=terms.map(t=>signedProduct(z,t))
 if(products.some(p=>!p))return
 const signs=signReader(z,inputs)
 const candidates=products[0].atoms.filter(a=>spine(z,a.node).name==='HSub.hSub')
 for(const base of candidates){
  const weights=[],proofs=[],residuals=[]
  for(const {atoms,negative,number} of products){
   const match=atoms.find(a=>sameArithmetic(z,a.node,base.node))
   if(!match)break
   const rest=atoms.filter(a=>a!==match)
   residuals.push({rest,negative})
   const proof=!rest.length&&!negative?{rule:'Numeral',text:'1',strict:true,derived:true,origin:match.path}:signs.weight(rest,negative)
   if(proof)proofs.push(proof)
   const product=atoms.filter(a=>a!==match&&a.text!=='1').map(a=>a.text).join(' × ')||'1'
   weights.push({number,path:match.path,text:negative?'−('+product+')':product})
  }
  if(weights.length!==terms.length)continue
  const expression=base.text+' × ('+weights.map(w=>w.text).join(' + ')+')'
  const upper=signs.key(call.args[3]),lower=signs.key(call.args[2])
  const shorter=terms.length===1||expression.length<terms.map(t=>formula(z,t.expr)).join(' + ').length
  if(shorter&&upper&&lower&&signs.key(base.path)==='('+upper+'−'+lower+')'){
   const direct=proofs.length===terms.length?signs.combine('Sum',proofs):null
   const expanded=terms.length>1||!direct?.strict?normalizeWeight(z,signs,residuals,base.path):null
   // A compact sign proof may have a cyclic multiplier even when no
   // expansion is needed for positivity. Preserve the original sign tree.
   const witness=direct?.strict&&(!preferExpansion||!expanded)
    ?{...direct,cyclic:expanded?.cyclic}:expanded
   if(expanded&&direct?.strict)expanded.alreadyPositive=true
   if(witness?.strict&&(witness.normalized||terms.length>1||proofs.some(p=>(p.children||[p]).some(c=>c.rule!=='Numeral'))))
    return {base:base.text,weights,expression,witness}
  }
  if(terms.length>1&&expression.length<terms.map(t=>formula(z,t.expr)).join(' + ').length)
   return {base:base.text,weights,expression}
 }
}

// A strategy is a reading of one compiled inequality proof. Attribute evidence
// to the summand whose sign proof contains the exact occurrence.
export function strategy(z,argument,c,{preferExpansion=false}={}){
 if(argument.truncated)return
 const root=argument.rows[0].route
 const call=applicationSpine(z,root)
 if(!call||!['le_of_not_gt','lt_of_not_ge'].includes(call.name)||call.args.length!==5)return
 if(!arithmeticTree(z,call.args[2])||!arithmeticTree(z,call.args[3])||
    c.terms.some(t=>!arithmeticTree(z,t.expr)))return
 const contrary=call.args[4]
 if(z.type!==undefined){
  let target='type'
  while(z.kind[follow(z,target).node]===7)target+='/body'
  const declared=arithmeticTree(z,target)
  const opposite=arithmeticTree(z,contrary+'/domain')
  if(!declared||!relations.has(declared.op)||!opposite||!relations.has(opposite.op))return
  const strict=call.name==='lt_of_not_ge'
  if(strict!==['GT.gt','LT.lt'].includes(declared.op)||strict===['GT.gt','LT.lt'].includes(opposite.op))return
 }
 if(c.route!==contrary+'/body'||z.kind[follow(z,contrary).node]!==6)return
 const inputs=new Set()
 let path='value'
 while(z.kind[follow(z,path).node]===6){
  const domain=applicationSpine(z,path+'/domain')
  if(['Eq','LT.lt','LE.le','GT.gt','GE.ge'].includes(domain?.name))inputs.add(path)
  path+='/body'
 }
 const hits=binderUses(z,contrary)
 if(hits.total>4096)return
 const uses=Array.from({length:hits.total},(_,i)=>hits.at(i+1))
 const auxiliary=signReader(z,inputs)
 const parts=c.terms.map(t=>{
  const facts=[],bases=[]
  for(const row of argument.rows){
   if(row.route!==t.proof&&!row.route.startsWith(t.proof+'/'))continue
   if(row.name==='sq_nonneg'){
    const base=row.edges[0].path
    bases.push({route:row.route,base,label:formula(z,base)})
   }
   for(const e of row.edges){
    if(e.role==='Binder'&&(e.path===contrary||inputs.has(e.path))){
     facts.push({route:row.route,binder:e.path,label:localName(z,follow(z,e.path).node)})
    }
   }
  }
  const usesGoal=uses.some(p=>p===t.proof||p.startsWith(t.proof+'/'))
  const kind=usesGoal?'Opposite bound':t.sign==='='?'Identities':bases.length?'Square bounds':facts.length?'Hypothesis bounds':'Other bounds'
  const expr=formula(z,t.expr)
  const contribution=expr.startsWith('(0 − ')&&expr.endsWith(')')?expr.slice(5,-1):'−('+expr+')'
  const product=!usesGoal&&t.sign!=='='&&!expr.includes('…')?signedProduct(z,t):null
  const reason=product?auxiliary.weight(product.atoms,!product.negative):undefined
  return {kind,facts,bases,term:t,contribution,reason,square:weightedSquare(z,t,bases)}
 })
 return {parts,factor:factorOpposite(z,parts,inputs,call,preferExpansion),contrary,root,independent:hits.total===0,strict:call.name==='lt_of_not_ge',
  lower:formula(z,call.args[2]),upper:formula(z,call.args[3])}
}
