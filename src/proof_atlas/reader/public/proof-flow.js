import {applicationSpine} from './call-inputs.js'
import {binderUses} from './locate.js'
import {follow,ports} from './term.js'

// Zero-based argument positions in fully applied Lean constants. Count the
// saturated prefix once, even when its result is itself applied.
const rules=new Map([
 ['Or.casesOn',{arity:6,major:3,branches:[[4,'Left'],[5,'Right']]}],
 ['Or.elim',{arity:6,major:3,branches:[[4,'Left'],[5,'Right']]}],
 ['Or.rec',{arity:6,major:5,branches:[[3,'Left'],[4,'Right']]}],
 ['Decidable.casesOn',{arity:5,major:2,branches:[[3,'False'],[4,'True']]}],
 ['Nat.recAux',{arity:4,major:3,branches:[[1,'Zero'],[2,'Successor']]}],
 ['Nat.rec',{arity:4,major:3,branches:[[1,'Zero'],[2,'Successor']]}],
 ['ite',{arity:5,major:1,branches:[[3,'Then'],[4,'Else']]}],
 ['dite',{arity:5,major:1,branches:[[3,'Then'],[4,'Else']]}]
])

function spine(z,node){
 const args=[]
 while(z.kind[node]===5 && args.length<7){
  const [fn,arg]=z.children[node]
  args.push(arg)
  node=fn
 }
 return {node,name:z.kind[node]===4?z.payloads[node].name:null,args:args.reverse()}
}

function splitAt(z,node){
 if(z.kind[node]!==5)return null
 const {name,args}=spine(z,node)
 const rule=rules.get(name)
 return rule && args.length===rule.arity?{name,...rule}:null
}

// Index the stored graph once. Unrank a path by subtracting whole subtrees.
// Sharing changes the number of occurrences, never the identity of a route.
export function stepIndex(z){
 const cases=[],locals=[]
 for(let i=0;i<z.kind.length;i++){
  let splits=splitAt(z,i)?1n:0n
  let lets=z.kind[i]===8?1n:0n
  for(const child of z.children[i]){
   if(!Number.isInteger(child)||child<0||child>=i)throw Error('Invalid proof graph')
   splits+=cases[child]
   lets+=locals[child]
  }
  cases.push(splits)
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
 return {cases:index(cases,i=>splitAt(z,i)),locals:index(locals,i=>z.kind[i]===8)}
}

const binary=new Map([
 ['Eq',[3,'=']],['Ne',[3,'≠']],['LT.lt',[4,'<']],['LE.le',[4,'≤']],
 ['And',[2,'∧']],['Or',[2,'∨']],['Iff',[2,'↔']],['HMod.hMod',[6,'%']],
 ['HAdd.hAdd',[6,'+']],['HMul.hMul',[6,'×']],['HPow.hPow',[6,'^']]
])
const propositions=new Map([['Eq',3],['Ne',3],['LT.lt',4],['LE.le',4],['And',2],['Or',2],['Iff',2],['Not',1],['Exists',2],['True',0],['False',0]])
function localName(z,node){
 const p=z.payloads[node]
 return (p.binderName||p.declName||'_').split('._@.')[0]
}

// Small structural previews only. Keep the actual term one click away.
function preview(z,path){
 const {node,scope}=follow(z,path)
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
  if(name==='OfNat.ofNat'&&args.length===3)return sub(args[1])
  const op=binary.get(name)
  if(name==='Or'&&depth<6&&args.length===2)return '('+sub(args[0])+' ∨ …)'
  if(op&&args.length===op[0]){
   const text=sub(args.at(-2))+' '+op[1]+' '+sub(args.at(-1))
   return depth===6?text:'('+text+')'
  }
  if(name==='Not'&&args.length===1)return '¬ '+sub(args[0])
  if(name&&args.length&&args.length<=2&&depth>=4){
   const text=name+' '+args.map(sub).join(' ')
   return depth===6?text:'('+text+')'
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
 return show(node,6)
}

export function proofFlow(host,z,inputs,visit){
 const index=stepIndex(z)
 const selected={cases:1n,locals:1n}
 let current,selection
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
 function render(route){
  current=route
  selection=follow(z,route)
  for(const key of Object.keys(index))selected[key]=index[key].enclosing(route)??selected[key]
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
  if(index.cases.total){
   const [group,path]=section('cases','Case split')
   const rule=splitAt(z,follow(z,path).node)
   const arg=i=>path+'/fn'.repeat(rule.arity-1-i)+'/arg'
   link(group,'Rule',rule.name,path)
   link(group,'Split on',preview(z,arg(rule.major)),arg(rule.major))
   const branches=add(group,'div','')
   branches.className='flowBranches'
   for(const [slot,label] of rule.branches){
    const target=arg(slot)
    const {node}=follow(z,target)
    const text=z.kind[node]===6?localName(z,node)+' : '+preview(z,target+'/domain'):preview(z,target)
    const column=add(branches,'div','')
    if(localPath&&(localPath===target||localPath.startsWith(target+'/'))){
     host.append(localGroup)
     const origin=link(localGroup,'Inside '+label.toLowerCase()+' branch',rule.name,target)
     localGroup.querySelector('.flowBar').after(origin)
    }
    link(column,label,text,target)
    if(z.kind[node]===6)references(column,target)
    let body=target
    if(z.kind[node]===6){
     body+='/body'
     const next=follow(z,body).node
     if((rule.name==='Nat.rec'||rule.name==='Nat.recAux')&&slot===2&&z.kind[next]===6){
      link(column,'Induction hypothesis',localName(z,next)+' : '+preview(z,body+'/domain'),body)
      references(column,body)
      body+='/body'
     }
    }
    const nested=index.cases.firstInside(body)
    if(body!==target)link(column,nested===body?'Nested split':'Body',preview(z,body),body)
    if(nested&&nested!==body)link(column,'Nested split',splitAt(z,follow(z,nested).node).name,nested)
   }
  }
  if(localPath){
   const parent=index.cases.enclosing(localPath)
   if(parent&&parent!==selected.cases&&!localPath.startsWith(index.cases.at(selected.cases)+'/')){
    const owner=index.cases.at(parent)
    const origin=link(localGroup,'Enclosing split',splitAt(z,follow(z,owner).node).name,owner)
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
  add(host,'p','Structural previews omit arguments. Counts include nested types. Only recognized split forms are shown. Select any label to inspect its exact term.')
 }
 return render
}
