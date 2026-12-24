import {resultInputs} from './result-inputs.js'
import {escape as e,fetchTerm,follow,ports} from './term.js'
import {binderUses} from './locate.js'
import {pairedInputs,readerInputs} from './inputs.js'

const edition='744528a185191325cae46e0bfd1a46d517c2305ca9267731226a0bdd52ba90cd'

// Only contiguous applications count. Never cross a let, coercion or projection
// to recover a plausible head. Argument order includes Lean's implicit inputs.
export function applicationSpine(z,path){
 const root=path.replace(/(\/fn)+$/,'')
 let {node}=follow(z,root)
 let head=root
 const args=[]
 while(z.kind[node]===5){
  args.push(head+'/arg')
  node=z.children[node][0]
  head+='/fn'
 }
 if(!args.length||z.kind[node]!==4)return
 const name=z.payloads[node].name
 return {name,head,args:args.reverse()}
}

export function directCall(z,path,index){
 const call=applicationSpine(z,path)
 if(!call||!index.has(call.name))return
 return {...call,id:index.get(call.name)}
}

export function suppliedInputs(z,t,call,callee,expand=false){
 if(callee.name!==call.name)throw Error('Different declaration')
 const inputs=readerInputs(z,t.sha).rows
 const rows=[]
 // A let introduces a definition in the type, consuming no call argument.
 let typePath='type'
 function nextBinder(node){
  while(callee.kind[node]===8||callee.kind[node]===10){
   const local=callee.kind[node]===8
   typePath+=local?'/body':'/expr'
   node=callee.children[node][local?2:0]
  }
  return node
 }
 let type=nextBinder(callee.type)
 let expansion,used=0
 for(const path of call.args){
  let label,domain
  if(callee.kind[type]===7){
   label=callee.payloads[type].binderName||'anonymous'
   domain=typePath+'/domain'
   typePath+='/body'
   type=nextBinder(callee.children[type][1])
  }else{
   if(!expand)break
   expansion??=resultInputs(callee,type)
   if(!expansion||used>=expansion.labels.length)break
   label=expansion.labels[used++]
  }
  const {node,scope}=follow(z,path)
  let source='Expression',binder
  if(z.kind[node]===0){
   const local=scope[z.payloads[node].index]
   binder=local.path
   const input=inputs.find(row=>row.proof===binder||row.statement===binder)
   source=input?'Caller input '+input.label:'Local binder · '+(z.payloads[local.node].binderName||'anonymous')
  }else{
   let head=node
   while(z.kind[head]===5)head=z.children[head][0]
   if(z.kind[head]===4)source=(head===node?'Constant · ':'Application · ')+z.payloads[head].name
  }
  rows.push({label,path,source,binder,domain,result:used>0})
 }
 return {rows,expansion,partial:callee.kind[type]===7||used<(expansion?.labels.length??0)}
}

function button(path,label){
 return '<button data-route="'+e(path)+'">'+e(label)+' →</button>'
}

// Compute free de Bruijn levels relative to each subexpression. A shared node
// can occur under different binders. Resolve levels only at this argument root.
export function outerReferences(z,path){
 const {node,scope}=follow(z,path)
 const memo=new Map(),pending=[node]
 while(pending.length){
  const i=pending.pop()
  if(memo.has(i))continue
  const fields=ports[z.kind[i]],children=z.children[i]
  if(children.length!==fields.length||children.some(c=>!Number.isInteger(c)||c<0||c>=i))throw Error('Invalid argument graph')
  const missing=children.filter(c=>!memo.has(c))
  if(missing.length){pending.push(i,...missing);continue}
  const uses=new Map()
  if(z.kind[i]===0){
   const level=z.payloads[i].index
   if(!Number.isSafeInteger(level)||level<0)throw Error('Invalid variable index')
   uses.set(level,{count:1n,suffix:''})
  }
  for(const [j,child] of children.entries()){
   const port=fields[j]
   for(const [level,hit] of memo.get(child)){
    const outer=level-Number(port==='body')
    if(outer<0)continue
    const existing=uses.get(outer)
    if(existing)existing.count+=hit.count
    else uses.set(outer,{count:hit.count,suffix:'/'+port+hit.suffix})
   }
  }
  memo.set(i,uses)
 }
 return Array.from(memo.get(node),([level,{count,suffix}])=>{
  if(!scope[level])throw Error('Variable outside the caller scope')
  return {binder:scope[level].path,first:path+suffix,count:String(count)}
 })
}

// Follow only surrounding let values. The first path to a binder is a
// shortest one because the queue starts with every direct reference.
export function definitionPaths(z,refs){
 const seen=new Set(refs.map(r=>r.binder))
 const pending=refs.map(r=>[r])
 const definitions=new Map(),paths=[]
 for(const chain of pending){
  const binder=chain.at(-1).binder
  if(z.kind[follow(z,binder).node]!==8){
   if(chain.length>1)paths.push(chain)
   continue
  }
  const uses=outerReferences(z,binder+'/value')
  definitions.set(binder,uses)
  for(const use of uses){
   if(seen.has(use.binder))continue
   seen.add(use.binder)
   pending.push([...chain,use])
  }
 }
 return {definitions,paths}
}

function definitionPanel(z,t,row){
 const refs=row.binder?[{binder:row.binder,first:row.path}]:outerReferences(z,row.path)
 const {definitions,paths}=definitionPaths(z,refs)
 if(!definitions.size)return ''
 const inputs=readerInputs(z,t.sha).rows
 function name({binder}){
  const payload=z.payloads[follow(z,binder).node]
  return payload.declName||payload.binderName||'anonymous'
 }
 const lines=paths.map(chain=>{
  const last=chain.at(-1)
  const input=inputs.find(r=>r.proof===last.binder)
  const label=input?'Caller input '+input.label:'Local binder · '+name(last)
  const steps=chain.map((ref,i)=>{
   const source=i?'In the value of '+name(chain[i-1]):'In the supplied argument'
   return '<li>'+e(source)+'<br>'+button(ref.first,'Use of '+name(ref))+
    (definitions.has(ref.binder)?button(ref.binder+'/value','Value of '+name(ref)):button(ref.binder,'Binder of '+name(ref)))+'</li>'
  })
  return '<details data-chain-end="'+e(last.binder)+'"><summary>'+e(chain.map(name).join(' → '))+'</summary>'+
   '<p>'+e(label)+'</p><ol>'+steps.join('')+'</ol>'+
   (input?button(input.statement+'/domain','Caller statement'):'')+'</details>'
 })
 return '<details data-definition-paths><summary>What else do local definitions refer to? · '+paths.length+'</summary>'+
  '<p>Following the values of '+definitions.size+' local '+(definitions.size===1?'definition':'definitions')+
  ' reveals '+paths.length+' additional '+(paths.length===1?'binder':'binders')+'. Each path is one shortest example. The search stops at other binders and constants. It includes implicit arguments and does not prove necessity.</p>'+
  lines.join('')+'</details>'
}

function referencePanel(z,t,row){
 if(row.binder)return ''
 const refs=outerReferences(z,row.path)
 if(!refs.length)return '<p>No surrounding binder occurs in this expression. Constants may still carry assumptions.</p>'
 const inputs=readerInputs(z,t.sha).rows
 const lines=refs.map(({binder,first,count})=>{
  const {node}=follow(z,binder)
  const payload=z.payloads[node]
  const input=inputs.find(r=>r.proof===binder)
  const local=z.kind[node]===8
  const label=input?'Caller input '+input.label:(local?'Local definition · ':'Binder · ')+(payload.binderName||payload.declName||'anonymous')
  return '<p><b>'+e(label)+'</b> · '+count+(count==='1'?' occurrence':' occurrences')+'<br>'+
   button(first,'First use')+button(binder,'Binder')+
   (local?button(binder+'/value','Definition'):input?button(input.statement+'/domain','Caller statement'):'')+'</p>'
 })
 return '<details data-outer-references><summary>Which surrounding variables occur here? · '+refs.length+'</summary>'+
  '<p>Counts include types and implicit arguments. Each row follows one binder, even when names repeat. A reference alone does not establish necessity.</p>'+
  lines.join('')+'</details>'
}

export function callInputs(host,z,t,path,terms,index,indexDigest,signal,reported,locations,checkedCall){
 const calls=[directCall(z,path,index)]
 if(path.endsWith('/arg')){
  const parent=path.slice(0,-4)
  const enclosing=directCall(z,parent,index)
  if(enclosing)calls.push(enclosing)
  else if(z.kind[follow(z,path).node]===0){
   const spine=applicationSpine(z,parent)
   if(spine&&spine.args.includes(path)){
    const position=spine.args.indexOf(path)+1
    host.insertAdjacentHTML('beforeend','<div class="inputTrace argumentUse"><b>Argument '+position+' of '+spine.args.length+
     ' · '+e(spine.name.split('.').at(-1))+'</b><p>This counts supplied arguments, including implicit ones. The called declaration has no separate packet in this index.</p>'+
     button(spine.head,'Inspect the called constant')+'</div>')
   }
  }
 }
 for(const call of calls){
  if(!call)continue
  const box=document.createElement('details')
  box.className='callInputs inputTrace'
  const title=terms[call.id].title
  const selected=call.args.indexOf(path)
  box.innerHTML='<summary>'+e(selected<0?'Inputs to '+title:title+' · argument '+(selected+1))+'</summary><div role="status"></div>'
  host.append(box)
  const out=box.querySelector('div')
  let loaded=false
  box.ontoggle=async()=>{
   if(!box.open||loaded)return
   loaded=true
   out.textContent='Checking the called theorem…'
   try{
    if(terms.filter(item=>item.name===call.name).length!==1)throw Error('Ambiguous called declaration')
    const callee=await fetchTerm(call.id,terms[call.id],signal)
    if(!box.isConnected)return
    const {rows,partial,expansion}=suppliedInputs(z,t,call,callee,await indexDigest===edition)
    let warning='',pairs
    try{
     const roles=await reported(call.id)
     if(roles){
      pairs=await checkedCall?.(call)
      const matches=rows.map(({domain})=>domain&&roles.find(r=>!r.branch&&r.route===domain))
      for(const [i,r] of matches.entries()){
       if(!r)continue
       if((r.name||'anonymous')!==rows[i].label||typeof r.display!=='string'||
          typeof r.instance!=='boolean'||typeof r.proposition!=='boolean')throw Error()
      }
      for(const [i,r] of matches.entries()){
       if(!r)continue
       rows[i].role=r.instance?'Instance':r.proposition?'Hypothesis':'Parameter'
       rows[i].display=r.display
       rows[i].locals=r.locals
      }
     }
    }catch{pairs=null;warning='<p>Called theorem report unavailable. Only the archived argument positions are shown.</p>'}
    if(!box.isConnected)return
    if(pairs){
     for(const path of call.args.slice(rows.length)){
      rows.push({label:'Returned function input',source:'Additional application after the visible binders',path,result:true})
     }
    }
    const gap=call.args.length-rows.length
    out.innerHTML='<p>'+e(call.name)+'</p>'+warning+
      '<p>Arguments in Lean order, including implicit inputs. This shows how the call is written. Check the source of each premise separately.</p>'+
      (expansion?'<p><b>Applying the result · '+e(expansion.name)+'</b></p>'+
       '<p>This call uses the result as a function. In generic notation, supplying '+e(expansion.labels.join(', '))+' gives '+e(expansion.conclusion)+'.</p>'+
       '<a href="lean/ResultInputs.lean" target="_blank">Read the Lean equality proofs ↗</a>':'')+
      (partial?'<p>Partial application. More inputs remain.</p>':'')+
      (gap?'<p>'+gap+(gap===1?' trailing argument has':' trailing arguments have')+' no visible binder here. The result type may need unfolding.</p>':'')+
      (rows.length?'<label>Called theorem input<select>'+
       (selected>=rows.length?'<option value="" selected>Selected argument has no visible binder</option>':'')+rows.map(({label,result,role},i)=>
       '<option value="'+i+'"'+(i===selected?' selected':'')+'>'+(i+1)+(result?' · Result · ':role?' · '+role+' · ':' · ')+e(label)+'</option>').join('')+'</select></label><div></div>':'')+
      (path===call.head?'':button(call.head,'Called theorem here'))
    const select=out.querySelector('select')
    if(!select)return
    select.onchange=()=>{
     const row=rows[select.value]
     if(!row){out.querySelector('div').replaceChildren();return}
     const home=locations[call.id]?.[0]
     const link=route=>'#'+new URLSearchParams({book:home[0],claim:home[1],id:call.id,view:'tree',mode:'lean',route})
     const url=home&&row.domain?link(row.domain):null
     const definitions=row.locals?.length?
      '<details data-callee-locals><summary>Local definitions in scope · '+row.locals.length+'</summary>'+
       row.locals.map(local=>'<p><code>'+e(local.name+' := '+local.display)+'</code>'+
        (home?' <a target="_blank" rel="noopener" href="'+e(link(local.route))+'">Inspect definition ↗</a>':'')+'</p>').join('')+
      '</details>':''
     const pair=pairs?.[select.value]
     const comparison=pair?'<section data-call-types><p><b>Required at this call</b><br><code>'+e(pair.expected)+'</code></p>'+
      '<p><b>Inferred for the supplied argument</b><br><code>'+e(pair.actual)+'</code></p>'+
      '<p>Lean reported these types definitionally equal after applying earlier arguments. The printed forms can differ. This unsigned report does not check the article’s interpretation.</p></section>':''
     out.querySelector('div').innerHTML=(row.role?
      '<p><b>'+row.role+'</b> · <code>'+e(row.display)+'</code></p><p>Unsigned Lean report for the called declaration, before substitution of the caller’s arguments.</p>':'')+
      (url?'<p><a target="_blank" rel="noopener" href="'+e(url)+'">Inspect input in the called statement ↗</a></p>':'')+
      comparison+definitions+'<p>Supplied here · '+e(row.source)+'</p>'+
      (row.path===path?'Selected argument. ':button(row.path,'Inspect argument'))+
      (row.binder?button(row.binder,'Where it enters scope'):referencePanel(z,t,row))+definitionPanel(z,t,row)
    }
    select.onchange()
   }catch{
    loaded=false
    out.textContent='Could not match the called theorem. Close and reopen to retry.'
   }
  }
 }
}

// Match the absolute binder occurrence inside this caller, including local lets.
// The index provides one saved reference per declaration, not every call site.
export async function sharedProofs(z,t,targets,load){
 const byBinder=new Map()
 for(const target of targets){
  const route='value'+t.links.value[target]
  const call=applicationSpine(z,route)
  if(!call)continue
  if(call.head!==route)throw Error('Different call head')
  const {packet,record}=await load(target)
  const {rows}=suppliedInputs(z,t,call,packet)
  let pairs
  for(const {binder,path:argument,domain} of rows){
   if(!binder)continue
   const input=record.inputs.find(r=>r.route===domain)
   if(!input?.proposition||input.instance||input.branch)continue
   if(!byBinder.has(binder))byBinder.set(binder,[])
   const omitted=!!record.omissions?.some(test=>test.route===domain)
   const use={target,route,argument,domain,display:input.display,omitted}
   byBinder.get(binder).push(()=>{
    pairs??=pairedInputs(packet,'').rows
    const pair=pairs.find(r=>r.statement+'/domain'===domain)
    const proof=pair?.proof??null
    const refs=proof?binderUses(packet,proof):null
    return {...use,proof,first_use:refs?.total?refs.at(1):null,references:refs?.total??null}
   })
  }
 }
 const groups=[]
 for(const [binder,entries] of byBinder){
  if(entries.length<2)continue
  const uses=entries.map(read=>read())
  if(new Set(uses.map(u=>u.target)).size<2)continue
  const data=z.payloads[follow(z,binder).node]
  groups.push({binder,name:data.declName??data.binderName,uses})
 }
 return groups
}

export function sharedPanel(z,id,terms,locations,book,claim,targets,load){
 const panel=document.createElement('details')
 panel.className='axioms sharedInputs'
 const add=(parent,tag,text)=>{
  const el=document.createElement(tag)
  el.textContent=text
  parent.append(el)
  return el
 }
 const title='Which steps receive the same proof?'
 const summary=add(panel,'summary',title)
 add(panel,'p','One saved call per indexed declaration. Only direct arguments to non-instance hypotheses are compared. Each hypothesis is shown before substitution. Counts include nested types. They cannot establish necessity.')
 const status=add(panel,'p','')
 status.setAttribute('role','status')
 function link(host,label,target,route){
  const choices=locations[target]
  const location=choices.find(([b,c])=>b===book&&c===claim)??choices.find(([b])=>b===book)??choices[0]
  if(!location)return
  const a=add(host,'a',label+' ↗')
  a.href='#'+new URLSearchParams({book:location[0],claim:location[1],id:target,mode:'lean',view:'tree',route})
  a.target='_blank'
  a.rel='noopener'
  host.append(' ')
 }
 async function show(){
  status.textContent='Checking archived calls…'
  try{
   const groups=await sharedProofs(z,terms[id],targets,load)
   const fragment=document.createDocumentFragment()
   for(const {name,binder,uses} of groups){
    const detail=add(fragment,'details','')
    detail.dataset.sharedBinder=binder
    const count=new Set(uses.map(u=>u.target)).size
    const contrast=uses.some(u=>u.omitted)
    add(detail,'summary',(name||'Local proof')+' · '+count+' declarations'+(contrast?' · Omission checked':''))
    detail.open=contrast||groups.length===1
    link(add(detail,'p',''),'Caller binder',id,binder)
    for(const use of uses){
     const entry=add(detail,'p','')
     add(entry,'strong',terms[use.target].name)
     entry.append(document.createElement('br'))
     add(entry,'code',use.display)
     entry.append(document.createElement('br'))
     link(entry,'Argument',id,use.argument)
     link(entry,'Hypothesis',use.target,use.domain)
     if(use.references)link(entry,use.references===1?'Only reference':'First of '+use.references.toLocaleString('en-US')+' references',use.target,use.first_use)
     else if(use.proof)link(entry,'No explicit references',use.target,use.proof)
     else entry.append('Proof binder unresolved.')
     if(use.omitted)add(detail,'p','The unsigned replay reports that Lean accepted this declaration without that hypothesis. Other steps retain their own assumptions.')
    }
   }
   status.textContent=groups.length?'Shared local proofs · '+groups.length:'No shared local proof found in these calls.'
   panel.append(fragment)
  }catch{
   status.textContent='Comparison unavailable. Check the replay and proof packets.'
  }
 }
 panel.addEventListener('toggle',function open(){
  if(!panel.open)return
  panel.removeEventListener('toggle',open)
  show()
 })
 return panel
}
