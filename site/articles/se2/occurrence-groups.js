import {ports} from './term.js'

// A root is the statement or value. A type edge below that root enters
// a binder's domain or a let declaration's type, even inside a proof.
const isType=field=>field==='domain'||field==='type'
export function occurrenceGroups(z,name){
 const outside=new Float64Array(z.kind.length)
 const inside=new Float64Array(z.kind.length)
 for(let i=0;i<z.kind.length;i++){
  const fields=ports[z.kind[i]]
  if(fields.length!==z.children[i].length)throw Error('Unknown constructor shape')
  if(z.kind[i]===4&&z.payloads[i].name===name)outside[i]=1
  for(let j=0;j<fields.length;j++){
   const child=z.children[i][j]
   if(!(child<i))throw Error('Invalid child order')
   if(isType(fields[j]))inside[i]+=outside[child]
   else outside[i]+=outside[child]
   inside[i]+=inside[child]
  }
  if(!Number.isSafeInteger(outside[i]+inside[i]))throw Error('Count exceeds exact range')
 }
 function count(root,within){
  if(!['type','value'].includes(root)||typeof within!=='boolean')throw Error('Unknown group')
  return (within?inside:outside)[z[root]]
 }
 function size(node,crossed,within){
  if(crossed)return within?inside[node]+outside[node]:0
  return within?inside[node]:outside[node]
 }
 function at(root,within,rank){
  const total=count(root,within)
  if(!Number.isSafeInteger(rank)||rank<1||rank>total)throw Error('Invalid occurrence number')
  let node=z[root],route=root,crossed=false
  while(z.kind[node]!==4){
   const fields=ports[z.kind[node]]
   const slot=z.children[node].findIndex((child,j)=>{
    const n=size(child,crossed||isType(fields[j]),within)
    if(rank<=n)return true
    rank-=n
    return false
   })
   if(slot<0)throw Error('Missing position')
   crossed ||= isType(fields[slot])
   route+='/'+fields[slot]
   node=z.children[node][slot]
  }
  return route
 }
 function locate(path){
  const [root,...steps]=path.split('/')
  const within=steps.some(isType)
  const total=count(root,within)
  let rank=1,node=z[root],binder=null,route=root
  for(const field of steps){
   const fields=ports[z.kind[node]],slot=fields.indexOf(field)
   if(slot<0)throw Error('Invalid field')
   for(let j=0;j<slot;j++)rank+=size(z.children[node][j],!!binder||isType(fields[j]),within)
   if(!binder&&isType(field))binder={path:route,name:z.payloads[node].binderName||'unnamed binder'}
   node=z.children[node][slot]
   route+='/'+field
  }
  if(z.kind[node]!==4||z.payloads[node].name!==name)throw Error('Different constant')
  return {root,within,rank,total,binder}
 }
 return {count,at,locate}
}

// Only the current name needs a count table. Ordinary proof navigation
// never builds a table unless the reader opens the comparison.
export function compareOccurrences(z,visit){
 let cachedName,groups,returnPath,reopen=false
 function jump(path){
  reopen=true
  visit(path)
 }
 return function render(context,path,node){
  if(returnPath===path)returnPath=null
  if(returnPath){
   const back=document.createElement('button')
   back.textContent='← Return to constant'
   back.dataset.route=returnPath
   back.onclick=()=>{reopen=true}
   context.append(back)
  }
  if(z.kind[node]!==4)return
  const name=z.payloads[node].name
  const details=document.createElement('details')
  details.className='occurrenceGroups'
  const summary=document.createElement('summary')
  const inside=path.split('/').slice(1).some(isType)
  summary.textContent=(inside?'In a binder type · ':'')+'Compare uses of '+name.split('.').at(-1)
  details.append(summary)
  context.append(details)
  function populate(){
   if(!details.open||details.children.length>1)return
   try{
    if(name!==cachedName){
     groups=occurrenceGroups(z,name)
     cachedName=name
    }
    const here=groups.locate(path)
    const source=document.createElement('p')
    source.textContent='Exact Lean name · '+name
    details.append(source)
    const table=document.createElement('table')
    table.innerHTML='<thead><tr><th>Root</th><th>Outside binder types</th><th>Inside binder types</th></tr></thead>'
    const body=table.createTBody()
    for(const root of ['type','value']){
     const row=body.insertRow()
     const heading=document.createElement('th')
     heading.scope='row'
     heading.textContent=root==='type'?'Statement':'Value'
     row.append(heading)
     for(const within of [false,true]){
      const cell=row.insertCell(),count=groups.count(root,within)
      if(!count){cell.textContent='0';continue}
      const button=document.createElement('button')
      button.textContent=count.toLocaleString('en-US')
      button.dataset.group=root+'-'+(within?'inside':'outside')
      const current=root===here.root&&within===here.within
      button.setAttribute('aria-label',heading.textContent+(within?' inside':' outside')+' binder types · '+count+' paths')
      if(current){
       button.setAttribute('aria-current','location')
       button.disabled=true
      }else button.onclick=()=>jump(groups.at(root,within,1))
      cell.append(button)
     }
    }
    details.append(table)
    const selected=document.createElement('p')
    selected.textContent=(here.root==='type'?'Statement':'Value')+' · '+(here.within?'inside a binder type':'outside binder types')+' · '+here.rank+' of '+here.total
    selected.setAttribute('role','status')
    details.append(selected)
    if(here.total>1){
     const form=document.createElement('form')
     form.innerHTML='<label>Path <input type="number" min="1" required></label><button>Open path</button>'
     const input=form.querySelector('input')
     input.value=here.rank
     input.max=here.total
     form.onsubmit=event=>{
      event.preventDefault()
      if(input.valueAsNumber!==here.rank)jump(groups.at(here.root,here.within,input.valueAsNumber))
     }
     details.append(form)
    }
    if(here.binder){
     const button=document.createElement('button')
     button.textContent='Inspect binder '+here.binder.name+' →'
     button.dataset.route=here.binder.path
     button.onclick=()=>{returnPath=path}
     details.append(button)
    }
    const note=document.createElement('p')
    note.textContent='Inside means the path enters a parameter or local definition’s type. A value includes these types. Paths outside them may still be implicit arguments. Counts alone cannot show necessity.'
    details.append(note)
   }catch{
    const warning=document.createElement('p')
    warning.textContent='Path counts unavailable for this expression.'
    details.replaceChildren(summary,warning)
   }
  }
  details.ontoggle=populate
  if(reopen){
   reopen=false
   details.open=true
   populate()
   summary.focus({preventScroll:true})
   summary.scrollIntoView({block:'nearest'})
  }
 }
}
