import {config} from './config.js'
import {digest} from './clauses.js'
import {readingEdition} from './editions.js'
import {fetchTerm,follow} from './term.js'

async function checkedBytes(path,pin){
 const response=await fetch(path,{cache:'no-cache'})
 if(!response.ok)throw Error()
 const bytes=await response.arrayBuffer()
 const hash=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),b=>b.toString(16).padStart(2,'0')).join('')
 if(hash!==pin)throw Error()
 return bytes
}

// The theorem object alone can stay identical when an imported definition changes.
export async function checkedSupport(){
 const pin=config.pins?.annotations
 if(!pin)return {pin:null}
 const plan=JSON.parse(new TextDecoder().decode(await checkedBytes('annotations.json',pin)))
 const modules=Object.entries(plan.lean_support||{})
 const files=new Map()
 for(const {frequencies:spec} of plan.statements){
  if(!spec)continue
  if(!/^[A-Za-z0-9_][A-Za-z0-9_.-]*[.]csv$/.test(spec.file))throw Error()
  if(!files.has(spec.file)){
   const bytes=await checkedBytes('datasets/'+spec.file,spec.sha256)
   files.set(spec.file,{bytes,hash:spec.sha256})
  }
  if(files.get(spec.file).hash!==spec.sha256)throw Error()
 }
 for(const [name,sha] of modules){
  if(!/^[A-Za-z_][A-Za-z_0-9]*$/.test(name))throw Error()
  await checkedBytes('lean/'+name+'.lean',sha)
 }
 return {pin:modules.length||files.size?pin:null,plan,files}
}

export function citations(books,terms,bookDigest,indexDigest){
 async function link(book,claim,fragment,id=null,route=null){
  const args={book,claim,mode:'article'}
  if(id!==null)Object.assign(args,{mode:'lean',id,view:'tree',route})
  const parts=['atlas-citation/1',await bookDigest,await indexDigest,await digest(fragment),book,claim,id,route]
  const {pin}=await checkedSupport()
  if(pin){parts[0]='atlas-citation/2';parts.push(pin)}
  args.anchor=await digest(JSON.stringify(parts))
  return '#'+new URLSearchParams(args)
 }

 async function resolve(params){
  const book=Number(params.get('book')),claim=Number(params.get('claim'))
  const b=books[book],c=b.claims[claim]
  if(c.kind==='passage')throw Error()
  const id=params.has('id')?Number(params.get('id')):null,route=params.get('route')
  if(id!==null&&!c.ids.includes(id))throw Error()
  const article=await readingEdition(b,c,book+'-'+claim)
  if(article.problem)throw Error()
  const expected=new URLSearchParams((await link(book,claim,article.fragment,id,route)).slice(1))
  const actual=new URLSearchParams(params)
  expected.sort()
  actual.sort()
  if(actual.toString()!==expected.toString())throw Error()
  if(id===null)return {article}
  const packet=await fetchTerm(id,terms[id])
  follow(packet,route)
  return {article,packet}
 }

 function button(parent,modal,book,claim,fragment,id=null,route=null){
  const control=document.createElement('button')
  control.type='button'
  control.className='strategy'
  control.textContent=id===null?'Cite this claim':'Cite this step'
  control.onclick=async()=>{
   let hash
   try{hash=await link(book,claim,fragment,id,route)}
   catch{
    if(control.isConnected)modal('Citation unavailable','<p>Check the annotation plan, frequency CSVs and local Lean support files.</p>')
    return
   }
   if(!control.isConnected)return
   const url=new URL(location.href)
   url.hash=hash
   url.search=''
   url.username=url.password=''
   modal('Citation link','<p>This link checks the indexed manuscript, claim text, proof index and any declared frequency CSVs and local Lean support files. It does not certify the interpretation or include private reviews. Use the same reader version at the destination.</p>')
   const box=document.getElementById('modal')
   const source=document.createElement('p')
   source.textContent=books[book].claims[claim].title+(id===null?'':' · '+terms[id].name+' · '+route)
   source.style.overflowWrap='anywhere'
   const input=document.createElement('input')
   input.setAttribute('aria-label','Citation URL')
   input.style.width='100%'
   input.readOnly=true
   input.value=url.href
   const copy=document.createElement('button')
   copy.textContent='Copy link'
   copy.onclick=async()=>{
    try{await navigator.clipboard.writeText(input.value);copy.textContent='Copied'}
    catch{input.select();copy.textContent='Select and copy the link above'}
   }
   box.append(source,input,copy)
   input.select()
  }
  parent.append(control)
 }
 return {resolve,button,link}
}
