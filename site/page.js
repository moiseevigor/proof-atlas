const byId=id=>document.getElementById(id)
const dialog=document.querySelector('dialog')
const urls=[]
byId('open').onclick=()=>dialog.showModal()
byId('close').onclick=()=>dialog.close()
byId('copy').onclick=async()=>{
  try{
    await navigator.clipboard.writeText(byId('commands').textContent)
    byId('copy').textContent='Copied'
  }catch{byId('copy').textContent='Select and copy the commands above'}
}
function clear(){
  urls.splice(0).forEach(url=>URL.revokeObjectURL(url))
  byId('output').replaceChildren()
  byId('status').textContent=''
}
byId('paper').onchange=byId('lean').onchange=clear
function link(name,body,type){
  const a=document.createElement('a')
  a.href=URL.createObjectURL(new Blob([body],{type}))
  urls.push(a.href)
  a.download=name
  a.textContent='Download '+name
  byId('output').append(a)
}
async function hash(bytes){
  const digest=await crypto.subtle.digest('SHA-256',bytes)
  return Array.from(new Uint8Array(digest),n=>n.toString(16).padStart(2,'0')).join('')
}
function decode(bytes){
  const text=new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(bytes)
  if(/^\uFEFF|\0|\r(?!\n)/.test(text)||!text.trim())throw Error('Use nonempty UTF-8 text without a byte order mark.')
  return text
}
async function transcript(bytes){
  const pdf=await import('./example/pdf.min.mjs')
  pdf.GlobalWorkerOptions.workerSrc=new URL('./example/pdf.worker.min.mjs',location.href).href
  const doc=await pdf.getDocument({data:bytes,isEvalSupported:false,disableFontFace:true}).promise
  try{
    if(doc.numPages>300)throw Error('Use a PDF of at most 300 pages.')
    const pages=[]
    for(let i=1;i<=doc.numPages;i++){
      byId('status').textContent='Reading page '+i+' of '+doc.numPages+'…'
      const page=await doc.getPage(i)
      const content=await page.getTextContent()
      pages.push(content.items.map(t=>(t.str||'')+(t.hasEOL?'\n':' ')).join('').trim())
      page.cleanup()
    }
    const text=pages.join('\n\n')
    if(!text.trim())throw Error('No text layer found. Run OCR locally or supply text.')
    return new TextEncoder().encode(text)
  }finally{await doc.destroy()}
}
async function leanFiles(files){
  const modules=new Map()
  for(const file of files){
    if(!/^[A-Za-z_]\w*\.lean$/.test(file.name))throw Error('Use simple module names such as Result.lean.')
    const module=file.name.slice(0,-5), bytes=await file.arrayBuffer(), text=decode(bytes)
    if(modules.has(module)||text.includes('\r'))throw Error('Use unique Lean filenames and LF line endings.')
    const direct=Array.from(text.matchAll(/^\s*import[ \t]+([A-Za-z_]\w*)[ \t]*(?:--.*)?$/gm),m=>m[1])
    modules.set(module,{module,text,direct,sha256:await hash(bytes)})
  }
  for(const entry of modules.values()){
    const seen=new Set(),pending=[...entry.direct]
    while(pending.length){
      const name=pending.pop()
      if(['Init','Std','Lean'].includes(name)||seen.has(name))continue
      if(name===entry.module)throw Error('Cyclic Lean imports.')
      if(!modules.has(name))throw Error('Include '+name+'.lean or use the local tools for library projects.')
      seen.add(name)
      pending.push(...modules.get(name).direct)
    }
    entry.imports=[...seen].sort()
  }
  return [...modules.values()]
}
byId('prepare').onclick=async()=>{
  clear()
  const file=byId('paper').files[0], files=[...byId('lean').files]
  const controls=['prepare','paper','lean'].map(byId)
  controls.forEach(el=>el.disabled=true)
  try{
    if(!file||!/^[^.][^/\\]*\.(pdf|tex|txt|md)$/i.test(file.name))throw Error('Choose a manuscript first.')
    if(files.length>30||[file,...files].reduce((n,f)=>n+f.size,0)>25000000)throw Error('Use at most 30 Lean files and 25 MB in total.')
    byId('status').textContent='Preparing the editor…'
    const pdf=/\.pdf$/i.test(file.name)
    const bytes=pdf?await transcript(await file.arrayBuffer()):await file.arrayBuffer()
    const source=decode(bytes).replaceAll('\r\n','\n')
    const name=pdf?'transcript.txt':file.name
    const sha256=await hash(bytes)
    const paper={file:name,sha256,key:'article-'+sha256.slice(0,20),name:name.replace(/\.[^.]+$/,''),question:'',lead:'',groups:[[0,'Argument','']],statements:[]}
    const modules=await leanFiles(files)
    const response=await fetch('./editor.txt')
    if(!response.ok)throw Error('Editor unavailable. Try the local installation.')
    const template=await response.text()
    const payload=JSON.stringify({paper,source,modules,archive:null,generated:{},tables:[]}).replaceAll('<','\\u003c')
    if(!template.includes('ATLAS_PAYLOAD'))throw Error('Unexpected editor template.')
    link('review.html',template.replace('ATLAS_PAYLOAD',()=>payload),'text/html')
    if(pdf)link(name,bytes,'text/plain')
    byId('status').textContent=(pdf?'Check the extracted text and save transcript.txt. ':'')+'Open review.html, select passages and download plan.json. Keep the sources and plan together.'
    const code=document.createElement('pre')
    code.textContent='proof-atlas annotate '+"'"+name.replaceAll("'", "'\\''")+"'"+' plan.json edition'+(files.length?' --compile':'')+'\nproof-atlas serve edition'
    byId('output').append(code)
  }catch(error){byId('status').textContent=error.message}
  finally{controls.forEach(el=>el.disabled=false)}
}

const steps=document.querySelectorAll('.steps button')
const reason=byId('reason')
const map=document.querySelector('.proofMap')
for(const [index,step] of steps.entries()){
  step.onclick=()=>{
    for(const other of steps)other.setAttribute('aria-pressed',String(other===step))
    map.dataset.step=String(index)
    reason.textContent=step.dataset.reason
    map.querySelector('a').href=step.dataset.href
  }
}
function revealExample(){
  const item=document.getElementById(location.hash.slice(1))
  if(item?.matches('.cases details'))item.open=true
}
window.addEventListener('hashchange',revealExample)
revealExample()
