import {digest} from './clauses.js'

const sources=new Map()
async function text(file){
 const response=await fetch(file,{cache:'no-cache'})
 if(!response.ok)throw Error('Unavailable file')
 return response.text()
}

export async function checkedSource(book){
 if(!sources.has(book.sha)){
  const source=await text(book.file)
  if(await digest(source)!==book.sha)throw Error('Manuscript mismatch')
  sources.set(book.sha,source.split(/\r?\n/))
 }
 return sources.get(book.sha)
}

const packed=new WeakMap()
let editions
export async function passagePin(key){
 editions??=JSON.parse(await text('read/editions.json'))
 return editions[key]?.html
}
export async function checkedPdf(book,file){
 await checkedSource(book)
 editions??=JSON.parse(await text('read/editions.json'))
 const entry=editions[book.file]
 const response=await fetch(file,{cache:'no-cache'})
 if(!response.ok)throw Error('Missing PDF')
 const data=new Uint8Array(await response.arrayBuffer())
 const hash=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',data)),x=>x.toString(16).padStart(2,'0')).join('')
 if(entry?.source!==book.sha||hash!==entry.pdf){
  editions=undefined
  throw Error('PDF edition mismatch')
 }
 return data
}

export async function readingEdition(book,claim,key){
 let lines,located=false
 try{
  lines=await checkedSource(book)
 }catch{
  return {problem:'The source manuscript is missing or its edition could not be verified.'}
 }
 try{
  editions??=JSON.parse(await text('read/editions.json'))
  const entry=editions[key]
  located=entry?.source===book.sha&&entry.claim===claim.id&&
    entry.lines[0]===claim.line&&entry.lines[1]===claim.end
  if(!located)throw Error('Statement location mismatch')
  const fragment=packed.get(book)?.fragments[key]??await text('read/'+key+'.html')
  if(JSON.stringify(entry.links)===JSON.stringify(claim.ids)&&await digest(fragment)===entry.html)
   return {fragment,lines,htmlHash:entry.html,plain:packed.get(book)?.plainClaims?.[key]}
 }catch{
  // Preserve the checked statement even when the rendering cannot be read.
 }
 editions=undefined
 if(!located)return {problem:'This statement could not be located in the indexed edition.'}
 return {problem:'The reading view could not be matched to this manuscript.',lines}
}

export async function checkedArticle(book,index){
 editions??=JSON.parse(await text('read/editions.json'))
 const pin=editions[book.file]
 if(!pin?.article)return null
 await checkedSource(book)
 const response=await fetch('read/article-'+index+'.json.gz')
 if(!response.ok)throw Error('Missing HTML article')
 const stream=response.body.pipeThrough(new DecompressionStream('gzip'))
 const raw=await new Response(stream).text()
 if(pin.source!==book.sha||await digest(raw)!==pin.article)throw Error('Article edition mismatch')
 const data=JSON.parse(raw)
 if(data.source!==book.sha)throw Error('Manuscript mismatch')
 if(data.fragments)packed.set(book,{fragments:data.fragments,plainClaims:data.plainClaims})
 data.linkedPDF=pin.linkedPDF
 return data
}
