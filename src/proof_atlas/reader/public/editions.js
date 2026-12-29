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
  const fragment=await text('read/'+key+'.html')
  if(JSON.stringify(entry.links)===JSON.stringify(claim.ids)&&await digest(fragment)===entry.html)
   return {fragment,lines}
 }catch{
  // Preserve the checked statement even when the rendering cannot be read.
 }
 editions=undefined
 if(!located)return {problem:'This statement could not be located in the indexed edition.'}
 return {problem:'The reading view could not be matched to this manuscript.',lines}
}
