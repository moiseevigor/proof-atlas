// Private offline stress test. Never log the Lean excerpts.
const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const fs=require('node:fs'),zlib=require('node:zlib'),crypto=require('node:crypto')
async function check(browser,root,port,book){
 const read=name=>fs.readFileSync('build/'+root+'/'+name)
 const claims=JSON.parse(read('books.json'))[book].claims
 const terms=JSON.parse(read('atlas.json'))
 const excerpts=new Map()
 const ids=claims.flatMap(c=>c.ids)
 for(const id of new Set(ids)){
  const bytes=zlib.gunzipSync(read('terms/'+id+'.gz'))
  assert.equal(crypto.createHash('sha256').update(bytes).digest('hex'),terms[id].sha)
  const {name,lean}=JSON.parse(bytes)
  assert.equal(name,terms[id].name)
  excerpts.set(id,lean)
 }
 const page=await browser.newPage()
 await page.goto('http://127.0.0.1:'+port+'/#book='+book+'&mode=article')
 await page.waitForSelector('#reader .prose')
 await page.waitForTimeout(1400)
 const stats=await page.evaluate(async sources=>{
  const {leanMarkup}=await import('./continuous.js')
  const box=document.createElement('div')
  const pre=document.createElement('pre')
  for(const s of sources){
   pre.innerHTML=leanMarkup(s,true)
   if(pre.textContent!==s)throw Error('Source changed')
  }
  const texts=sources.map(s=>{
   const pos=s.search(/:=\s*by\b/)
   return pos<0?s:s.slice(0,pos).trimEnd()
  })
  const trials=[]
  for(let i=0;i<5;i++)for(const color of [i%2===0,i%2!==0]){
   box.replaceChildren()
   const start=performance.now()
   for(const text of texts){
    const node=document.createElement('pre')
    if(color)node.innerHTML=leanMarkup(text)
    else node.textContent=text
    box.append(node)
   }
   const ms=performance.now()-start
   for(let j=0;j<texts.length;j++)if(box.children[j].textContent!==texts[j])throw Error('Excerpt changed')
   trials.push({color,ms:Math.round(ms*10)/10,elements:box.querySelectorAll('*').length})
  }
  return {longest:Math.max(...sources.map(s=>s.length)),chars:texts.join('').length,trials}
 },ids.map(id=>excerpts.get(id)))
 console.log(JSON.stringify({port,book,links:ids.length,unique:excerpts.size,...stats}))
 await page.close()
}
;(async()=>{
 const b=await chromium.launch({channel:'chrome'})
 try{
  await check(b,'ux-se2-34b6f22',8897,1)
  await check(b,'se3-switch-preview',8898,0)
 }finally{await b.close()}
})().catch(err=>{console.error(err);process.exitCode=1})