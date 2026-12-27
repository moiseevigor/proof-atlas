const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const base=process.env.ATLAS_URL||'http://127.0.0.1:8881/'
;(async()=>{
 const b=await chromium.launch(process.env.CHROME?{channel:'chrome'}:{})
 try{
 for(const width of [1440,390]){
  const p=await b.newPage({viewport:{width,height:900}})
  await p.route('**/read/0-*.html',async r=>{
   await new Promise(resolve=>setTimeout(resolve,r.request().url().endsWith('0-2.html')?650:150))
   await r.continue().catch(()=>{})
  })
  await p.goto(base+'admissions/#mode=lean&view=lean&claim=2&id=0')
  await p.waitForFunction(()=>document.querySelector('#reader')?.dataset.key&&![...document.querySelectorAll('article .prose')].some(el=>el.textContent==='Loading…'))
  await p.waitForTimeout(1000)
  const key=await p.getAttribute('#reader','data-key')
  const offset=await p.evaluate(()=>document.querySelector('[data-section="2"]').getBoundingClientRect().top-document.querySelector('#stream').getBoundingClientRect().top)
  console.log(width,key,offset,p.url())
  assert.equal(key,'0-2')
  assert(Math.abs(offset-10)<3)
  await p.waitForSelector('#proof>pre')
  await p.close()
 }
 }finally{await b.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
