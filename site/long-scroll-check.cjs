const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const base=process.env.ATLAS_URL||'http://127.0.0.1:8897/'
;(async()=>{
 const b=await chromium.launch({channel:'chrome'})
 try{
 for(const width of [1440,390]){
  const page=await b.newPage({viewport:{width,height:900},hasTouch:width<500})
  const errors=[],packets=[]
  page.on('pageerror',err=>errors.push(err.message))
  page.on('request',req=>{if(req.url().includes('/terms/'))packets.push(req.url())})
  await page.goto(base+'#book=1&claim=0&mode=geometry&view=read&id=1647&layout=paper')
  await page.waitForFunction(()=>document.querySelectorAll('#stream article').length===38&&![...document.querySelectorAll('article .prose')].some(p=>p.textContent==='Loading…'))
  await page.click('#paperTools')
  assert(await page.isVisible('#book'))
  await page.keyboard.press('Escape')
  assert(!await page.isVisible('#book'))
  const check=await page.evaluate(async()=>{
   const out=[]
   const stream=document.getElementById('stream')
   for(const n of [1,2,7,17,37,35,7,1,0]){
    const slot=stream.querySelector('[data-section="'+n+'"]')
    const pos=()=>Math.round(slot.getBoundingClientRect().top-stream.getBoundingClientRect().top)
    stream.scrollTop+=pos()-12
    await new Promise(resolve=>setTimeout(resolve,560))
    const key=document.getElementById('reader').dataset.key
    out.push([n,key,pos(),document.getElementsByTagName('*').length])
   }
   return out
  })
  console.log(width,JSON.stringify(check),'packets',packets.length,errors)
  for(const [section,key,top] of check){
   assert.equal(key,'1-'+section)
   assert(Math.abs(top-12)<3)
  }
  assert.equal(packets.length,0)
  assert(check.at(-1)[3]<12000)
  await page.click('#coverage')
  await page.locator('#reader [data-links]').first().click()
  await page.waitForSelector('#evidence #proof[data-ready]')
  assert.deepEqual(errors,[])
  assert(packets.length>=1)
  await page.close()
 }
 }finally{await b.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
