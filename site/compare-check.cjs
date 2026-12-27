const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const base=process.env.ATLAS_URL||'http://127.0.0.1:8881/'
;(async()=>{
 const b=await chromium.launch(process.env.CHROME?{channel:'chrome'}:{})
 try{
  for(const width of [1440,390]){
   const page=await b.newPage({viewport:{width,height:900}})
   const errors=[]
   page.on('pageerror',err=>errors.push(err.message))
   for(const fail of [false,true]){
    if(fail)await page.route('**/terms/1.gz',route=>route.fulfill({body:'mismatched packet'}))
    await page.goto(base+'gallery/collatz/reader/#mode=article&compare=1')
    await page.click('#articleReview .indexAll')
    await page.getByText('Index complete',{exact:true}).waitFor()
    const rows=page.locator('#articleReview .pair')
    assert.equal(await rows.count(),2)
    if(fail){
     assert.match(await rows.last().locator('pre').textContent(),/unavailable or unmatched/)
     assert.match(await page.locator('#articleReview [role=status]').textContent(),/1 unavailable/)
    }else{
     const text=await rows.last().locator('pre').textContent()
     assert.match(text,/theorem/)
     const input=page.locator('#articleReview input')
     await input.fill(text.trim().slice(0,30).replace(/\s+/g,' '))
     assert(await rows.last().isVisible())
     await input.fill('no-such-passage-zz')
     assert.equal(await page.locator('#articleReview .pair:visible').count(),0)
     await input.fill('')
     await rows.first().locator('button:has-text("Inspect proof")').click()
     await page.waitForSelector('main[data-mode=lean] #proof[data-ready]')
    }
    await page.goto('about:blank')
   }
   assert.deepEqual(errors,[])
   console.log(width,'index, text search, open proof, rejected damaged packet')
   await page.close()
  }
 }finally{await b.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
