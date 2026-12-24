// Run beside the three built sites with the worked reading guides.
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const fs=require('node:fs')
const assert=require('node:assert/strict')
const crypto=require('node:crypto')
async function test(browser,dir){
 const read=name=>JSON.parse(fs.readFileSync(dir+'/'+name+'.json','utf8'))
 const config=read('atlas.config'),books=read('books'),terms=read('atlas')
 const ev=config.replayEvidence,guide=JSON.parse(ev.guide)
 const server=spawn('python3',['-u','-m','http.server','0','--bind','127.0.0.1','--directory',dir],{stdio:['ignore','pipe','ignore']})
 const page=await browser.newPage()
 const errors=[]
 page.on('pageerror',err=>errors.push(err.message))
 page.setDefaultTimeout(18000)
 try{
  const [line]=await once(server.stdout,'data')
  const url='http://127.0.0.1:'+String(line).match(/port (\d+)/)[1]+'/'
  for(const step of guide.steps){
   const book=books.findIndex(b=>b.file===step.article)
   const items=books[book].claims.concat(books[book].passages)
   const claim=items.findIndex(i=>i.id===step.statement)
   const id=items[claim].ids.find(i=>terms[i].name===step.declaration)
   const open=async()=>{
    await page.goto('about:blank')
    await page.goto(url+'#'+new URLSearchParams({book,claim,mode:'article'}))
   }
   await open()
   const panel=page.locator('#reader [data-worked-step]')
   await panel.locator(':scope > summary').click()
   assert.equal(await panel.getAttribute('data-worked-step'),step.declaration)
   assert.ok((await panel.innerText()).includes(step.explanation))
   assert.ok((await panel.innerText()).includes(step.limit))
   assert.ok(!(await panel.innerText()).includes(step.answer))
   await panel.getByText(step.check,{exact:true}).click()
   assert.ok((await panel.innerText()).includes(step.answer))
   await panel.getByText(/Inspect Lean evidence/).click()
   assert.equal(await panel.locator('a').count(),step.references.length)
   for(const ref of step.references){
    const link=panel.locator('[data-worked-route="'+ref.route+'"]')
    const popup=page.waitForEvent('popup')
    await link.click()
    const tree=await popup
    tree.setDefaultTimeout(18000)
    const active=tree.locator('#finder .termTree button.active[data-route="'+ref.route+'"] b')
    try{
     assert.equal(await active.textContent(),ref.name)
    }catch(error){
     console.error(tree.url(),(await tree.locator('body').innerText()).slice(-450))
     throw error
    }
    const coords=new URLSearchParams(new URL(tree.url()).hash.slice(1))
    for(const [key,value] of Object.entries({book,claim,id}))assert.equal(coords.get(key),String(value))
    await tree.close()
   }
   await page.setViewportSize({width:390,height:844})
   assert(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
   console.log(dir,step.declaration,step.references.length,'routes, answer and narrow layout checked')
   if(dir==='balance'){
    const blocked=async()=>{
     await open()
     await page.locator('#reader [role=alert]').getByText(/Reading guide unavailable/).or(page.locator('#reader p[role=alert]')).first().waitFor()
     assert.equal(await panel.count(),0)
     assert.ok((await page.locator('#reader .prose').innerText()).includes('7.65'))
    }
    await page.route('**/terms/'+id+'.gz',r=>r.fulfill({body:fs.readFileSync(dir+'/terms/0.gz')}))
    await blocked()
    await page.unroute('**/terms/'+id+'.gz')
    await page.route('**/atlas.config.json',r=>r.fulfill({json:config}))
    for(const change of [g=>g.report='other',g=>g.steps[0].references[0].route='value']){
     const copy=structuredClone(guide)
     change(copy)
     ev.guide=JSON.stringify(copy)
     ev.guide_sha256=crypto.createHash('sha256').update(ev.guide).digest('hex')
     await blocked()
    }
    console.log('Substituted packet, different report and altered route rejected')
   }
  }
  assert.deepEqual(errors,[])
 }finally{server.kill();await page.close()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const dir of process.argv.slice(2))await test(browser,dir)}
 finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
