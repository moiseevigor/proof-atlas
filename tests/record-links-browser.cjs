const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {createInterface}=require('node:readline')
const assert=require('node:assert/strict')
const fs=require('node:fs')
async function test(){
 const baseline=process.argv.includes('--baseline')
 const server=spawn('python3',['-u','-c',`
from http.server import ThreadingHTTPServer,SimpleHTTPRequestHandler
ThreadingHTTPServer.request_queue_size=128
with ThreadingHTTPServer(('127.0.0.1',0),SimpleHTTPRequestHandler) as server:
 print(server.server_port)
 server.serve_forever()
`],{cwd:'sites',stdio:['ignore','pipe','ignore']})
 let browser
 try{
  const {value:port}=await createInterface({input:server.stdout})[Symbol.asyncIterator]().next()
  const origin='http://127.0.0.1:'+port+'/'
  browser=await chromium.launch({channel:'chrome'})
  const page=await browser.newPage({viewport:{width:1280,height:940}})
  const errors=[]
  page.on('pageerror',err=>errors.push(err.message))
  page.setDefaultTimeout(7500)
  const name='admissions-linked'
  const fragment=key=>fs.readFileSync(key+'.txt','utf8').trim()
  const csv=fs.readFileSync(name+'/datasets/UCBAdmissions.csv','utf8')
  let requests=0
  await page.route('**/datasets/*.csv',r=>{requests++;return r.fulfill({body:csv.replace('512','511')})})
  await page.goto(origin+name+'/'+fragment(name))
  if(baseline){
   await page.getByText(/Citation matched/).first().waitFor()
   console.log('Changed CSV accepted by baseline, CSV requests',requests)
   assert.equal(requests,0)
   return
  }
  await page.locator('#citationNotice[role=alert]').waitFor()
  assert.ok(requests>0)
  await page.goto(origin+name+'/#book=0&claim=1&mode=article')
  await page.getByText(/CSV verification failed/).waitFor()
  assert.equal(await page.locator('a[download][href*="csv"]').count(),0)
  await page.locator('#review').click()
  await page.getByText('Reviews unavailable',{exact:true}).waitFor()
  await page.unroute('**/datasets/*.csv')
  for(const key of [name,'admissions-audit','admissions','admissions-records']){
   const base=origin+key+'/'
   await page.goto('about:blank')
   await page.goto(base+fragment(key))
   await page.getByText(/Citation matched/).first().waitFor()
   await page.getByText(/Archived CSV matched/).waitFor()
   const controls=page.getByRole('button',{name:/Inspect CSV records/})
   assert.equal(await controls.count(),12)
   await page.setViewportSize({width:320,height:780})
   assert.ok(await page.locator('#reader').evaluate(el=>el.scrollWidth<=el.clientWidth+1))
   await controls.first().click()
   assert.ok(await page.locator('#modal').evaluate(el=>el.scrollWidth<=el.clientWidth+1))
   await page.keyboard.press('Escape')
   await page.setViewportSize({width:1280,height:940})
   const capture=page.waitForEvent('download')
   await page.getByText('Download audited CSV').click()
   const file=await capture
   assert.equal(fs.readFileSync(await file.path(),'utf8'),csv)
   for(let i=0;i<12;i++){
    await controls.nth(i).click()
    const lines=await page.locator('#modal pre').allTextContents()
    assert.deepEqual(lines,[0,i*2+1,i*2+2].map(n=>csv.split(/\r?\n/)[n]))
    if(key===name||key==='admissions-audit'){
     await page.getByText(/Both CSV records match/).waitFor()
     const anchors=page.locator('#modal a')
     assert.equal(await anchors.count(),2)
     if(i===0||i===11){
      const anchor=anchors.nth(i===0?0:1)
      const route=new URLSearchParams((await anchor.getAttribute('href')).slice(1)).get('route')
      await anchor.click()
      await page.locator('#finder .termTree button.active[data-route="'+route+'"]').waitFor()
      await page.getByText(/Citation matched/).first().waitFor()
      await page.goto(base+fragment(key))
      await controls.first().waitFor()
     }
    }else await page.getByText(/no linked Lean check/).waitFor()
    await page.keyboard.press('Escape')
   }
   console.log(key,'12 pairs checked')
  }
  await page.goto(origin+name+'/'+fragment(name))
  await page.route('**/terms/0.gz',r=>r.fulfill({body:'wrong'}))
  await page.getByRole('button',{name:/Inspect CSV records/}).first().click()
  await page.getByText(/Record positions unavailable/).waitFor()
  assert.equal(await page.locator('#modal a').count(),0)
  await page.keyboard.press('Escape')
  await page.unroute('**/terms/0.gz')
  await page.route('**/datasets/*.csv',r=>r.fulfill({body:'changed after startup'}))
  await page.getByText('Cite this claim',{exact:true}).click()
  await page.getByText('Citation unavailable',{exact:true}).waitFor()
  assert.deepEqual(errors,[])
 }finally{await browser?.close();server.kill()}
}
test().catch(err=>{console.error(err);process.exitCode=1})
