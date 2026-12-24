const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {createInterface}=require('node:readline')
const assert=require('node:assert/strict')
const fs=require('node:fs')
async function test(){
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
  if(process.argv.includes('--rounding')){
   await page.goto(origin+'rounding/#book=0&claim=4&mode=article')
   const cells=page.locator('#reader a[data-cell-route]')
   await cells.first().waitFor()
   assert.deepEqual((await cells.allTextContents()).slice(-3),['50.00%','50.00%','<'])
   await page.getByText('Trace a result to CSV records',{exact:true}).click()
   const box=page.locator('#modal')
   await box.locator('select').selectOption('23')
   assert.match(await box.innerText(),/20000 < 20002/)
   const first=box.locator('details').first()
   await first.locator('summary').click()
   assert.match(await first.innerText(),/records 24, 23/)
   await first.getByText(/Both CSV records match/).waitFor()
   await first.getByText('Inspect record 24 in Lean →',{exact:true}).click()
   await page.getByText(/Citation matched/).first().waitFor()
   assert.ok(page.url().includes('claim=4'))
   assert.deepEqual(errors,[])
   console.log('Equal rounded displays, strict exact order and reversed source rows checked')
   return
  }
  const target=origin+'admissions-linked/#book=0&claim=2&mode=article'
  await page.goto(target)
  const trigger=page.getByText('Trace a result to CSV records',{exact:true})
  const box=page.locator('#modal')
  const select=box.locator('select')
  await trigger.click()
  await select.waitFor()
  assert.equal(await select.inputValue(),'20')
  const cells=page.locator('#reader a[data-cell-route]')
  const lines=fs.readFileSync('admissions-linked/datasets/UCBAdmissions.csv','utf8').trim().split(/\r?\n/)
  for(let n=0;n<24;n++){
   const row=Math.floor(n/3),g=n%3
   await select.selectOption(String(n))
   const result=box.locator('a').first()
   await result.waitFor()
   const route=await cells.nth(n).getAttribute('data-cell-route')
   assert.equal(new URLSearchParams((await result.getAttribute('href')).slice(1)).get('route'),route)
   const records=box.locator('details')
   const used=lines.slice(1).filter((line,i)=>(row>=6||Math.floor(i/4)===row)&&(row===7||g===2||Math.floor(i/2)%2===g))
   assert.deepEqual(await records.locator('pre').allTextContents(),used)
   if(n===18)assert.match(await box.innerText(),/512.+353.+120.+138.+53.+22 = 1198/)
   if(n===22)assert.match(await box.innerText(),/89\/108 × 933\/4526/)
   if(n===23){
    for(let i=0;i<12;i++){
     await records.nth(i).locator('summary').click()
     await records.nth(i).getByText(/Both CSV records match/).waitFor()
    }
    assert.equal(await box.locator('details a').count(),24)
   }
  }
  await page.setViewportSize({width:320,height:780})
  assert.ok(await box.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  await page.setViewportSize({width:1280,height:940})
  await box.locator('a').first().click()
  await page.getByText(/Citation matched/).first().waitFor()
  await page.getByText('Trace this result to CSV records',{exact:true}).click()
  await select.waitFor()
  assert.equal(await select.inputValue(),'23')
  await box.locator('summary').first().click()
  const raw=box.getByText('Inspect record 1 in Lean →',{exact:true})
  const path=new URLSearchParams((await raw.getAttribute('href')).slice(1)).get('route')
  await raw.click()
  await page.locator('#finder .termTree button.active[data-route="'+path+'"]').waitFor()
  await page.getByText(/Citation matched/).first().waitFor()
  assert.equal(await page.getByText('Trace this result to CSV records',{exact:true}).count(),0)
  await page.route('**/terms/0.gz',r=>r.fulfill({body:'wrong'}))
  await page.goto(target)
  await trigger.click()
  await box.getByText(/Result trace unavailable/).waitFor()
  assert.equal(await select.count(),0)
  await page.route('**/datasets/*.csv',r=>r.fulfill({body:'wrong'}))
  await page.reload()
  await page.getByText(/Treat the displayed results as unverified/).waitFor()
  assert.equal(await trigger.count(),0)
  console.log('24 rates and signs, exact record sets, Lean links and bad packet checked')
  assert.deepEqual(errors,[])
 }finally{await browser?.close();server.kill()}
}
test().catch(err=>{console.error(err);process.exitCode=1})
