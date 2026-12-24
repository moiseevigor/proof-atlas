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
  const target=origin+'article/#book=0&claim=4&mode=article'
  await page.goto(target)
  const lab=page.locator('.reversalLab')
  const output=lab.locator('output')
  const button=text=>lab.getByRole('button',{name:text}).click()
  const check=async pattern=>assert.match(await output.innerText(),pattern)
  const cells=page.locator('#reader a[data-cell-route]')
  await output.waitFor()
  assert.equal(await cells.count(),6)
  assert.equal(await lab.locator('input').count(),12)
  const limits=lab.locator('details').filter({hasText:'Switch limits'})
  await limits.locator('summary').click()
  assert.equal(await limits.locator('li').count(),12)
  assert.match(await limits.locator('li').nth(5).innerText(),/h5 ≤ 391 · b5 ≤ 202 · 1 \/ 1835/)
  await check(/0 changes · Male > Female/)
  await button('One fewer')
  await check(/259 changes · Male > Female/)
  await button('Reverse')
  await check(/260 changes · Male < Female · Reversed/)
  assert.equal(await lab.locator('input').nth(5).inputValue(),'462')
  await lab.locator('select').selectOption('1')
  await limits.locator('summary').click()
  assert.match(await limits.locator('li').nth(3).innerText(),/h3 ≤ 17 · b3 ≤ 8 · 585 \/ \(25 × 4526\)/)
  await check(/0 changes · Male < Female/)
  await button('One fewer')
  await check(/8 changes · Male < Female/)
  await button('Reverse')
  await check(/9 changes · Male > Female · Reversed/)
  const b=lab.locator('input').nth(3)
  assert.equal(await b.inputValue(),'8')
  await b.fill('26')
  await check(/whole number/)
  await b.fill('9')
  await check(/8 changes · Male < Female/)
  await lab.locator('input').nth(1).fill('80')
  await check(/17 changes · Male > Female/)
  await button('Recorded')
  await check(/0 changes/)
  await page.setViewportSize({width:320,height:780})
  assert.ok(await lab.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  assert.ok(await page.locator('#reader').evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  await page.setViewportSize({width:1440,height:940})
  for(let i=0;i<6;i++){
   const route=await cells.nth(i).getAttribute('data-cell-route')
   await cells.nth(i).click()
   await page.locator('#finder .termTree button.active[data-route="'+route+'"]').waitFor()
   const span=await page.locator('#finder .logicalContext code').first().textContent()
   if(i%3===2)assert.match(span,/∀ h0/)
  }
  const reader=page.locator('#reader')
  for(const [title,selector,attribute] of [
   ['CSV lines in Lean','a[data-source-route]','data-source-route'],
   ['How the argument maps to Lean','dd:last-child a[data-trace^="type/"]','data-trace']
  ]){
   const fold=reader.locator('details').filter({has:page.locator('summary',{hasText:title})}).last()
   await fold.locator('summary').first().click()
   const link=fold.locator(selector).nth(attribute==='data-trace'?0:4)
   const route=await link.getAttribute(attribute)
   if(attribute==='data-source-route')assert.equal(await link.innerText(),'Record 4')
   await link.click()
   await page.locator('#finder .termTree button.active[data-route="'+route+'"]').waitFor()
  }
  await page.route('**/terms/1.gz',r=>r.fulfill({body:'wrong'}))
  await page.goto(target)
  await page.reload()
  await lab.getByText(/Reversal experiment unavailable/).waitFor()
  assert.equal(await lab.locator('input').count(),0)
  console.log('Both minima, cheaper edits, manual changes, six statement links and damaged packet verified')
  assert.deepEqual(errors,[])
 }finally{await browser?.close();server.kill()}
}
test().catch(err=>{console.error(err);process.exitCode=1})
