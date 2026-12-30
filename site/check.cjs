const assert = require('node:assert/strict')
const {chromium} = require('playwright')
const {spawn} = require('node:child_process')
const fs = require('node:fs')
const path = require('node:path')
// The reader imports many modules at once. Avoid dropping requests on a short listen queue.
const serve = `
from http.server import ThreadingHTTPServer, SimpleHTTPRequestHandler
ThreadingHTTPServer.request_queue_size = 128
ThreadingHTTPServer(("127.0.0.1",18917), SimpleHTTPRequestHandler).serve_forever()
`
const server=process.env.ATLAS_URL ? null : spawn('python',['-c',serve],{cwd:'build/pages',stdio:'ignore'})

const base = process.env.ATLAS_URL || 'http://127.0.0.1:18917/'
async function run(){
 const browser=await chromium.launch(process.env.CHROME?{channel:'chrome'}:{})
 try {
  const page=await browser.newPage({viewport:{width:1280,height:840}})
  page.setDefaultTimeout(25000)
  const errors=[]
  page.on('pageerror',e=>errors.push(e.message))
  page.on('request',req=>{
   if(req.method()!=='GET'||(!req.url().startsWith(base)&&!req.url().startsWith('file:')&&!req.url().startsWith('blob:')))errors.push(req.url())
  })
  await page.goto(base)
  await page.waitForSelector('#open')
  if(process.env.SCREENSHOT)await page.screenshot({path:process.env.SCREENSHOT})
  for(const width of [1280,360]){
   await page.setViewportSize({width,height:800})
   assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width)
  }
  for(const width of [1280,768,360,320]){
   await page.setViewportSize({width,height:800})
   if(width===360&&process.env.PHONE_SHOT)await page.screenshot({path:process.env.PHONE_SHOT})
   if(process.env.PANEL_SHOT&&[1280,360].includes(width)){
    for(const id of ['examples','features'])
     await page.locator('#'+id).screenshot({path:process.env.PANEL_SHOT+id+width+'.png'})
   }
   const steps=page.locator('.steps button')
   for(const [index,phrase] of ['Start at 1','induction hypothesis','Nat.pow_succ'].entries()){
    await steps.nth(index).click()
    assert.equal(await steps.nth(index).getAttribute('aria-pressed'),'true')
    assert.equal(await page.locator('.steps [aria-pressed=true]').count(),1)
    assert.ok((await page.innerText('#reason')).includes(phrase))
    assert.equal(await page.locator('.proofMap').getAttribute('data-step'),String(index))
    assert.equal(await page.locator('.selection a').getAttribute('href'),await steps.nth(index).getAttribute('data-href'))
    assert.equal(await page.locator('.proofMap .pin').evaluateAll(nodes=>nodes.filter(n=>getComputedStyle(n).visibility==='visible').length),1)
   }
   const cases=page.locator('.cases details')
   assert.equal(await cases.count(),7)
   for(const item of await cases.all()){
    if(!await item.evaluate(el=>el.open))await item.locator('summary').click()
    assert.ok(await item.locator('p').first().isVisible())
   }
   assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width)
   for(const tile of await page.locator('.catalog details').all()){
    await tile.locator('summary').click()
    assert.ok(await tile.locator('li').first().isVisible())
   }
   assert.equal(await page.locator('.catalog li').count(),28)
   assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width)
   await page.goto(base)
  }
  for(const step of await page.locator('.steps button').all()){
   await step.click()
   const path=(await step.getAttribute('data-href')).split('route=')[1]
   await page.locator('.selection a').click()
   await page.locator('.termTree .active[data-route="'+path+'"]').waitFor()
   await page.goto(base)
  }
  await page.goto(base+'#strengthen')
  await page.locator('#strengthen .equation').waitFor()
  await page.locator('.opening .primary').click()
  await page.locator('#articleReview[data-ready] .pair .prose').first().waitFor()
  await page.goto(base+'gallery/collatz/reader/#book=0&claim=0&mode=geometry&view=tree&id=0&route=value/body/fn/arg/body')
  await page.locator('.termTree .active[data-route="value/body/fn/arg/body"]').waitFor()
  await page.goto(base)
  await page.click('#open')
  await page.setInputFiles('#paper',{name:'example.md',mimeType:'text/plain',buffer:Buffer.from('The reading rose.\n</script><script>window.injected=true</script>')})
  await page.setInputFiles('#lean',{name:'Result.lean',mimeType:'text/plain',buffer:Buffer.from('theorem result : True := by trivial')})
  await page.click('#prepare')
  const download=page.waitForEvent('download')
  await page.click('#output a')
  const draft=path.resolve('build/test-review.html')
  await (await download).saveAs(draft)
  await page.goto(require('node:url').pathToFileURL(draft).href)
  assert.equal(await page.evaluate(()=>window.injected),undefined)
  assert.match(await page.inputValue('#lean'),/theorem result/)
  assert.match(await page.inputValue('#source'),/reading rose/)
  await page.locator('#source').evaluate(el=>el.setSelectionRange(0,17))
  await page.click('#add')
  assert.equal(await page.locator('#cards').evaluate(el=>el.children.length)>0,true)
  await page.goto(base)
  await page.click('#open')
  const pdf=await page.pdf()
  await page.setInputFiles('#paper',{name:'article.pdf',mimeType:'application/pdf',buffer:pdf})
  await page.click('#prepare')
  await page.getByText('Download transcript.txt').waitFor()
  await page.click('#close')
  await page.setViewportSize({width:1280,height:840})
  await page.waitForLoadState('load')
  await page.getByText('Inspect the proof term').click()
  await page.locator('#finder .termTree').waitFor()
  await page.goto(base)
  await page.getByText('Try the live demo').click()
  await page.waitForSelector('#verdict:not(:empty)')
  for(const width of [360,1280]){
   await page.setViewportSize({width,height:830})
   assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width)
   await page.click('#heat')
   assert.equal(await page.innerText('#verdict'),'Warming follows.')
   if(process.env.DEMO_SHOT)await page.screenshot({path:process.env.DEMO_SHOT+width+'.png',fullPage:true})
   await page.click('#edge')
   assert.match(await page.innerText('#verdict'),/touch/)
   await page.press('#knob','ArrowRight')
   assert.match(await page.innerText('#verdict'),/overlap/)
   await page.click('#rates')
   await page.click('#edge')
   assert.match(await page.innerText('#reason'),/-217/)
   await page.press('#knob','ArrowLeft')
   assert.match(await page.innerText('#reason'),/2,474/)
   await page.click('#reset')
   assert.equal(await page.inputValue('#knob'),'0')
  }
  await page.click('#openReader')
  await page.waitForSelector('#finder .termTree',{timeout:45000})
  assert.match(await page.innerText('body'),/reversals4|reversal|switches|decisions/i)
  assert.deepEqual(errors,[])
  console.log('Desktop and phone, text and Lean editor, escaped input, PDF transcript, proof term passed')
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1}).finally(()=>server?.kill())
