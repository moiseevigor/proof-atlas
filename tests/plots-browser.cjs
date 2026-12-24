// Run next to a built plots site.
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const fs=require('node:fs')
const assert=require('node:assert/strict')
async function test(browser,dir){
 const read=name=>JSON.parse(fs.readFileSync(dir+'/'+name+'.json'))
 const books=read('books')
 const server=spawn('python3',['-u','-c',`import sys
from functools import partial
from http.server import SimpleHTTPRequestHandler
from proof_atlas.cli import ReaderServer
server=ReaderServer(('127.0.0.1',0),partial(SimpleHTTPRequestHandler,directory=sys.argv[1]))
print('port',server.server_port)
server.serve_forever()`,dir],{stdio:['ignore','pipe','ignore']})
 const page=await browser.newPage()
 const errors=[]
 page.on('pageerror',err=>errors.push(err.message))
 page.setDefaultTimeout(15000)
 try{
  const [line]=await once(require('node:readline').createInterface({input:server.stdout}),'line')
  const url='http://127.0.0.1:'+String(line).match(/port (\d+)/)[1]+'/#'
  const config=read('atlas.config'),evidence=config.replayEvidence
  const {bridge}=JSON.parse(evidence.guide)
  const address=url+'book=0&claim=3&mode=article'
  const panel=page.locator('[data-guided-passages]')
  const box=panel.locator('[data-cases]')
  const open=async()=>{
   await page.goto('about:blank')
   await page.goto(address)
   await panel.locator(':scope > summary').click()
  }
  await open()
  await box.waitFor()
  const counts=i=>[30-i,i,10+i,10-i]
  for(let i=0;i<11;i++){
   await box.getByLabel('Case A').selectOption({value:String(i)})
   for(let j=0;j<11;j++){
    await box.getByLabel('Case B').selectOption({value:String(j)})
    const cells=await box.locator('tbody td').allTextContents()
    assert.deepEqual(cells.map(Number),counts(i).flatMap((a,k)=>[a,counts(j)[k],counts(j)[k]-a]))
   }
  }
  await page.setViewportSize({width:320,height:780})
  assert.ok(await box.evaluate(e=>e.scrollWidth<=e.clientWidth+1))
  await page.setViewportSize({width:1024,height:900})
  for(const [i,ref] of bridge.plan.inputs.entries()){
   if(i)await open()
   await panel.locator('[data-bridge] a').nth(i).click()
   await page.locator('#finder .termTree button.active[data-route="'+ref.route+'"]').waitFor()
  }
  const crypto=require('node:crypto')
  const sha=s=>crypto.createHash('sha256').update(s).digest('hex')
  const guide=JSON.parse(evidence.guide)
  guide.bridge.plan.cases.rows[0][0]=29
  // Rehash the metadata while leaving the theorem source unchanged.
  const canonical=x=>Array.isArray(x)?'['+x.map(canonical).join(', ')+']':
   x&&typeof x==='object'?'{'+Object.keys(x).sort().map(k=>JSON.stringify(k)+': '+canonical(x[k])).join(', ')+'}':JSON.stringify(x)
  guide.bridge.digest=sha(canonical([JSON.parse(evidence.report).lean,guide.bridge.plan,bridge.sha256,bridge.results]))
  evidence.guide=JSON.stringify(guide)
  evidence.guide_sha256=sha(evidence.guide)
  await page.route('**/atlas.config.json',route=>route.fulfill({json:config}))
  await open()
  await panel.locator('[role=alert]').waitFor()
  assert.equal(await box.count(),0)
  assert.deepEqual(errors,[])
  console.log('121 pairs, narrow layout, 3 Lean domains and stale table rejection passed')
 }finally{await page.close();server.kill()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const dir of process.argv.slice(2))await test(browser,dir)}
 finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
