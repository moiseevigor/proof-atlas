// Run with "write" on the blank editor, then "read" beside the compiled site.
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const assert=require('node:assert/strict')
const fs=require('node:fs')
async function run(browser,dir){
 const server=spawn('python3',['-u','-c',`
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
class Server(ThreadingHTTPServer):
    request_queue_size = 128
with Server(("127.0.0.1",0),SimpleHTTPRequestHandler) as server:
    print("port",server.server_port)
    server.serve_forever()
`],{cwd:dir,stdio:['ignore','pipe','ignore']})
 const page=await browser.newPage({viewport:{width:390,height:844}})
 const errors=[]
 page.on('pageerror',err=>errors.push(err.message))
 page.setDefaultTimeout(18000)
 try{
  const [line]=await once(server.stdout,'data')
  const url='http://127.0.0.1:'+String(line).match(/port (\d+)/)[1]+'/'
  const plan=JSON.parse(fs.readFileSync('plan.json'))
  for(let i=1;i<=3;i++){
   await page.goto(url+'#book=0&claim='+i+'&mode=article')
   const link=page.locator('[data-order-route]')
   await link.waitFor()
   const route=await link.getAttribute('data-order-route')
   assert(route.startsWith('type/'))
   const text=await page.locator('#reader').innerText()
   assert(text.includes(plan.statements[i].excerpt))
   assert(text.includes(i===3?'Refuted by the counts.':'Confirmed by the counts.'))
   await link.click()
   await page.locator('#finder .termTree button.active[data-route="'+route+'"]').waitFor()
  }
  assert.deepEqual(errors,[])
  console.log('Three verdict routes reached the corresponding Lean expressions')
 }finally{await page.close();server.kill()}
}
async function author(browser){
 const page=await browser.newPage({viewport:{width:390,height:844}})
 const errors=[]
 page.on('pageerror',err=>errors.push(err.message))
 page.setDefaultTimeout(5000)
 await page.goto(require('node:url').pathToFileURL('order.html').href)
 await page.fill('#question','Does the ordering survive a common mix?')
 await page.fill('#name','Checking three readings of the same survey')
 await page.fill('#lead','A simulated survey with a deliberately incorrect final sentence. Compare each reading with the exact counts.')
 await page.locator('#compare summary').click()
 assert(await page.isDisabled('#create'))
 const cases=[['each','>','Confirmed'],['pooled','<','29/110 < 81/110'],['common','<','Refuted. 11/20 > 9/20']]
 for(const [i,[target,sign,expected]] of cases.entries()){
  await page.locator('#source').evaluate((el,n)=>{
   const line=el.value.split('\n')[10+n]
   const pos=el.value.indexOf(line)
   el.focus()
   el.setSelectionRange(pos,pos+line.length)
  },i)
  await page.selectOption('#target',target)
  await page.selectOption('#sign',sign)
  assert((await page.textContent('#preview')).includes(expected.replace('Refuted. 11','Refuted. Common weights · 11')))
  await page.click('#create')
  assert.equal(await page.locator('#cards > details').count(),i+2)
 }
 assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
 const save=page.waitForEvent('download')
 await page.click('#save')
 await (await save).saveAs('plan.json')
 const plan=JSON.parse(fs.readFileSync('plan.json'))
 for(const [i,[target,sign]] of cases.entries()){
  const entry=plan.statements[i+1]
  assert.deepEqual(entry.order_claim,{target,sign})
  assert.equal(entry.strata,plan.statements[0].id)
  assert(!entry.text&&!entry.formal&&!entry.order_result)
 }
 assert.deepEqual(errors,[])
 console.log('Three selected formulas, one table, clean export')
 await page.close()
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{if(process.argv[2]==='write')await author(browser);else await run(browser,'site')}
 finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
