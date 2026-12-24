// Run from a directory with editor.html, ponds.md and the installed package.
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
  await page.setViewportSize({width:370,height:840})
  const address=url+'book=0&claim=2&mode=article'
  const box=page.locator('[data-paired]')
  const open=async()=>{
   await page.goto('about:blank')
   await page.goto(address)
   await box.locator('table').waitFor()
  }
  await open()
  assert.deepEqual(await page.locator('#reader .prose mark').allTextContents(),['250','191','104'])
  const input=box.locator('input[type=number]')
  for(let l=87;l<=146;l++){
   await input.fill(String(l))
   const cells=await box.locator('td').allTextContents()
   assert.deepEqual(cells.map(Number),[191-l,l,191,l-87,146-l,59,104,146,250])
   assert.match(await box.locator('[role=status]').textContent(),new RegExp((2*l-87)+' changed'))
  }
  for(const s of ['86','147','88.5']){
   await input.fill(s)
   assert.equal(await box.locator('td').count(),0)
  }
  assert.ok(await box.evaluate(e=>e.scrollWidth<=e.clientWidth+1))
  await box.locator('input[type=range]').press('Home')
  assert.equal(await input.inputValue(),'87')
  for(let i=0;i<4;i++){
   if(i)await open()
   const link=box.locator('a').nth(i)
   const route=new URLSearchParams((await link.getAttribute('href')).slice(1)).get('route')
   await link.click()
   await page.locator('#finder .termTree button.active[data-route="'+route+'"]').waitFor()
  }
  assert.deepEqual(errors,[])
  console.log('60 valid tables, 3 invalid values and 4 formal routes checked')
 }finally{await page.close();server.kill()}
}
async function author(browser){
 const page=await browser.newPage({viewport:{width:390,height:844}})
 const errors=[]
 page.on('pageerror',err=>errors.push(err.message))
 await page.goto(require('node:url').pathToFileURL('editor.html').href)
 for(const [id,value] of [['question','How many ponds changed?'],['lead','Simulated ice survey'],['name','Survey']])await page.fill('#'+id,value)
 await page.locator('#pairs summary').click()
 const select=text=>page.locator('#source').evaluate((el,text)=>{
  const pos=el.value.indexOf(text)
  if(pos<0)throw Error(text)
  el.focus()
  el.setSelectionRange(pos,pos+text.length)
 },text)
 for(const [role,value] of [['total','250'],['first','19'],['first','191'],['second','191'],['second','104'],['first','19'],['first','191']]){
  await select(value)
  await page.click('[data-pick='+role+']')
  if(value==='19'){
   assert.match(await page.textContent('#status'),/whole unsigned/)
   assert(await page.isDisabled('#pairAdd'))
  }
  if(role==='second'&&value==='191')assert(await page.isDisabled('#pairAdd'))
 }
 assert.match(await page.textContent('#pairPreview'),/87–146/)
 await select('Did exactly 87 ponds change status?')
 await page.click('#pairAdd')
 assert.equal(await page.locator('#cards > details').count(),3)
 const save=page.waitForEvent('download')
 await page.click('#save')
 await (await save).saveAs('plan.json')
 const plan=JSON.parse(fs.readFileSync('plan.json'))
 const c=plan.statements[2]
 assert(!c.text&&!c.formal)
 assert.deepEqual(c.rests_on,['claim-1','claim-2'])
 assert.equal(c.paired_counts.second.offset,52)
 assert.deepEqual(errors,[])
 await page.close()
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{
  await author(browser)
  const run=args=>require('node:child_process').execFileSync('proof-atlas',args)
  run(['annotate','ponds.md','plan.json','article','--compile'])
  run(['build','article','site'])
  await test(browser,'site')
  run(['redraft','article','recovered'])
  const page=await browser.newPage()
  await page.goto(require('node:url').pathToFileURL('recovered/editor.html').href)
  assert.equal(await page.locator('[data-analysis=paired_counts]').count(),1)
  const save=page.waitForEvent('download')
  await page.click('#save')
  await (await save).saveAs('second.json')
  assert.deepEqual(JSON.parse(fs.readFileSync('second.json')),JSON.parse(fs.readFileSync('plan.json')))
  await page.close()
  console.log('The recovered editor exported the original annotation plan')
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
