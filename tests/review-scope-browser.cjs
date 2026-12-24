// Run beside the paired sensor site. Both editions deliberately share one browser origin.
const {chromium}=require('playwright')
const {spawn,execFileSync,spawnSync}=require('node:child_process')
const {createInterface}=require('node:readline')
const assert=require('node:assert/strict')
const fs=require('node:fs')

async function test(){
 const legacy=process.argv.includes('--baseline')
 const server=spawn('python3',['-u','-c',`
from http.server import ThreadingHTTPServer,SimpleHTTPRequestHandler
ThreadingHTTPServer.request_queue_size=128
with ThreadingHTTPServer(('127.0.0.1',0),SimpleHTTPRequestHandler) as server:
 print(server.server_port)
 server.serve_forever()
`],{cwd:'sensors',stdio:['ignore','pipe','ignore']})
 let browser
 try{
  const {value:port}=await createInterface({input:server.stdout})[Symbol.asyncIterator]().next()
  const origin='http://127.0.0.1:'+port+'/'
  browser=await chromium.launch({channel:'chrome'})
  const page=await browser.newPage({viewport:{width:1440,height:940}})
  const errors=[]
  page.on('pageerror',err=>errors.push(err.message))
  page.setDefaultTimeout(7500)
  async function visit(side){
   await page.goto(origin+side+'/#book=0&claim=1&id=0&mode=lean&view=tree&route=type')
   await page.locator('#finder .termTree button.active').first().waitFor()
  }
  async function save(form,status,reason){
   await form.locator('input[name=reviewer]').fill('Synthetic')
   await form.locator('select[name=status]').selectOption({label:status})
   await form.locator('textarea').fill(reason)
   await form.locator('button.primary').click()
  }
  async function record(side){
   await page.locator('#review').click()
   await save(page.locator('#form'),side==='before'?'Verified by reviewer':'Disputed','Test '+side)
   await page.locator('#reader [data-evidence]').click()
   await save(page.locator('#articleEvidence form').last(),'Uncertain','Evidence '+side)
   await page.getByText('Show updated judgments').click()
   await page.locator('#articleEvidence blockquote').filter({hasText:'Evidence '+side}).waitFor()
   await page.keyboard.press('Escape')
  }
  async function exportNotes(file){
   await page.locator('#review').click()
   const text=await page.locator('#modal').innerText()
   const download=page.waitForEvent('download')
   await page.locator('#export').click()
   await (await download).saveAs(file)
   await page.keyboard.press('Escape')
   return {text,notes:JSON.parse(fs.readFileSync(file))}
  }
  await visit('before')
  await record('before')
  const original=await exportNotes('original.json')
  assert.equal(original.notes.length,2)
  await visit('after')
  const other=await exportNotes('other.json')
  console.log('Other edition inherited',other.notes.length,'reviews')
  if(legacy){
   assert.match(other.text,/Current link · Verified by reviewer/)
   assert.equal(other.notes.length,2)
   return
  }
  assert.equal(other.notes.length,0)
  assert.match(other.text,/Current link · Unreviewed/)
  await record('after')
  const revised=await exportNotes('revised.json')
  assert.equal(revised.notes.length,2)
  await visit('before')
  assert.deepEqual((await exportNotes('again.json')).notes,original.notes)
  for(const [side,file,wrong] of [['before','original.json','revised.json'],['after','revised.json','original.json']]){
   const check=['check-reviews','sensors/'+side]
   const report=JSON.parse(execFileSync('proof-atlas',[...check,file]))
   assert.equal(report.checked,2)
   assert.notEqual(spawnSync('proof-atlas',[...check,wrong]).status,0)
  }
  if(fs.existsSync('sensors/modules')){
   await page.goto(origin+'modules/#book=0&claim=2&id=2&mode=lean&view=tree')
   const panel=page.locator('#proof .inputRoles')
   await panel.locator(':scope > summary').click()
   await panel.getByText('Review hypothesis').first().click()
   const root=page.locator('#premiseReview')
   await root.locator('select').first().selectOption('-1')
   await root.getByText(/No passage selected/).waitFor()
   await save(root.locator('form'),'No passage located','Synthetic missing passage')
   await root.locator('blockquote').waitFor()
   await page.keyboard.press('Escape')
   const {notes}=await exportNotes('hypothesis.json')
   assert.equal(notes.length,1)
   assert.ok(notes[0].supportPlan)
   assert.equal(JSON.parse(execFileSync('proof-atlas',['check-reviews','modules.zip','hypothesis.json'])).targets.premise,1)
   fs.writeFileSync('wrong.json',JSON.stringify([{...notes[0],supportPlan:null}]))
   for(const action of ['check-reviews','check-premises']){
    execFileSync('proof-atlas',[action,'modules','hypothesis.json','--report','modules.json'])
    assert.notEqual(spawnSync('proof-atlas',[action,'modules','wrong.json','--report','modules.json']).status,0)
   }
   await visit('before')
  }
  if(fs.existsSync('sensors/plain')){
   await page.goto(origin+'plain/#book=0&claim=0&mode=article')
   await page.locator('#reader [data-evidence]').click()
   await save(page.locator('#articleEvidence form').first(),'Uncertain','Synthetic statement')
   await page.keyboard.press('Escape')
   const {notes}=await exportNotes('plain.json')
   assert.equal(notes.length,1)
   assert.equal(notes[0].supportPlan,undefined)
   assert.equal(JSON.parse(execFileSync('proof-atlas',['check-reviews','sensors/plain','plain.json'])).targets.statement,1)
   await visit('before')
  }
  await page.route('**/lean/Sensor.lean',r=>r.fulfill({body:'changed'}))
  await page.reload()
  await page.locator('#reader .prose').waitFor()
  await page.locator('#review').click()
  await page.getByText('Reviews unavailable',{exact:true}).waitFor()
  assert.equal(await page.locator('#form').count(),0)
  assert.deepEqual(errors,[])
 }finally{await browser?.close();server.kill()}
}
test().catch(err=>{console.error(err);process.exitCode=1})
