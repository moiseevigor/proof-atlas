// Run beside reader sites with attached counterexample reports.
const {chromium}=require('playwright')
const {spawn,execFileSync}=require('node:child_process')
const {once}=require('node:events')
const fs=require('node:fs')
const assert=require('node:assert/strict')
async function test(browser,dir){
 const read=name=>JSON.parse(fs.readFileSync(dir+'/'+name+'.json'))
 const report=JSON.parse(read('atlas.config').replayEvidence.report)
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
  page.on('requestfailed',req=>console.log('request failed',req.url(),req.failure()))
  const grid=JSON.parse(read('atlas.config').replayEvidence.guide).grid
  const id=grid.index
  const find=b=>b.claims.concat(b.passages).findIndex(c=>c.ids.includes(id))
  const book=books.findIndex(b=>find(b)>=0)
  const claim=find(books[book])
  const hash=new URLSearchParams({book,claim,mode:'article'})
  await page.setViewportSize({width:375,height:840})
  await page.goto(url+hash)
  const panel=page.locator('#reader [data-input-grid]')
  await panel.locator(':scope > summary').click()
  const all=JSON.parse(fs.readFileSync(dir+'-all.json'))
  const mismatch=await panel.evaluate(async(el,{grid,all})=>{
   const {resolveGrid,gridConflict,gridSupport,gridOutside,generalRule}=await import('/article-evidence.js')
   let points=[[]]
   for(const axis of grid.plan.axes)points=points.flatMap(r=>axis.choices.map((_,j)=>[...r,j]))
   for(const [known,required,expected,info,basis,extra,general] of all){
    const conflict=gridConflict(grid,points,known,required)
    if(JSON.stringify(conflict)!==JSON.stringify(info))return {known,required,conflict,info}
    const actual=resolveGrid(grid,points,known,required)
    const support=gridSupport(grid,points,known,required,actual)
    const outside=gridOutside(grid,known,required,actual)
    const rule=generalRule(grid,required,actual,outside)
    if(JSON.stringify(rule)!==JSON.stringify(general))return {known,required,general,rule}
    if(JSON.stringify([support,outside])!==JSON.stringify([basis,extra]))return {known,required,support,outside,basis,extra}
    if(JSON.stringify(actual)!==JSON.stringify(expected))return {known,required,actual,expected}
   }
   return null
  },{grid,all})
  assert.equal(mismatch,null)
  const part=panel.locator('[data-partial]')
  await part.locator(':scope > summary').click()
  const check=async expected=>part.locator('[data-outcome="'+expected+'"]').waitFor({state:'attached'})
  const values=part.locator('fieldset').first().locator('input')
  const filters=part.locator('fieldset').last().locator('input')
  const save=async key=>{
   const ready=page.waitForEvent('download')
   await part.locator(':scope > button').click()
   await (await ready).saveAs(key+'.json')
   const saved=JSON.parse(fs.readFileSync(key+'.json'))
   const match=all.find(([known,required])=>JSON.stringify([known,required])===JSON.stringify([saved.known,saved.required]))
   assert.equal(saved.grid,grid.digest)
   assert.deepEqual(saved.result,match[2])
   assert.deepEqual(saved.diagnosis??null,match[3])
   assert.deepEqual(saved.support??null,match[4])
   assert.deepEqual(saved.outside??[],match[5])
   assert.deepEqual(saved.rule,match[6])
   return saved
  }
  await check('mixed')
  if(dir==='samples')await filters.first().check()
  await save(dir+'-mixed')
  for(const item of await part.locator('[data-outcome] details').all()){
   await item.locator('summary').click()
   const last=item.locator('button').last()
   await last.click()
   assert.equal(await item.locator('strong').textContent(),'AtlasPoint'+await last.getAttribute('data-row'))
  }
  for(const f of await filters.all())await f.check()
  await check('true')
  if(dir==='tags'){
   await save('tags-true')
   await panel.locator('select').first().selectOption({index:3})
   await values.first().check()
   await check('inconsistent')
   await save('tags-inconsistent')
   for(const f of await filters.all())await f.uncheck()
   await values.last().check()
   await check('false')
   await save('tags-false')
   await panel.locator('select').last().selectOption({index:4})
   await check('true')
  }
  const selection={tags:[3,2],samples:[0,1,2,2],se2:[0,3,3]}[dir]
  for(const [j,n] of selection.entries()){
   await panel.locator('select').nth(j).selectOption({index:n})
   await values.nth(j).check()
  }
  for(const f of await filters.all())await f.check()
  await check('inconsistent')
  const saved=await save(dir+'-conflict')
  const {core,witnesses,nearest}=saved.diagnosis
  const group=part.locator('[data-conflict]')
  assert.deepEqual(await group.locator('[data-witness]').evaluateAll(nodes=>nodes.map(el=>Number(el.dataset.witness))),witnesses)
  await group.locator('summary').first().click()
  assert.ok((await group.textContent()).includes('AtlasPoint'+witnesses[0]))
  assert.ok(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  const keys=[...new Set(nearest.map(r=>r.release.join(',')))]
  assert.equal(await group.locator('button').count(),keys.length)
  for(const key of keys){
   const rows=nearest.filter(r=>r.release.join(',')===key).map(r=>r.row)
   await group.locator('[data-release="'+key+'"]').click()
   assert.deepEqual(await part.locator('[data-row]').evaluateAll(nodes=>nodes.map(b=>Number(b.dataset.row)).sort((a,b)=>a-b)),rows)
   await part.getByText('Restore conflicting selection').click()
   await check('inconsistent')
   assert.equal(await part.locator('input:checked').count(),selection.length+grid.conditions.length)
  }
  console.log(dir,core,keys.length,'minimum alternatives tested')
  assert.ok(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  const [known,required]={
   tags:[[null,4],[1]],
   samples:[[null,null,2,null],[0,2]],
   se2:[[null,2,2],[0,1,2,3,4]]
  }[dir]
  for(const [j,n] of known.entries()){
   if(n!==null)await panel.locator('select').nth(j).selectOption({index:n})
   await values.nth(j).setChecked(n!==null)
  }
  for(const [j,f] of (await filters.all()).entries())await f.setChecked(required.includes(j))
  const out=await save(dir+'-outside')
  assert.deepEqual(out.outside,[0])
  const probe=part.locator('[data-probe="0"]')
  await probe.locator('summary').click()
  assert.ok((await probe.textContent()).includes('AtlasProbe0'))
  if(dir!=='se2'){
   const item=part.locator('[data-without]')
   await item.locator('summary').click()
   assert.ok((await item.textContent()).includes('AtlasPoint'+out.support.witnesses[0]))
  }
  assert.ok(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  const rule=part.locator('[data-rule]')
  await rule.locator('summary').click()
  assert.equal(await rule.getAttribute('data-rule'),dir==='se2'?'inherited':'refuted')
  assert.equal(await rule.locator('a').count(),grid.conditions.length+1)
  if(dir==='samples'){
   for(const f of await values.all())await f.uncheck()
   await panel.locator('select').last().selectOption({index:3})
   await values.last().check()
   for(const [j,f] of (await filters.all()).entries())await f.setChecked(j===1)
   await save('samples-open')
   assert.equal(await rule.getAttribute('data-rule'),'open')
  }
  assert.ok(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  const link=rule.locator('a').first()
  await link.click()
  await page.locator('#finder .termTree button.active[data-route="'+grid.conditions[0].route+'"]').first().waitFor()
  console.log(dir,all.length,'partial queries checked')
  assert.deepEqual(errors,[])
 }finally{await page.close();server.kill()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const dir of process.argv.slice(2))await test(browser,dir)}
 finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
