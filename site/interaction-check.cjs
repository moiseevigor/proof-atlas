const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const fs=require('node:fs')
async function measure(browser,base,width,old){
 const page=await browser.newPage({viewport:{width,height:900}})
 page.setDefaultTimeout(5000)
 const url=base+'gallery/collatz/reader/'
 const shot=async label=>{if(!old&&process.env.READER_SHOT)await page.screenshot({path:process.env.READER_SHOT+label+width+'.png'})}
 const click=s=>page.locator(s).click()
 const errors=[]
 page.on('pageerror',err=>errors.push(err.message))
 let packets=0
 page.on('request',req=>{if(req.url().includes('/terms/'))packets++})
 async function snapshot(){
  await page.waitForTimeout(280)
  const state=await page.evaluate(()=>{
   const el=s=>document.querySelector(s)
   return {tab:Math.round(el('#proof .tabs').getBoundingClientRect().top*10)/10,
    scroll:el('#evidence').scrollTop,article:el('#stream').scrollTop,
    root:el('.argumentStage [aria-current=true]')?.dataset.occurrence,
    trace:el('.termTree .active')?.dataset.route,
    claim:el('#reader').dataset.key,view:el('#proof .tabs .active').dataset.view,
    marks:el('#coverage').getAttribute('aria-pressed'),
    angle:el('.argumentStage button:last-child')?.style.left,
    pane:el('main').dataset.expanded||'',graph:el('.argumentStage').innerText}
  })
  return {...state,packets}
 }
 const log=[]
 async function step(action,fn){
  const before=await snapshot()
  await fn()
  const after=await snapshot()
  log.push({action,before,after})
  console.log(width,action,after.tab-before.tab,after.packets-before.packets,before.root,'->',after.root)
  return {before,after}
 }
 await page.goto(url+'#mode=lean&layout=verify&view=read')
 await page.waitForSelector('.typePart, #proof [data-view=tree]')
 async function trace(){
  await click('#proof [data-view=tree]')
  await page.waitForSelector('.termTree .active')
 }
 const a=await step('expanded',trace)
 if(!old)assert.equal(a.before.tab,a.after.tab)
 await page.goto(url+'#mode=geometry&view=read')
 if(width<960)await click(old?'#panels [data-panel=evidence]':'#modes [data-mode=lean]')
 await page.waitForSelector('#proof [data-view=tree]')
 await page.waitForFunction(()=>document.querySelector('.argumentStage button'))
 const b=await step('trace',trace)
 if(!old){
  assert.equal(b.before.root,b.after.root)
  assert.equal(b.before.tab,b.after.tab)
  assert.equal(b.before.article,b.after.article)
  assert.equal(b.before.packets,b.after.packets)
 }
 await shot('trace')
 const c=await step('source',async()=>{
  await click('#proof [data-view=lean]')
  await page.waitForSelector('#proof>pre')
 })
 if(!old)assert.equal(c.before.tab,c.after.tab)
 await shot('source')
 if(width<960)await click(old?'#panels [data-panel=map]':'#modes [data-mode=geometry]')
 const node=page.locator('.argumentStage button').last()
 const path=await node.getAttribute('data-occurrence')
 const d=await step('node',async()=>{
  await node.click()
  await page.waitForSelector('.termTree .active[data-route="'+path+'"]')
 })
 assert.equal(d.after.trace,path)
 assert.equal(d.after.root,path)
 if(!old){
  await page.locator('#evidence').evaluate(el=>{el.scrollTop=45})
  const e=await step('back',async()=>{
   await click('#proof [data-view=read]')
   await page.waitForSelector('.typeOutline > .typePart')
  })
  assert.equal(e.before.root,e.after.root)
  assert.equal(e.before.tab,e.after.tab)
  const lean=await step('lean',()=>click('#step [data-enlarge]'))
  assert.equal(lean.after.pane,'verify')
  assert(!await page.locator('#reading').isVisible())
  assert(await page.locator('#evidence').isVisible())
  await shot('expanded')
  const restored=await step('restore',()=>page.keyboard.press('Escape'))
  assert.equal(restored.after.pane,'')
  assert.equal(restored.after.root,path)
  const paper=await step('paper',()=>click('#expandArticle'))
  assert.equal(paper.after.pane,'paper')
  assert(await page.locator('#reading').isVisible())
  assert(!await page.locator('#evidence').isVisible())
  await shot('article')
  await click('#restorePane')
  assert.equal((await snapshot()).root,path)
  const marks=await step('coverage',()=>click('#coverage'))
  assert.equal(marks.after.marks,'true')
  assert.equal(marks.after.root,path)
  await click('#coverage')
  if(width<960)await click('#modes [data-mode=geometry]')
  const turn=await step('rotate',()=>page.locator('.argumentStage').press('ArrowRight'))
  assert.notEqual(turn.before.angle,turn.after.angle)
  assert.equal(turn.after.root,path)
  const move=await step('scroll',async()=>{
   await page.locator('[data-section="1"]').evaluate(el=>el.scrollIntoView({block:'start'}))
   await page.waitForSelector('#reader[data-key="0-1"] .prose')
  })
  assert.equal(move.after.claim,'0-1')
  assert.notEqual(move.before.root,move.after.root)
 }
 assert.deepEqual(errors,[])
 await page.close()
 return log
}
;(async()=>{
 const b=await chromium.launch(process.env.CHROME?{channel:'chrome'}:{})
 try{
  const log={}
  for(const width of [1440,390]){
   if(process.env.BASELINE_URL)log['old'+width]=await measure(b,process.env.BASELINE_URL,width,true)
   log['new'+width]=await measure(b,process.env.ATLAS_URL,width,false)
  }
  if(process.env.MEASUREMENTS)fs.writeFileSync(process.env.MEASUREMENTS,JSON.stringify(log,null,2))
 }finally{await b.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
