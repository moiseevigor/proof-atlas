// Private SE(2) walkthrough. Only local screenshots contain article data.
const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const base=process.env.ATLAS_URL||'http://127.0.0.1:8897/'
async function check(browser,width,claim,id){
 const page=await browser.newPage({viewport:{width,height:900},hasTouch:width<500})
 const errors=[]
 page.setDefaultTimeout(15000)
 page.on('pageerror',err=>errors.push(err.message))
 let packets=0
 page.on('request',req=>{if(req.url().endsWith('/terms/'+id+'.gz'))packets++})
 await page.goto(base+'#book=1&claim='+claim+'&id='+id+'&mode=geometry&view=read')
 const click=sel=>page.locator(sel).first().click()
 const frames=()=>page.evaluate(()=>new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r))))
 const shot=async label=>{if(process.env.SHOT)await page.screenshot({path:process.env.SHOT+width+'-'+id+'-'+label+'.png'})}
 if(width<960)await click('#modes [data-mode=geometry]')
 await page.waitForSelector('.argumentStage button')
 await page.waitForTimeout(800)
 await shot('geometry')
 const chosen=page.locator('.argumentStage button').last()
 const route=await chosen.getAttribute('data-occurrence')
 await chosen.click()
 await page.waitForSelector('.termTree .active[data-route="'+route+'"]')
 if(width<960)await click('#modes [data-mode=geometry]')
 await page.waitForSelector('.argumentStage button')
 const stage=page.locator('.argumentStage')
 const positions=()=>stage.evaluate(el=>Array.from(el.querySelectorAll('button'),x=>[x.dataset.occurrence,x.style.left,x.style.top]))
 const canvas=page.locator('#graph')
 const pixels=()=>canvas.evaluate(el=>el.toDataURL())
 for(const kind of ['argument','pyramid']){
  const read=kind==='argument'?positions:pixels
  if(kind==='pyramid')await click('#pyramidTab')
  await frames()
  const original=await read()
  await (kind==='argument'?stage:canvas).press('ArrowRight')
  await click(kind==='argument'?'[data-zoom=out]':'#minus')
  await frames()
  const rotated=await read()
  await shot(kind)
  assert.notDeepEqual(rotated,original)
  const hash=page.url(),before=packets
  const top=()=>page.locator('#stream').evaluate(el=>el.scrollTop)
  const offset=await top()
  await click('#contentsTab')
  await page.waitForSelector('#outline .chosen')
  assert.equal(await page.getAttribute('#outline .chosen','data-pick'),'1,'+claim)
  assert(!await stage.isVisible()&&!await canvas.isVisible())
  if(kind==='argument')await shot('contents')
  await click('#geometryTab')
  await frames()
  assert.equal(await page.getAttribute('#'+kind+'Tab','aria-pressed'),'true')
  assert.deepEqual(await read(),rotated,kind+' camera changed')
  assert.equal(page.url(),hash)
  assert.equal(await top(),offset)
  assert.equal(await page.getAttribute('.termTree .active','data-route'),route)
  assert.equal(packets,before)
  console.log(width,id,kind,'preserved')
 }
 const before=packets
 await click('#compare')
 const current='#articleReview .pair[data-claim="'+claim+'"]'
 await page.waitForSelector(current+' pre:visible')
 await page.waitForFunction(sel=>!document.querySelector(sel+' pre').textContent.includes('Checking statement'),current)
 assert.equal(packets,before)
 await click(current+' .extra summary')
 await page.waitForSelector(current+' .extra details summary')
 const name=await page.locator(current+' .extra details summary').first().textContent()
 await page.fill('#articleReview input',name)
 await page.waitForSelector(current+' .extra details[open] pre')
 await page.keyboard.press('Escape')
 await click('#contentsTab')
 const destination=claim===7?8:36
 const link=page.locator('#outline [data-pick="1,'+destination+'"]')
 await link.evaluate(el=>el.closest('details').open=true)
 await link.click()
 await page.waitForSelector('#reader[data-key="1-'+destination+'"]')
 if(width<960)await click('#modes [data-mode=geometry]')
 await page.waitForSelector('#outline .chosen[data-pick="1,'+destination+'"]')
 await click('#geometryTab')
 await page.waitForSelector('#graph')
 assert.deepEqual(errors,[])
 await page.close()
}
;(async()=>{
 const b=await chromium.launch({channel:'chrome'})
 try{
  for(const width of [1440,390])for(const [claim,id] of [[7,1199],[37,1440]])await check(b,width,claim,id)
 }finally{await b.close()}
})().catch(err=>{console.error(err);process.exitCode=1})