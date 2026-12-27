// Private SE(2) walkthrough, ceilings 0.105.0. No manuscript data in this test.
const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const base=process.env.ATLAS_URL||'http://127.0.0.1:8897/'
const cases=[
 [7,1199,'circle','speed',24151745,14,194,'projection_factorization'],
 [37,1440,'m0','cut',4553803,19,27,'second_control_positive']
]
async function check(browser,width,[claim,id,first,second,total,names,depth,needle]){
 const page=await browser.newPage({viewport:{width,height:900},hasTouch:width<500})
 const errors=[]
 page.on('pageerror',err=>errors.push(err.message))
 const shot=async label=>{if(process.env.READER_SHOT)await page.screenshot({path:process.env.READER_SHOT+id+'-'+width+'-'+label+'.png'})}
 const click=s=>page.locator(s).first().click()
 const route=()=>page.getAttribute('.termTree .active','data-route')
 const wait=async s=>page.waitForSelector(s)
 const url=base+'#book=1&claim='+claim+'&id='+id+'&mode=geometry&view=read'
 await page.goto(url)
 await page.waitForFunction(()=>document.querySelector('.argumentStage button'))
 const nodes=await page.locator('.argumentStage button').allTextContents()
 console.log(width,id,nodes)
 assert(nodes.includes(id===1199?'Use circle':'G'))
 if(width<960)await click('#modes [data-mode=lean]')
 await wait('.mathOutline')
 await shot('overview')
 const step=page.locator('.mathOutline>ol button[data-route]').first()
 const stepRoute=await step.getAttribute('data-route')
 await step.click()
 await wait('.termTree .active[data-route="'+stepRoute+'"]')
 for(const name of [first,second]){
  await click('#proof [data-view=read]')
  const uses=page.locator('.inputRow').filter({has:page.getByText(name,{exact:true})}).locator('[data-uses]')
  const binder=await uses.getAttribute('data-uses')
  await uses.click()
  await wait('.results input')
  const use=await route()
  assert(use.startsWith(binder+'/body/'))
  assert.equal(await page.locator('.termTree .binder').first().getAttribute('data-route'),binder)
  console.log(name,await page.getAttribute('.results input','max'),use.split('/').length-1)
  await click('.tracePrevious')
  await wait('.inputRow')
  await click('#proof [data-view=tree]')
  await wait('.termTree .active')
 }
 const query=page.locator('#finder input[type=search]')
 await query.fill('pow')
 await query.press('Enter')
 const rank=page.locator('#finder .results input')
 await wait('.results select')
 assert.equal(Number(await rank.getAttribute('max')),total)
 const group=page.getByLabel('Constant name',{exact:true})
 assert.equal(await group.locator('option').count(),names+1)
 await rank.fill(String(total))
 await rank.press('Enter')
 const last=await route()
 assert.equal(last.split('/').length-1,depth)
 await page.reload()
 await wait('.results input')
 assert.equal(await route(),last)
 assert.equal(await rank.inputValue(),String(total))
 assert.equal(await query.inputValue(),'pow')
 await group.selectOption('HPow.hPow')
 assert(Number(await rank.getAttribute('max'))<total)
 await shot('group')
 await click('.tracePrevious')
 await page.waitForFunction(p=>document.querySelector('.termTree .active')?.dataset.route===p,last)
 assert.equal(await rank.inputValue(),String(total))
 const region=page.getByLabel('Argument region')
 const prefix=await region.locator('option').last().getAttribute('value')
 await region.selectOption(prefix)
 await wait('.results input')
 assert((await route()).startsWith(prefix))
 assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width)
 await comparison(page,needle,shot)
 assert.deepEqual(errors,[])
 await page.close()
}
;(async()=>{
 const b=await chromium.launch(process.env.CHROME?{channel:'chrome'}:{})
 try{for(const width of [1440,390])for(const sample of cases)await check(b,width,sample)}
 finally{await b.close()}
})().catch(err=>{console.error(err);process.exitCode=1})

async function comparison(page,needle,shot){
 await page.locator('#compare').click()
 const filter=page.locator('#articleReview input')
 await page.waitForFunction(()=>document.querySelector('#articleReview [role=status]')?.textContent.includes('passages'))
 const current=page.locator('#articleReview .pair[data-claim="'+(needle==='projection_factorization'?7:37)+'"]')
 await page.waitForFunction(()=>document.fonts.status==='loaded')
 assert(Math.abs((await current.boundingBox()).y-(await page.locator('.sheets').boundingBox()).y)<4)
 if(page.viewportSize().width<850){
  await current.locator('.comparisonPaper .pairJump').click()
  assert((await current.locator('.statements').boundingBox()).y<175)
  await shot('lean')
  await current.locator('.statements .pairJump').click()
 }
 await filter.fill(needle)
 const match=page.locator('#articleReview .pair:visible')
 await match.locator('pre:visible').first().waitFor()
 await page.waitForFunction(needle=>Array.from(document.querySelectorAll('#articleReview pre')).some(x=>x.textContent.includes(needle)),needle)
 assert.equal(await match.count(),1)
 assert.equal(await page.evaluate(()=>document.querySelector('.sheets').scrollWidth<=document.querySelector('.sheets').clientWidth+1),true)
 await shot('compare')
 const prose=await match.locator('.prose').evaluate(el=>el.textContent.trim().slice(0,22))
 await filter.fill(prose)
 assert(await match.count()>0)
 await page.keyboard.press('Escape')
 await page.locator('#articleReview').waitFor({state:'detached'})
}
