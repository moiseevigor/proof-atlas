// Run against a local build/pages server with ATLAS_URL=http://127.0.0.1:8877/.
const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const base=process.env.ATLAS_URL || 'http://127.0.0.1:8877/'
async function run(){
 const browser=await chromium.launch(process.env.CHROME?{channel:'chrome'}:{})
 try{
  for(const width of [1440,390]){
   const page=await browser.newPage({viewport:{width,height:900},hasTouch:width<500})
   const errors=[]
   page.on('pageerror',err=>errors.push(err.message))
   page.setDefaultTimeout(5000)
   const click=selector=>page.locator(selector).click()
   const shot=async label=>{
    if(process.env.READER_SHOT)await page.screenshot({path:process.env.READER_SHOT+label+width+'.png'})
   }
   await page.goto(base+'gallery/')
   const urls=await page.locator('.entry,.study').evaluateAll(nodes=>nodes.map(el=>el.href+(el.matches('.entry')?'reader/':'')))
   assert.equal(urls.length,7)
   let checked=0,formal=0
   for(const url of urls){
    console.log(width,url)
    const collatz=url.includes('collatz')
    const [book]=await (await page.request.get(url+'books.json')).json()
    await page.goto(url)
    await page.waitForSelector('main[data-mode=article] #reader .prose')
    await page.waitForFunction(()=>![...document.querySelectorAll('article .prose')].some(p=>p.textContent==='Loading…'))
    assert.equal(await page.locator('article[data-section] .prose:visible').count(),book.claims.length)
    assert.equal(await page.locator('#coverage').getAttribute('aria-pressed'),'false')
    if(collatz)await shot('paper')
    if(width<500)await page.tap('#tools')
    else await page.mouse.move(1,270)
    await click('#coverage')
    assert.equal(await page.locator('.linkCount:visible').count(),book.claims.length)
    await click('#coverage')
    await page.keyboard.press('m')
    await click('#modes [data-mode=geometry]')
    for(const [j,c] of book.claims.entries()){
     if(j)await page.locator('article[data-section="'+j+'"]').evaluate(el=>el.scrollIntoView({block:'start'}))
     await page.waitForSelector('article[data-section="'+j+'"] #reader[data-key="0-'+j+'"] .prose')
     await page.waitForTimeout(300)
     assert.equal(await page.locator('#reader').getAttribute('data-key'),'0-'+j)
     assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width)
     checked++
     if(!c.ids.length){
      assert.match(await page.innerText('#content'),/No Lean theorem/)
      continue
     }
     await page.waitForSelector('.argumentStage button')
     formal++
     if(collatz&&j===0){
      await shot('argument')
      const stage=page.locator('.argumentStage')
      const zoom=page.locator('[data-zoom=out]')
      for(let k=0;k<5;k++)await zoom.click()
      const angle=()=>stage.locator('button').last().evaluate(el=>el.style.left)
      const prev=await angle(),box=await stage.boundingBox()
      await page.mouse.move(box.x+22,box.y+55)
      await page.mouse.down()
      await page.mouse.move(box.x+80,box.y+95,{steps:6})
      await page.mouse.up()
      assert.notEqual(await angle(),prev)
      await click('[data-zoom=reset]')
      await click('#pyramidTab')
      await page.waitForTimeout(350)
      await shot('pyramid')
      assert.equal(await page.locator('#flat').getAttribute('aria-pressed'),'false')
      for(let k=0;k<5;k++)await click('#minus')
      const canvas=page.locator('#graph')
      const image=()=>canvas.evaluate(el=>el.toDataURL())
      const old=await image(),rect=await canvas.boundingBox()
      await page.mouse.move(rect.x+52,rect.y+97)
      await page.mouse.down()
      await page.mouse.move(rect.x+138,rect.y+126,{steps:6})
      await page.mouse.up()
      assert.notEqual(await image(),old)
      await click('#reset')
      await click('#argumentTab')
     }
     const node=page.locator('.argumentStage button').last()
     const route=await node.getAttribute('data-occurrence')
     await node.click()
     await page.waitForSelector('.termTree .active[data-route="'+route+'"]')
     assert.equal(new URLSearchParams(new URL(page.url()).hash.slice(1)).get('route'),route)
     await click('#proof [data-view=lean]')
     await page.waitForSelector('#proof > pre')
     if(collatz&&j===0)await shot('source')
     if(width<500)await click('#modes [data-mode=geometry]')
    }
    await page.keyboard.press('Escape')
    await page.waitForSelector('main[data-mode=article]')
    assert.equal(await page.locator('#left:visible,#evidence:visible').count(),0)
    assert.deepEqual(errors,[])
   }
   console.log(width,checked,'claims,',formal,'mapped proofs')
   await page.close()
  }
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
