const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const zlib=require('node:zlib')
const base=process.env.ATLAS_URL||'http://127.0.0.1:8881/'
async function run(){
 const browser=await chromium.launch(process.env.CHROME?{channel:'chrome'}:{})
 try{
  for(const width of [1440,390]){
   const page=await browser.newPage({viewport:{width,height:900},hasTouch:width<500})
   const errors=[]
   page.on('pageerror',err=>{errors.push(err.message);console.log(err.message)})
   page.setDefaultTimeout(4500)
   const click=selector=>page.locator(selector).click()
   const shot=async label=>{
    if(process.env.READER_SHOT)await page.screenshot({path:process.env.READER_SHOT+label+width+'.png'})
   }
   await page.goto(base+'gallery/')
   const urls=await page.locator('.entry,.study').evaluateAll(nodes=>nodes.map(el=>el.href+(el.matches('.entry')?'reader/':'')))
   assert.equal(urls.length,7)
   let checked=0
   for(const url of urls){
    const [book]=await (await page.request.get(url+'books.json')).json()
    for(const [claim,c] of book.claims.entries()){
     for(const id of c.ids){
      console.log(width,url,claim)
      const focus=url+'#mode=lean&view=lean&claim='+claim+'&id='+id
      await page.goto(focus)
      await page.waitForSelector('#proof>pre')
      await click('#step [data-priority]')
      await page.waitForSelector('main.verify #proof>pre')
      const z=JSON.parse(zlib.gunzipSync(await (await page.request.get(url+'terms/'+id+'.gz')).body()))
      assert.equal(await page.locator('#proof>pre').textContent(),z.lean)
      if(width>960){
       const evidence=await page.locator('#evidence').boundingBox()
       const reading=await page.locator('#reading').boundingBox()
       assert(evidence.x<reading.x&&evidence.width>reading.width)
      }else assert(!await page.locator('#reading').isVisible())
      const collatz=url.includes('collatz')&&claim===0
      if(collatz)await shot('verify')
      await click('#proof [data-view=read]')
      await page.waitForSelector('.typePart')
      if(collatz)await shot('statement')
      const goal=page.locator('.typePart').last()
      const route=await goal.getAttribute('data-route')
      assert.match(route,/^type(\/body)*$/)
      await goal.click()
      await page.waitForSelector('.termTree .active[data-route="'+route+'"]')
      assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width)
      if(collatz){
       await page.reload()
       await page.waitForSelector('main.verify .termTree .active[data-route="'+route+'"]')
      }
      if(collatz){
       await page.keyboard.press('/')
       await page.waitForSelector('#dialog[open]')
       await page.keyboard.press('Escape')
       await page.waitForSelector('#dialog:not([open])',{state:'attached'})
       assert.equal(await page.locator('main.verify').count(),1)
       await page.keyboard.press('Escape')
      }else await click('#step [data-priority]')
      await page.waitForSelector('main:not(.verify) .termTree .active[data-route="'+route+'"]')
      if(collatz){
       assert.equal(new URLSearchParams(new URL(page.url()).hash.slice(1)).get('route'),route)
       await page.keyboard.press('Escape')
       await page.waitForSelector('main[data-mode=article]')
       await page.keyboard.press('Escape')
       await page.waitForSelector('#browse:focus')
      }
      assert.deepEqual(errors,[])
      checked++
     }
    }
   }
   console.log(width,checked,'proofs verified')
   await page.close()
  }
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
