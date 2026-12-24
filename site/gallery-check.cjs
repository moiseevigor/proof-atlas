const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const assert=require('node:assert/strict')
const base=process.env.ATLAS_URL || 'http://127.0.0.1:18918/'
// The reader imports many modules at once. Avoid dropping requests on a short listen queue.
const serve = `
from http.server import ThreadingHTTPServer, SimpleHTTPRequestHandler
ThreadingHTTPServer.request_queue_size = 128
ThreadingHTTPServer(("127.0.0.1",18918), SimpleHTTPRequestHandler).serve_forever()
`
const server=process.env.ATLAS_URL ? null : spawn('python',['-c',serve],{cwd:'build/pages',stdio:'ignore'})

async function check(){
  const browser=await chromium.launch(process.env.CHROME?{channel:'chrome'}:{})
  try{
    const page=await browser.newPage()
    page.setDefaultTimeout(30000)
    const errors=[]
    page.on('pageerror',e=>errors.push(e.message))
    page.on('response',r=>{if(r.status()>=400)errors.push(r.status()+' '+r.url())})
    await page.goto(base)
    const preview=await page.locator('.preview .entry,.preview .study').evaluateAll(nodes=>nodes.map(a=>a.href))
    await page.getByText('Gallery',{exact:true}).click()
    await page.waitForSelector('.shelf')
    const links=await page.locator('.entry').evaluateAll(nodes=>nodes.map(a=>a.href))
    const studies=await page.locator('.study').evaluateAll(nodes=>nodes.map(a=>a.href))
    assert.equal(links.length,3)
    assert.equal(studies.length,4)
    assert.deepEqual(preview,[...links,...studies])
    for (const width of [1280,360]){
      await page.setViewportSize({width,height:830})
      for(const url of [base,base+'demo/',base+'gallery/',...links]){
        await page.goto(url)
        assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width,url)
        assert.equal(await page.locator('link[rel=canonical]').getAttribute('href'),url.replace(base,'https://proofatlas.dev/'))
        if(url===base && process.env.GALLERY_SHOT)
          await page.locator('.preview').screenshot({path:process.env.GALLERY_SHOT+width+'home.png'})
        if(url===base+'gallery/' && process.env.GALLERY_SHOT)
          await page.screenshot({path:process.env.GALLERY_SHOT+width+'.png',fullPage:true})
      }
    }
    await page.setViewportSize({width:1280,height:840})
    for(const url of links){
      await page.goto(url)
      const names=await page.locator('a[href$=".lean"]').allInnerTexts()
      const data=await page.request.get(url+'reader/atlas.json')
      assert.deepEqual((await data.json()).map(row=>row.name),names)
      for (const selector of ['a.read','a.comparison']){
        await page.goto(url)
        await page.locator(selector).click()
        console.log(page.url())
        await page.waitForSelector('#finder .termTree').catch(async error=>{
          console.log(errors,(await page.locator('body').innerText()).slice(0,490))
          throw error
        })
        assert.equal(await page.locator('.atlas_note').evaluate(a=>a.href),url)
        await page.locator('.atlas_return').click()
        assert.equal(page.url(),base+'gallery/')
      }
    }
    const checks=[
      ['44.52%', '38.73%','Common'], ['2.98','2.99','9'],
      ['Gap 4.10','Overlap 0.52','4'], ['0.2 °C','0.0 °C','3']
    ]
    for(const [index,url] of studies.entries()){
      console.log(url)
      await page.goto(url)
      await page.waitForSelector('#reader .prose')
      const panel=page.locator('.atlas_study')
      const [before,after,value]=checks[index]
      const result=panel.locator('output')
      assert.ok((await result.innerText()).includes(before),await result.innerText())
      if(index===0) await panel.locator('select').selectOption(value)
      else await panel.locator('input').fill(value)
      assert.ok((await result.innerText()).includes(after),await result.innerText())
      await panel.getByText('Inspect the original proof').click()
      await page.waitForSelector('#finder .termTree')
      const zip=await page.request.get(new URL('edition.zip',url).href)
      assert.equal(zip.status(),200)
      await page.locator('.atlas_return').click()
      assert.equal(page.url(),base+'gallery/')
    }
    const cubes=base+'gallery/sums-of-three-cubes/reader/#book=0&claim=0&mode=geometry&view=tree&id=0&route=value/fn/fn'
    for(const width of [1280,360]){
      await page.setViewportSize({width,height:800})
      for(const url of [cubes,cubes.replace('geometry','article'),...studies]){
        await page.goto(url)
        await page.waitForSelector('#reader .prose',{state:'attached'})
        const back=page.locator('.atlas_return')
        assert.ok(await back.isVisible())
        assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width,url)
        if(process.env.GALLERY_SHOT && [cubes,studies[1]].includes(url))
          await page.screenshot({path:process.env.GALLERY_SHOT+width+(url===cubes?'tree':'study')+'.png'})
        await back.click()
        assert.equal(page.url(),base+'gallery/')
      }
    }
    const map=await page.request.get(base+'sitemap.xml')
    const urls=Array.from((await map.text()).matchAll(/<loc>(.*?)<\/loc>/g), match=>match[1])
    assert.deepEqual(urls,[base,base+'demo/',base+'gallery/',...links].map(url=>url.replace(base,'https://proofatlas.dev/')))
    assert.deepEqual(errors,[])
    console.log('Gallery links, proof terms, studies, layouts and sitemap passed')
  }finally{await browser.close()}
}
check().catch(e=>{console.error(e);process.exitCode=1}).finally(()=>server?.kill())
