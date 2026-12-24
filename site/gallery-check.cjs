const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const assert=require('node:assert/strict')
const base=process.env.ATLAS_URL || 'http://127.0.0.1:18918/'
const server=process.env.ATLAS_URL ? null : spawn('python',['-m','http.server','18918','--directory','build/pages','--bind','127.0.0.1'])

async function check(){
  const browser=await chromium.launch(process.env.CHROME?{channel:'chrome'}:{})
  try{
    const page=await browser.newPage()
    const errors=[]
    page.on('pageerror',e=>errors.push(e.message))
    page.on('response',r=>{if(r.status()>=400)errors.push(r.status()+' '+r.url())})
    await page.goto(base)
    await page.getByText('Gallery',{exact:true}).click()
    await page.waitForSelector('.shelf')
    const links=await page.locator('.entry').evaluateAll(nodes=>nodes.map(a=>a.href))
    const studies=await page.locator('.study').evaluateAll(nodes=>nodes.map(a=>a.href))
    assert.equal(links.length,3)
    assert.equal(studies.length,4)
    for (const width of [1280,360]){
      await page.setViewportSize({width,height:830})
      for(const url of [base,base+'demo/',base+'gallery/',...links]){
        await page.goto(url)
        assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width,url)
        assert.equal(await page.locator('link[rel=canonical]').getAttribute('href'),url.replace(base,'https://proofatlas.dev/'))
        if(url===base+'gallery/' && process.env.GALLERY_SHOT)
          await page.screenshot({path:process.env.GALLERY_SHOT+width+'.png',fullPage:true})
      }
    }
    await page.setViewportSize({width:1280,height:840})
    for(const url of links){
      await page.goto(url)
      const name=await page.locator('a[href$=".lean"]').innerText()
      await page.locator('a.read').click()
      await page.waitForSelector('#finder .termTree')
      const data=await page.request.get(url+'reader/atlas.json')
      assert.equal((await data.json())[0].name,name)
      console.log(name,page.url())
    }
    for(const url of studies){
      await page.goto(url)
      await page.waitForSelector('#reader .prose')
    }
    const map=await page.request.get(base+'sitemap.xml')
    const urls=Array.from((await map.text()).matchAll(/<loc>(.*?)<\/loc>/g), match=>match[1])
    assert.deepEqual(urls,[base,base+'demo/',base+'gallery/',...links].map(url=>url.replace(base,'https://proofatlas.dev/')))
    assert.deepEqual(errors,[])
    console.log('Gallery links, proof terms, studies, layouts and sitemap passed')
  }finally{await browser.close()}
}
check().catch(e=>{console.error(e);process.exitCode=1}).finally(()=>server?.kill())
