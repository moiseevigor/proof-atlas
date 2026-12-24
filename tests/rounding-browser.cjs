// Run against "init --example nearest" or "bounds tests/fixtures/rounding-control.json".
// Pass a static build directory as the second argument to test that site instead.
const { chromium } = require('playwright')
const { spawn } = require('node:child_process')
const assert = require('node:assert/strict')
const fs = require('node:fs')
const path = require('node:path')
const { once } = require('node:events')

async function test(dir) {
  const read = file => JSON.parse(fs.readFileSync(path.join(dir, file)))
  const config = JSON.parse(fs.readFileSync(path.join(process.argv[3] || dir,'atlas.config.json')))
  const book = read('books.json')[0]
  const staticDir=process.argv[3]
  const io={stdio:['ignore','pipe','inherit']}
  const server = staticDir
    ? spawn('python3',['-u','-m','http.server','0','--bind','127.0.0.1','--directory',staticDir],io)
    : spawn('proof-atlas', ['serve', dir, '--port', '0'],io)
  let browser
  try {
    const address = await Promise.race([
      once(server.stdout,'data').then(([data])=>data.toString().trim()),
      once(server,'exit').then(()=>{throw Error('Reader failed to start')})
    ])
    const url=staticDir?'http://127.0.0.1:'+address.match(/port (\d+)/)[1]+'/':address
    browser = await chromium.launch({channel:'chrome'})
    const page = await browser.newPage({viewport:{width:1440,height:940}})
    page.setDefaultTimeout(10000)
    const errors = []
    page.on('pageerror', e=>{errors.push(e.message);console.error(e.message)})
    const spec=read('bounds.json')
    const demo=config.key==='expansion-nearest'
    const host=page.locator('[data-rounding=ready]')
    const choose=index=>host.locator('select').selectOption({index})
    const rules=()=>host.locator('dd').allTextContents()
    const article=i=>url+'#book=0&claim='+i+'&mode=article'
    for(let i=2;i<book.claims.length;i++){
      await page.goto(article(i))
      await host.waitFor()
      if(demo){
        assert.deepEqual(await rules(),['0.5 or 0.6','0.6'])
        assert.match((await host.locator('dt').allTextContents())[i===3?0:1],/linked proof/)
      }
    }
    await page.goto(article(4))
    await page.setViewportSize({width:320,height:780})
    await host.waitFor()
    assert.ok(await host.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
    if(demo){
      if(process.env.GRID_IMAGE)await host.screenshot({path:process.env.GRID_IMAGE})
      await host.locator('input').press('ArrowLeft')
      assert.deepEqual(await rules(),['0.5','0.5'])
      await host.locator('button').first().click()
      assert.deepEqual(await rules(),['0.4 or 0.5','0.4'])
      await choose(2)
      assert.deepEqual(await rules(),['73.03 or 73.04','73.04'])
      await host.locator('button').nth(1).click()
      assert.deepEqual(await rules(),['73.04','73.04'])
    }else{
      await choose(0)
      assert.deepEqual(await rules(),['-1.5 or -1.4','-1.4'])
      await host.locator('button').first().click()
      await choose(1)
      assert.deepEqual(await rules(),['Excluded','Excluded'])
      const first=await host.locator('a').getAttribute('href')
      await choose(2)
      assert.deepEqual(await rules(),['-0.1 or 0.0','0.0'])
      assert.notEqual(await host.locator('a').getAttribute('href'),first)
    }
    await page.setViewportSize({width:1440,height:940})
    const route=(await host.locator('a').getAttribute('href')).split('&route=')[1]
    await host.locator('a').click()
    await page.locator('#finder .termTree button.active[data-route="'+route+'"]').waitFor()
    assert.ok((await page.locator('#finder .logicalContext code').allTextContents()).some(t=>t.includes('"'+spec.inputs[1].center+'"')))
    const count=await page.evaluate(async inputs=>{
      const {compareGrid}=await import('./rounding.js')
      if(!compareGrid('-0.0',true,0).allowed)throw Error('negative zero')
      let count=0
      for(const {center,radius} of inputs)for(const width of [true,false]){
        const text=width?radius:center
        const scale=10**text.split('.')[1].length
        for(let i=-100;i<=100;i++){
          const y=Number(text.replace('.',''))*100+i
          const lo=Math.floor(y/100)
          const r=y-lo*100
          const closed=width&&y<0?[]:r===50?[lo,lo+1]:[r<50?lo:lo+1]
          const even=closed.filter(k=>r!==50||k%2===0)
          const g=compareGrid(text,width,i)
          for(const [key,expected] of Object.entries({closed,even})){
            if(JSON.stringify(g[key].map(x=>Math.round(Number(x)*scale)))!==JSON.stringify(expected))throw Error(text+' '+i)
          }
          count++
        }
      }
      if(compareGrid('9007199254740993',false,50).even[0]!=='9007199254740994')throw Error('lost precision')
      return count
    },spec.inputs)
    const changed=JSON.stringify({...spec,inputs:spec.inputs.map((v,i)=>i?v:{...v,radius:'9.9'})})
    await page.route('**/bounds.json',route=>route.fulfill({body:changed}))
    for(const repin of [false,true]){
      if(repin){
        config.pins.bounds=require('node:crypto').createHash('sha256').update(changed).digest('hex')
        await page.route('**/atlas.config.json',route=>route.fulfill({json:config}))
      }
      await page.reload()
      await page.locator('[data-rounding=failed]').waitFor()
      assert.equal(await page.locator('[data-rounding] input').count(),0)
    }
    assert.deepEqual(errors,[])
    console.log(config.key,count,'grid comparisons passed')
  } finally {await browser?.close();server.kill()}
}
test(process.argv[2]).catch(e=>{console.error(e);process.exitCode=1})
