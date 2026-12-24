// Run from a fresh directory with nearest and echo initialized as packaged and echo.
const {chromium}=require('playwright')
const {spawn,execFileSync}=require('node:child_process')
const {once}=require('node:events')
const fs=require('node:fs')
const assert=require('node:assert/strict')

async function test(browser,dir,book,claim,id,route){
  const cmd=['link',dir,String(book),String(claim)]
  if(route)cmd.push('--id',String(id),'--route',route)
  const fragment=execFileSync('proof-atlas',cmd).toString().trim()
  const server=spawn('proof-atlas',['serve',dir,'--port','0'],{stdio:['ignore','pipe','inherit']})
  const page=await browser.newPage({viewport:{width:1440,height:940}})
  const errors=[]
  page.setDefaultTimeout(10000)
  page.on('pageerror',e=>errors.push(e.message))
  try{
    const url=await Promise.race([once(server.stdout,'data').then(([b])=>b.toString().trim()),
      once(server,'exit').then(()=>{throw Error('server failed')})])
    await page.goto(url+'?private=omit'+fragment)
    const match=page.getByText(/Citation matched/).first()
    await match.waitFor()
    if(route)await page.locator('#finder .termTree button.active[data-route="'+route+'"]').waitFor()
    await page.getByRole('button',{name:route?'Cite this step':'Cite this claim',exact:true}).click()
    assert.equal(await page.getByLabel('Citation URL').inputValue(),url+fragment)
    await page.setViewportSize({width:320,height:780})
    assert.ok(await page.locator('#modal').evaluate(el=>el.scrollWidth<=el.clientWidth+1))
    await page.keyboard.press('Escape')
    await page.setViewportSize({width:1440,height:940})
    const failed=page.locator('#citationNotice[role=alert]')
    for(const bad of [fragment.replace('claim='+claim,'claim=9999'),fragment+'&claim='+claim,
      fragment.replace('anchor=','anchor=0'),fragment.replace(/(route|mode)=[^&]+/,'$1=value')]){
      await page.goto(url+bad)
      await failed.waitFor()
      assert.equal(await page.locator('main').isVisible(),false)
      await page.goto(url+fragment)
      await match.waitFor()
    }
    if(dir==='packaged'){
      for(const path of ['books.json','atlas.json','read/0-4.html','intervals.tex','terms/2.gz']){
        await page.route('**/'+path,async handler=>{
          const body=fs.readFileSync(dir+'/'+path)
          await handler.fulfill({body:path.endsWith('.gz')?Buffer.from('bad'):Buffer.concat([body,Buffer.from(' ')])})
        })
        await page.reload()
        await failed.waitFor()
        await page.unroute('**/'+path)
        await page.reload()
        await match.waitFor()
      }
    }
    await page.goto(url+fragment+'&claim=1')
    await failed.waitFor()
    await failed.locator('a').click()
    await page.locator('#reader .prose').waitFor()
    assert.deepEqual(errors,[])
    console.log(dir,fragment)
  }finally{await page.close();server.kill()}
}

async function run(){
 const browser=await chromium.launch({channel:'chrome'})
 try{
  const path=fs.readFileSync('packaged/read/0-4.html','utf8').matchAll(/data-cell-route="([^"]+)"/g)
  await test(browser,'packaged',0,4,2,[...path][1][1])
  await test(browser,'echo',0,0)
  if(process.argv[2])await test(browser,process.argv[2],0,63,122,'type'+'/body'.repeat(19))
  if(process.argv[3])await test(browser,process.argv[3],2,15,1521,'type/body/body/body/body/value/arg/fn/fn/fn')
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
