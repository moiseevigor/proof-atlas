const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const assert=require('node:assert/strict')
async function run(browser){
 const server=spawn('python3',['-u','-m','http.server','0','--bind','127.0.0.1','--directory','site'],{stdio:['ignore','pipe','ignore']})
 const page=await browser.newPage()
 const errors=[]
 page.setDefaultTimeout(7500)
 page.on('pageerror',err=>errors.push(err.message))
 try{
  const [line]=await once(server.stdout,'data')
  const url='http://127.0.0.1:'+String(line).match(/port (\d+)/)[1]+'/'
  const host=page.locator('#reader [data-change]')
  const result=host.locator('[role=status]')
  const fill=(k,v)=>host.locator('input[name='+k+']').fill(v)
  const check=async re=>assert.match(await result.innerText(),re)
  await page.goto(url+'#book=0&claim=0&mode=article')
  await check(/Excluded change/)
  await check(/\[0.45, 0.8\]/)
  await check(/stability ceiling/)
  const save=host.getByText('Save inputs and result for Lean')
  async function capture(name){
   const ready=page.waitForEvent('download')
   await save.click()
   const file=await ready
   assert.equal(file.suggestedFilename(),'calibration.json')
   await file.saveAs(name+'.json')
  }
  await capture('excluded')
  const paths=JSON.parse(await host.getAttribute('data-change')).paths
  await fill('q','0.449999999999')
  await check(/Excluded change/)
  await capture('precise')
  await fill('q','0,45')
  await check(/x = 10.2 and y = 10.65/)
  await capture('left')
  await fill('q','0.8')
  await check(/e = 0.1 and f = -0.1/)
  await capture('right')
  await fill('q','0.800000000001')
  await check(/stability floor/)
  await fill('s','0.7')
  await fill('t','1')
  await check(/Inconsistent limits/)
  await capture('empty')
  await fill('s','1e-3')
  await check(/Enter signed decimals/)
  assert.equal(await host.locator('[aria-invalid=true]').count(),1)
  assert.ok(await save.isDisabled())
  await host.getByText('Reset example').click()
  await check(/Excluded change/)
  await page.setViewportSize({width:320,height:780})
  assert.ok(await host.evaluate(e=>e.scrollWidth<=e.clientWidth+1))
  await page.setViewportSize({width:1280,height:840})
  for(const [i,path] of paths.entries()){
   if(i<6){
    if(!await host.locator('details').first().evaluate(el=>el.open))await host.locator('summary').first().click()
    await host.locator('ol a').nth(i).click()
   }else{
    await fill('q',i===6?'0.45':'0.8')
    await result.locator('a').click()
   }
   await page.locator('#finder .termTree .active[data-route="'+path+'"]').waitFor()
   await page.goto(url+'#book=0&claim=0&mode=article')
   await host.waitFor()
  }
  const count=await page.evaluate(async()=>{
    const {possibleChange}=await import('/possible-change.js')
    let count=0
    const values=[-1n,0n,1n]
    for(const l of values)for(const u of values)for(const m of values)for(const v of values)
    for(const s of values)for(const t of values){
      const a=-1n,b=2n,changes=[]
      for(let e=l;e<=u;e++)for(let f=m;f<=v;f++)if(s<=f-e&&f-e<=t)changes.push((b-f)-(a-e))
      for(let q=0n;q<=6n;q++){
        const {range,witness:w}=possibleChange({a,b,l,u,m,v,s,t,q})
        if(!!w!==changes.includes(q)||!!range!==!!changes.length)throw Error('Existence mismatch')
        if(range&&(!changes.includes(range[0])||!changes.includes(range[1])||changes.some(c=>c<range[0]||c>range[1])))throw Error('Wrong range')
        if(w&&!(a===w.x+w.e&&b===w.y+w.f&&q===w.y-w.x&&l<=w.e&&w.e<=u&&m<=w.f&&w.f<=v&&s<=w.f-w.e&&w.f-w.e<=t))throw Error('Bad witness')
        count++
      }
    }
    return count
  })
  assert.equal(count,5103)
  assert.deepEqual(errors,[])
  console.log(count,'grid checks and all eight Lean position links passed')
 }finally{await page.close();server.kill()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{await run(browser)}finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
