// Pass the annotated probe, archived drift and default temperature directories and reports as pairs.
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const assert=require('node:assert/strict')
const fs=require('node:fs')

async function test(browser,dir,file,claim,count,missing){
 const report=JSON.parse(fs.readFileSync(file))
 const rows=report.results[0].inputs
 const hypotheses=rows.filter(r=>r.proposition&&!r.instance)
 assert.equal(hypotheses.length,count)
 const server=spawn('proof-atlas',['serve',dir,'--report',file,'--port','0'],{stdio:['ignore','pipe','inherit']})
 const page=await browser.newPage({viewport:{width:1440,height:940}})
 const errors=[]
 page.on('pageerror',e=>errors.push(e.message))
 page.setDefaultTimeout(7500)
 try{
  const url=await Promise.race([once(server.stdout,'data').then(([data])=>data.toString().trim()),
   once(server,'exit').then(()=>{throw Error('Reader failed to start')})])
  const start=url+'#book=0&claim='+claim+'&id=0&mode=lean&view=read'
  const panel=page.locator('#proof .inputRoles')
  await page.goto(start)
  const summary=panel.locator('summary')
  await summary.click()
  assert.match(await summary.textContent(),new RegExp(count+' non-instance hypotheses · '+missing+' without passage links'))
  assert.equal(await panel.locator('[data-route]').count(),rows.length)
  assert.equal(await panel.getByText('No direct passage link.',{exact:true}).count(),missing)
  if(claim===3){
   assert.equal(await panel.locator('code').filter({hasText:'Law ·'}).count(),3)
   assert.equal(await panel.locator('p').filter({hasText:'Conjunct left'}).count(),9)
  }
  for(const row of hypotheses){
   const button=panel.locator('[data-route="'+row.route+'"]')
   if(!await button.isVisible())await summary.click()
   await button.click()
   await page.locator('#finder .termTree .active[data-route="'+row.route+'"]').waitFor()
  }
  await page.locator('#review').click()
  await page.locator('#modal .inputRoles summary').click()
  assert.equal(await page.locator('#modal .inputRoles button').count(),0)
  await page.keyboard.press('Escape')
  for(const index of new Set(hypotheses.flatMap(r=>r.premises.map(p=>p.index)))){
   await page.goto(start)
   const link=panel.locator('[data-detour="'+index+'"]').first()
   await summary.waitFor()
   if(!await link.isVisible())await summary.click()
   await link.click()
   await page.waitForURL(u=>new URLSearchParams(u.hash.slice(1)).get('claim')===String(index))
   await page.locator('[data-caller]').first().click()
   await summary.waitFor()
  }
  assert.deepEqual(errors,[])
  console.log(dir,'passed')
 }finally{
  server.kill()
  await page.close()
 }
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 const [probe,first,drift,second,temp,third]=process.argv.slice(2)
 try{
  await test(browser,probe,first,2,2,0)
  await test(browser,drift,second,3,5,0)
  await test(browser,temp,third,1,2,2)
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
