const {chromium}=require('playwright')
const {pathToFileURL}=require('node:url')
const fs=require('node:fs')
const {execFileSync}=require('node:child_process')
const assert=require('node:assert/strict')
const allocation=JSON.parse(fs.readFileSync('rehearsal/allocation.json'))
async function test(){
 const browser=await chromium.launch({channel:'chrome'})
 try{
  for(const row of allocation.assignments){
   const linked=row.mode==='linked'
   const page=await browser.newPage({viewport:linked?{width:360,height:800}:{width:1280,height:940}})
   const errors=[]
   page.on('pageerror',e=>errors.push(e.message))
   page.setDefaultTimeout(5000)
   await page.goto(pathToFileURL('rehearsal/pages/'+row.page).href)
   assert.deepEqual(errors,[])
   const q=s=>page.locator(s)
   const steps=q('#terms section > div:first-of-type > button[data-route]')
   const cite=k=>q('[data-cite="'+k+'"]').click()
   const summary=()=>q('#steps p').innerText()
   const next=()=>q('#next').click()
   assert.equal(await steps.count(),7)
   assert.equal(await q('table button').count(),linked?6:0)
   if(linked){
    for(let i=0;i<6;i++){
     await q('table button').nth(i).click()
     assert.ok(await q('[data-cite="'+(i+1)+'"]').isVisible())
     assert.ok(await q('pre mark').isVisible())
     assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
    }
   }
   for(const [i,picks] of [[2],[6],[6,5],[7],[],[]].entries()){
    await q('#passages button').nth([0,3,1,3,0,4][i]).click()
    await q('input[value="'+([0,2,3].includes(i)?'supported':'unsupported')+'"]').check()
    await q('#reason').fill('Synthetic reasoning '+i)
    if(i===0||i===4)await q('#quantity').fill(i===0?'260':'16')
    if(i===0){
     await next()
     assert.match(await q('#status').innerText(),/decisive steps/)
     await q('#steps button').last().click()
     assert.equal(await summary(),'Unsure')
    }
    for(const k of picks){
     await steps.nth(k-1).click()
     await cite(k)
    }
    if(!picks.length)await page.getByRole('button',{name:'None apply'}).click()
    if(i===0){
     await cite(2)
     assert.match(await summary(),/Select all/)
     await cite(2)
    }
    await next()
    if(i===2){
     await q('#back').click()
     assert.equal(await summary(),'Citing 5, 6')
     await next()
    }
   }
   const download=page.waitForEvent('download')
   await q('#download').click()
   await (await download).saveAs('rehearsal/responses/'+row.mode+'.json')
   assert.deepEqual(errors,[])
   await page.close()
   console.log(row.mode,'six synthetic responses saved')
  }
  const summarize=(...args)=>JSON.parse(execFileSync('proof-atlas',['cohort','article','rehearsal','--plan','reversals',...args],{encoding:'utf8'}))
  const before=summarize('--blind','pending')
  assert.equal(before.primary.complete_pairs,0)
  for(const group of Object.values(before.groups)){
   assert.equal(group.correct_steps,6)
   assert.equal(group.awaiting_review,1)
  }
  for(const file of fs.readdirSync('pending')){
   const page=await browser.newPage()
   await page.goto(pathToFileURL('pending/'+file).href)
   assert.doesNotMatch(await page.locator('#data').textContent(),/common_bound|correct_steps|"route"|"mode"/)
   for(let i=0;i<6;i++){
    for(const option of await page.locator('input[value="No"]').all())await option.check()
    await page.locator('#note').fill('Synthetic placeholder gives no reasoning.')
    await page.locator('#next').click()
   }
   const download=page.waitForEvent('download')
   await page.locator('#download').click()
   await (await download).saveAs('rehearsal/reviews/'+file+'.json')
   await page.close()
  }
  const after=summarize()
  assert.equal(after.primary.complete_pairs,1)
  for(const group of Object.values(after.groups))assert.deepEqual(group.primary_histogram,{'0':1})
  console.log('Both synthetic reviews returned. Correct selections alone earned zero full explanations.')
 }finally{await browser.close()}
}
test().catch(error=>{console.error(error);process.exitCode=1})
