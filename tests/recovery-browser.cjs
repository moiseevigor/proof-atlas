// Run beside cases/<example> folders created by redraft.
const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const fs=require('node:fs')
const {pathToFileURL}=require('node:url')
async function run(browser){
 const page=await browser.newPage({viewport:{width:390,height:844}})
 page.setDefaultTimeout(5000)
 const errors=[]
 page.on('pageerror',err=>errors.push(err.message))
 page.on('request',req=>{if(/^https?:/.test(req.url()))errors.push(req.url())})
 const save=async file=>{
  const download=page.waitForEvent('download')
  await page.locator('#save').click()
  await (await download).saveAs(file)
  return JSON.parse(fs.readFileSync(file))
 }
 for(const name of fs.readdirSync('cases').sort()){
  const folder='cases/'+name+'/'
  const plan=JSON.parse(fs.readFileSync(folder+'plan.json'))
  await page.goto(pathToFileURL(folder+'editor.html').href)
  assert.deepEqual(errors,[])
  assert.equal(await page.locator('#cards > details').count(),plan.statements.length)
  assert.equal(await page.locator('#start').inputValue(),String(plan.start??''))
  assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),name)
  assert.deepEqual(await save(folder+'saved.json'),plan)
  if(name==='admissions-linked'){
   const rates=page.locator('#entry-rates')
   assert.equal(await rates.getByLabel('Heading').getAttribute('readonly'),'')
   assert.match(await rates.locator('[data-analysis]').textContent(),/RecordRates2.lean/)
   assert.equal(await rates.getByLabel('Your reading').count(),0)
   await page.locator('#start').selectOption('3')
   const text='The common mix changes the comparison. The table cannot identify causes.'
   await page.locator('#entry-limits').getByLabel('Your reading').fill(text)
   await page.getByLabel('Section title').last().fill('Which comparisons depend on the weights?')
   plan.groups[1][1]='Which comparisons depend on the weights?'
   plan.start=3
   plan.statements[3].text=text
   assert.deepEqual(await save(folder+'edited.json'),plan)
  }
  if(name==='allocations'){
   const c=page.locator('#entry-population')
   await c.locator('[data-ref="counts"] input').click()
   assert.match(await page.locator('#status').textContent(),/supplies the calculation/)
   assert.deepEqual(await save(folder+'protected.json'),plan)
  }
  console.log(name,'plan matched')
 }
 assert.deepEqual(errors,[])
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{await run(browser)}finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
