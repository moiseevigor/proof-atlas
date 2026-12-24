// Run beside sensor.html and mass.html, followed by the folder containing the two private demo sites.
const {chromium}=require('playwright')
const {execFileSync,spawnSync}=require('node:child_process')
const {pathToFileURL}=require('node:url')
const fs=require('node:fs')
const assert=require('node:assert/strict')
const read=file=>JSON.parse(fs.readFileSync(file,'utf8'))
async function test(browser,name){
  const key=process.argv[2]+'/'+name+'-demo/comparison.json'
  const rows=read(key).definitions.cases
  const page=await browser.newPage({viewport:{width:320,height:780}})
  const errors=[]
  page.setDefaultTimeout(4500)
  page.on('pageerror',error=>errors.push(error.message))
  page.on('request',req=>{if(/^https?:/.test(req.url()))errors.push(req.url())})
  const next=()=>page.locator('#next').click()
  async function fits(){
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth+1))
  }
  async function download(file){
    const waiting=page.waitForEvent('download')
    await page.locator('#download').click()
    await (await waiting).saveAs(file)
  }
  const response=name+'-synthetic.json'
  const blind=name+'-blind.html'
  const review=name+'-judge.json'
  const score=(...args)=>execFileSync('proof-atlas',['score-cases',key,response,...args],{encoding:'utf8'})
  await page.goto(pathToFileURL(name+'.html').href)
  const data=JSON.parse(await page.locator('#data').textContent())
  assert.doesNotMatch(JSON.stringify(data),/"(holds|expected|changed|axioms|rubric)":/)
  for(const phase of ['initial','revised']){
    for(const [i,row] of rows.entries()){
      await fits()
      const initial=phase==='initial'
      assert.equal(await page.locator('pre').count(),initial?2:4)
      assert.equal(await page.locator('input:checked').count(),0)
      for(const [j,side] of ['before','after'].entries()){
        const decision=initial?'unsure':row[side].holds?'yes':'no'
        await page.locator('input[name=side'+j+'][value='+decision+']').check()
      }
      if(!initial)assert.ok((await page.locator('#evidence').innerText()).includes(row.before.test))
      if(i===0){
          await next()
          assert.match(await page.locator('#status').innerText(),/Explain/)
          assert.ok(await page.locator('#back').isDisabled())
        }
      await page.locator('#reason').fill('Synthetic <script> control '+phase+i)
      await next()
      if(initial&&i===0){
        await page.locator('#back').click()
        assert.equal(await page.locator(':checked').count(),2)
        await next()
      }
    }
  }
  await download(response)
  const result=JSON.parse(score())
  assert.equal(result.counts.gained,rows.length)
  assert.equal(result.counts.initial_unsure,2*rows.length)
  assert.ok(result.results.every(x=>x.explanation_credit===null))
  score('--blind',blind)
  await page.goto(pathToFileURL(blind).href)
  const sheet=JSON.parse(await page.locator('#data').textContent())
  assert.doesNotMatch(JSON.stringify(sheet),/"(initial|revised|expected|counts)":/)
  assert.equal(sheet.items.length,rows.length*2)
  for(const [i] of sheet.items.entries()){
    await fits()
    for(const field of ['reasoning','assumption','scope','condition_disclosed']){
      await page.locator('input[name='+field+'][value=No]').check()
    }
    await page.locator('#note').fill('No reasoning in synthetic text '+i)
    await next()
  }
  await download(review)
  const graded=JSON.parse(score('--review',review))
  assert.ok(graded.results.every(x=>x.pair===(x.phase==='revised')&&!x.explanation_credit.reasoning))
  const changed=read(response)
  changed.answers[0].initial[0]='yes'
  fs.writeFileSync(name+'-changed.json',JSON.stringify(changed))
  assert.equal(spawnSync('proof-atlas',['score-cases',key,name+'-changed.json','--review',review]).status,2)
  assert.deepEqual(errors,[])
  await page.close()
  console.log(name,rows.length,'synthetic pairs checked')
}
async function run(){
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const name of ['sensor','mass'])await test(browser,name)}finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
