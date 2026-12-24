// Pass the comparison site built from the classroom original and revision.
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const fs=require('node:fs')
const assert=require('node:assert/strict')
const dir=process.argv[2]
const read=file=>JSON.parse(fs.readFileSync(dir+'/'+file))
async function run(){
 const server=spawn('python',['-u','-m','http.server','0','--bind','127.0.0.1','--directory',dir],
   {stdio:['ignore','pipe','inherit']})
 let browser
 try{
  const [line]=await once(server.stdout,'data')
  const url=line.toString().match(/http:\/\/127\.0\.0\.1:\d+\//)[0]
  browser=await chromium.launch({channel:'chrome'})
  const page=await browser.newPage({viewport:{width:360,height:800}})
  page.setDefaultTimeout(7500)
  const errors=[]
  page.on('pageerror',e=>errors.push(e.message))
  await page.goto(url)
  const report=read('comparison.json')
  assert.ok(report.counts_equal)
  assert.deepEqual(report.records.map(x=>x.report),[12,16])
  assert.deepEqual(report.pairs.map(x=>[x.left,x.right]),[[11,12],[11,16],[12,14],[14,16]])
  assert.equal(await page.textContent('h1'),'Same counts, different report pairs')
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
  const links=page.locator('table a')
  assert.equal(await links.count(),28)
  await page.setViewportSize({width:1440,height:940})
  for(const [j,side] of ['before','after'].entries()){
   const plan=read(side+'/annotations.json')
   const rows=plan.statements[1].table.rows
   const map=new Map(rows.map(row=>[row[0],row]))
   const expected=[]
   for(const {left,right} of report.pairs){
    const flags=map.get(left).slice(1).map((v,i)=>v===map.get(right)[i+1])
    expected.push('('+left+', '+right+', ['+flags.join(', ')+'])')
   }
   for(const {report:id} of report.records)expected.push('('+map.get(id).join(', ')+')')
   expected.push(...plan.statements[2].alignment.filter(x=>x.cell).map(x=>x.lean))
   for(const [i,span] of expected.entries()){
    const link=links.nth(2*i+j)
    const target=new URL(await link.getAttribute('href'),url)
    assert.equal(target.pathname,'/'+side+'/')
    await link.click()
    const route=new URLSearchParams(target.hash.slice(1)).get('route')
    await page.locator('#finder .termTree button.active[data-route="'+route+'"]').waitFor()
    assert.equal(await page.locator('#finder .logicalContext code').textContent(),span)
    await page.goBack()
    await page.locator('article h1').waitFor()
   }
  }
  if(report.comparison){
    const checks=page.locator('section nav a')
    const transcription=report.comparison.transcription
    assert.equal(await checks.count(),transcription?10:8)
    for(const [i,check] of report.comparison.checks.entries()){
      await checks.nth(i).click()
      await page.locator('#finder .termTree button.active[data-route="'+check.route+'"]').waitFor()
      assert.equal(await page.locator('#finder .logicalContext code').textContent(),check.span)
      await page.goBack()
      await page.locator('article h1').waitFor()
    }
    if(transcription){
      const seen=new Set()
      for(const [j,side] of ['before','after'].entries()){
        const lines=fs.readFileSync(dir+'/'+side+'/original/'+report[side].file,'utf8').split(/\r?\n/)
        const details=page.locator('article > details').nth(j)
        for(const [i,row] of transcription[side].entries()){
          if(!await details.evaluate(el=>el.open))await details.locator('summary').click()
          assert.equal(lines[row.line-1],row.text)
          assert.equal(await details.locator('code').nth(i).textContent(),row.text)
          await details.locator('a').nth(i).click()
          const target=page.locator('#finder .termTree button.active[data-route="'+row.route+'"]')
          await target.waitFor()
          assert.equal(await target.locator('b').textContent(),row.text)
          seen.add(row.route)
          await page.goBack()
          await page.locator('article h1').waitFor()
        }
      }
      assert.equal(seen.size,12)
      console.log('Twelve source lines verified at distinct string positions')
    }
    console.log(report.comparison.checks.length,'cross-edition expressions verified')
  }
  assert.deepEqual(errors,[])
  console.log('Both editions verified on 28 links')
 }finally{
  server.kill()
  await browser?.close()
 }
}
run().catch(err=>{console.error(err);process.exitCode=1})
