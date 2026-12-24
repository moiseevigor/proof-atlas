// Exercise offline study pages with synthetic responses. No human outcome is inferred.
const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const {pathToFileURL}=require('node:url')
const path=require('node:path')
const fs=require('node:fs')
const {execFileSync}=require('node:child_process')

async function test(browser,folder,mode){
  const page=await browser.newPage({viewport:{width:1250,height:850},offline:true})
  const errors=[]
  page.setDefaultTimeout(5000)
  page.on('pageerror',err=>errors.push(err.message))
  page.on('request',req=>{if(req.url().startsWith('http'))errors.push(req.url())})
  const file=path.resolve(folder+'-'+mode+'.html')
  await page.goto(pathToFileURL(file).href)
  assert.deepEqual(errors,[])
  assert.equal(await page.locator('#terms h3').count(),mode==='article'?0:folder==='expansion'?3:folder==='mendel'?2:1)
  if(!['article','lean'].includes(mode)){
    const controls=page.locator('#terms section').last()
    await controls.locator('button[data-route]').first().click()
    await controls.locator('mark').waitFor()
    await controls.locator('.diagram button[data-route="value"]').first().click()
    assert.equal(await controls.locator('mark').count(),0)
    await controls.locator('.diagram .branch button').nth(1).click()
    await controls.locator('.diagram .active').waitFor()
  }
  if(folder==='replay'){
    assert.equal(await page.textContent('#condition'),'Article, Lean and geometry')
    const passages=page.locator('#passages button')
    assert.equal(await passages.count(),7)
    assert.match(await passages.nth(5).textContent(),/Compiled object re-exported/)
    assert.match(await passages.nth(6).textContent(),/Source recompiled/)
    assert.equal((await passages.nth(5).textContent()).includes('were not checked'),mode==='scope')
    assert.equal((await passages.nth(6).textContent()).includes('axiom reports'),mode==='scope')
  }
  if(folder==='transfer'){
    const notes=page.locator('[data-note]')
    assert.equal(await notes.count(),5)
    assert.equal(await page.getByText(/^Editorial reading/).count(),mode==='guided'?5:0)
    for(const button of await notes.all()){
      await button.focus()
      await button.press('Enter')
      assert.equal(await page.locator('.diagram .active').getAttribute('data-route'),await button.getAttribute('data-note'))
      assert.equal('Inspect '+await page.locator('mark:focus').textContent()+' →',await button.textContent())
      await page.getByText('Return to manuscript lines',{exact:true}).click()
      assert.ok(await button.evaluate(el=>document.activeElement===el))
    }
  }
  if(folder==='weights'){
    assert.equal(await page.textContent('#condition'),'Article, Lean and geometry')
    assert.equal(await page.locator('table.study_matrix button').count(),24)
    const buttons=page.locator('button[data-weight-route]')
    assert.equal(await buttons.count(),mode==='worked'?12:0)
    for(const [i,button] of (await buttons.all()).entries()){
      if(i%2===0)await button.locator('xpath=../..').locator('summary').click()
      await button.focus()
      await button.press('Enter')
      const mark=await page.locator('mark:focus').textContent()
      assert(mark.startsWith('(step '+Math.floor(i/2)+' '+i%2+' '))
      assert.equal(await page.locator('.diagram .active').getAttribute('data-route'),await button.getAttribute('data-weight-route'))
      await page.getByText('Return to table',{exact:true}).click()
      assert.ok(await button.evaluate(el=>document.activeElement===el))
    }
  }
  if(folder==='sensitivity'){
    const table=page.locator('table.study_matrix')
    assert.deepEqual(await table.locator('td').allTextContents(),['0–67','Never','68–108','0–108','Never','Never','0–66','Never','67–108'])
    assert.equal(await table.locator('button').count(),mode==='linked'?9:0)
    if(mode==='linked'){
      const cells=table.locator('button')
      for(let i=0;i<9;i++){
        const cell=cells.nth(i)
        await cell.focus()
        await cell.press('Enter')
        const term=['within','pooled','weighted'][Math.floor(i/3)]
        const condition=['n ≤ 67','False','68 ≤ n','True','False','False','n ≤ 66','False','67 ≤ n'][i]
        const span='('+term+'A '+['<','=','>'][i%3]+' '+term+'B ↔ '+condition+')'
        assert.equal(await page.locator('mark:focus').textContent(),span)
        const route=await page.locator('#terms button[aria-pressed=true]').first().getAttribute('data-route')
        assert.equal(await page.locator('.diagram .active').getAttribute('data-route'),route)
        await page.getByText('Return to table',{exact:true}).click()
        assert.ok(await cell.evaluate(el=>document.activeElement===el))
      }
    }
  }
  if(folder==='expansion' && mode==='geometry'){
    const sections=page.locator('#terms section')
    for(const section of await sections.all()){
      const buttons=section.locator('button[data-route]').filter({hasText:/≤ x|^-x0/})
      assert.equal(await buttons.count(),3)
      for(const button of await buttons.all()){
        await button.click()
        const route=await button.getAttribute('data-route')
        assert.equal(await section.locator('mark').textContent(),await button.textContent())
        assert.equal(await section.locator('.diagram .active').getAttribute('data-route'),route)
      }
    }
    const universal=sections.first()
    assert.equal(await universal.locator('[data-kind=not]').count(),0)
    const witness=sections.nth(1)
    assert.equal(await witness.locator('[data-kind=exists]').count(),2)
    const negation=witness.locator('[data-kind=not]')
    const parent=await negation.getAttribute('data-route')
    assert.equal(await witness.locator('.diagram .active').getAttribute('data-route'),parent+'/arg')
    await negation.click()
    assert.equal(await witness.locator('.diagram .active:focus').getAttribute('data-route'),parent)
    assert.equal(await witness.locator('mark').count(),0)
    await witness.locator('button').filter({hasText:/^-x0/}).first().click()
    assert.equal(await witness.locator('mark').textContent(),'-x0 + x1 > 41/10')
  }
  if(process.env.STUDY_PREVIEW && folder==='mendel' && mode==='geometry'){
    await page.evaluate(()=>window.scrollTo(0,0))
    await page.screenshot({path:'preview.png'})
  }
  await page.setViewportSize({width:320,height:780})
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
  await page.locator('input[value=unsure]').check()
  await page.fill('#reason','Synthetic response')
  if(folder==='transfer')await page.fill('#quantity','0,23')
  if(folder==='weights')await page.fill('#quantity','20,60')
  if(folder==='sensitivity')await page.fill('#quantity','67')
  if(folder==='drift'){
    await page.fill('#quantity','1e-1')
    await page.click('#next')
    assert.ok(await page.locator('#quantity').evaluate(el=>!el.validity.valid))
    await page.fill('#quantity','0,60')
  }
  await page.click('#next')
  assert.match(await page.textContent('#status'),/Select a passage/)
  await page.locator('#passages button').first().click()
  await page.click('#next')
  await page.click('#back')
  assert.equal(await page.inputValue('#reason'),'Synthetic response')
  if(folder==='drift')assert.equal(await page.inputValue('#quantity'),'0,60')
  assert.equal(await page.locator('input:checked').inputValue(),'unsure')
  assert.equal(await page.locator('#passages button').first().getAttribute('aria-pressed'),'true')
  await page.click('#next')
  for(const verdict of ['supported','unsupported','unsure']){
    await page.locator('#passages button').nth(folder==='replay'?{supported:6,unsupported:3,unsure:2}[verdict]:1).click()
    await page.locator('input[value='+verdict+']').check()
    if(folder==='weights' && verdict!=='unsure')await page.fill('#quantity',verdict==='supported'?'45.95':'?')
    if(folder==='sensitivity')await page.fill('#quantity',({supported:'22',unsupported:'109',unsure:'?'})[verdict])
    if(folder==='transfer')await page.fill('#quantity',({supported:'-0.05',unsupported:'0.20',unsure:'?'})[verdict])
    if(folder==='drift')await page.fill('#quantity',({supported:'20.8',unsupported:'0.20',unsure:'?'})[verdict])
    await page.fill('#reason','Synthetic response '+verdict)
    await page.click('#next')
  }
  const download=page.waitForEvent('download')
  await page.click('#download')
  const response=file+'.json'
  await (await download).saveAs(response)
  const report=JSON.parse(execFileSync('proof-atlas',['score',folder,response,'--plan',folder]))
  assert.equal(report.mode,mode)
  if(folder==='replay'){
    assert.deepEqual(report.results.map(x=>x.correct),[false,true,true,false])
    assert.deepEqual(report.results.map(x=>x.localized),[false,true,true,true])
  }
  if(folder==='weights'){
    assert.deepEqual(report.results.map(x=>x.quantity?.correct),[true,false,null,undefined])
    assert.deepEqual(report.results.map(x=>x.correct),[false,true,true,false])
  }
  if(folder==='transfer'){
    assert.deepEqual(report.results.map(x=>x.quantity.correct),[true,true,false,null])
    assert.deepEqual(report.results.map(x=>x.correct),[false,false,true,false])
    assert.deepEqual(report.results.map(x=>x.false_acceptance),[null,true,false,null])
  }
  if(folder==='sensitivity')assert.deepEqual(report.results.map(x=>x.quantity.correct),[true,false,true,null])
  if(folder==='drift'){
    assert.deepEqual(report.results.map(x=>x.quantity.correct),[true,true,false,null])
    assert.deepEqual(report.results.map(x=>x.correct),[false,true,true,false])
  }
  assert.deepEqual(report.results.map(x=>x.explanation_credit),[null,null,null,null])
  if(!['article','lean'].includes(mode)){
    const reviewPage=file+'.review.html'
    const args=['score',folder,response,'--plan',folder]
    execFileSync('proof-atlas',[...args,'--blind',reviewPage])
    await page.goto(pathToFileURL(reviewPage).href)
    const sheet=JSON.parse(await page.textContent('#data'))
    assert.equal(sheet.mode,undefined)
    assert.equal(sheet.items[0].verdict,undefined)
    if(folder==='drift'){
      assert.match(sheet.items[0].explanation,/0,60/)
      assert.equal(sheet.items[0].quantity,undefined)
    }
    for(let i=0;i<4;i++){
      for(const field of ['reasoning','assumption','scope','condition_disclosed']){
        await page.locator('input[name='+field+'][value=No]').check()
      }
      await page.fill('textarea','Synthetic note')
      await page.click('#next')
    }
    const reviewDownload=page.waitForEvent('download')
    await page.click('#download')
    const reviewFile=file+'.review.json'
    await (await reviewDownload).saveAs(reviewFile)
    const scored=JSON.parse(execFileSync('proof-atlas',[...args,'--review',reviewFile]))
    assert.deepEqual(scored.results.map(x=>x.explanation_credit.scope),[false,false,false,false])
  }
  assert.deepEqual(errors,[])
  await page.close()
  console.log(folder,mode,'offline response and scoring passed')
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{
  for(const mode of ['located','guided'])await test(browser,'transfer',mode)
  for(const mode of ['linked','worked'])await test(browser,'weights',mode)
  for(const mode of ['labels','scope'])await test(browser,'replay',mode)
  for(const mode of ['article','lean','geometry','linked'])await test(browser,'sensitivity',mode)
  for(const folder of ['mendel','temperature','expansion','drift'])for(const mode of ['article','lean','geometry'])await test(browser,folder,mode)
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
