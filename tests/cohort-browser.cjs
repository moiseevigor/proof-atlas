// All participants and reviewers are synthetic. Run in an empty scratch directory.
const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const {pathToFileURL}=require('node:url')
const fs=require('node:fs')
const {execFileSync,spawn}=require('node:child_process')
const {once}=require('node:events')
const plan=process.argv[2]||'transfer'
const gauges=plan==='gauges'
const habitats=plan==='habitats'
const overlap=plan==='overlap'
const menu=plan==='menu'
const windows=plan==='windows'
const ceilings=plan==='ceilings'
const rounding=plan==='rounding'
const separate=rounding||ceilings||windows||menu||overlap||habitats||gauges||plan==='tanks'
async function reading(browser,mode){
  const server=spawn('python3',['-u','-m','http.server','0','--bind','127.0.0.1','--directory','pilot/reading/'+mode],{stdio:['ignore','pipe','ignore']})
  const page=await browser.newPage()
  try{
    const [line]=await once(server.stdout,'data')
    const url='http://127.0.0.1:'+String(line).match(/port (\d+)/)[1]+'/'
    if(rounding){
      await page.goto(url+'#book=0&claim=4&mode=article')
      const box=page.locator('[data-rounding=ready]')
      await box.waitFor()
      const fixed=mode==='reference'
      const slider=box.locator('input')
      assert.equal(await slider.isDisabled(),fixed)
      assert.equal(await box.locator('button:disabled').count(),fixed?3:0)
      const content=[]
      for(let index=0;index<4;index++){
        await box.locator('select').selectOption({index})
        content.push([await box.innerText(),await box.locator('a').getAttribute('href')])
      }
      if(reading.content)assert.deepEqual(content,reading.content)
      reading.content=content
      if(!fixed){
        await slider.press('ArrowLeft')
        assert.equal(await slider.inputValue(),'49')
      }
      const route=content[3][1].split('&route=')[1]
      await box.locator('a').click()
      await page.locator('#finder .termTree button.active[data-route="'+route+'"]').waitFor()
      return
    }
    if(ceilings){
      const base='pilot/reading/'+mode+'/'
      const config=JSON.parse(fs.readFileSync(base+'atlas.config.json'))
      const ev=config.chainEvidence
      const entry=JSON.parse(ev.guide).entries[0]
      const row=JSON.parse(ev.report).witnesses[entry.witness]
      const book=JSON.parse(fs.readFileSync(base+'books.json'))[row.book]
      const index=Object.keys(book.claims[row.origin].cites).indexOf(String(row.middle))
      await page.goto(url+'#book='+row.book+'&claim='+row.origin+'&mode=article')
      await page.locator('#reader [data-evidence]').click()
      const modal=page.locator('#articleEvidence')
      await modal.locator('form').waitFor()
      if(index!==0){
        const old=await modal.locator('form').elementHandle()
        await modal.locator('select').first().selectOption(String(index))
        await old.waitForElementState('hidden')
      }
      await modal.locator('[data-continuations] > summary').click()
      const section=modal.locator('[data-chain-target="'+row.target+'"]')
      await section.locator(':scope > summary').click()
      const block=section.locator('[data-path-guide=matched]')
      await block.waitFor()
      assert.equal(await block.locator('pre').last().textContent(),entry.result)
      assert.equal(await block.locator('summary').count(),Number(mode==='walkthrough'))
      if(mode==='walkthrough'){
        await block.locator('summary').click()
        assert.equal(await block.locator('p').last().textContent(),entry.limit)
      }else assert.ok(!('answer' in entry)&&!('limit' in entry))
      await block.locator('button').click()
      assert.ok(await section.locator('.branch button.active:focus').isVisible())
      return
    }
    if(windows){
      await page.goto(url+'#book=0&claim=3&mode=article')
      const box=page.locator('#reader [data-input-grid]')
      const log=box.locator('[data-log]')
      const chart=log.locator('[data-windows]')
      for(const el of [box,log,chart])await el.locator(':scope > summary').click()
      const marker=chart.locator('[data-window-row] > span:last-child > span')
      assert.equal(await marker.count(),10)
      assert.equal(await marker.first().isVisible(),mode==='walkthrough')
      assert.equal(await chart.locator('[data-window-claim]').count(),6)
      assert.equal(await chart.getByRole('checkbox').count(),3)
      assert.match(await chart.innerText(),/Only offset 0 fits.*No fit/s)
      await chart.getByRole('checkbox').nth(0).uncheck()
      assert.match(await chart.innerText(),/from 0 to 1 fits.*Only offset 2 fits/s)
      const content=await chart.innerText()
      if(reading.content)assert.equal(content,reading.content)
      reading.content=content
      return
    }
    if(menu){
      await page.goto(url+'#book=0&claim=1&mode=article')
      const box=page.locator('#reader [data-input-grid]')
      await box.locator(':scope > summary').click()
      await box.locator('select').last().selectOption({index:4})
      const part=box.locator('[data-partial]')
      await part.locator(':scope > summary').click()
      await part.locator('fieldset').first().locator('input').last().check()
      await part.locator('fieldset').last().locator('input').last().check()
      assert.match(await part.textContent(),/7 combinations match/)
      const extra=part.locator('[data-probe]')
      assert.equal(await extra.count(),Number(mode==='walkthrough'))
      if(mode==='walkthrough'){
        await extra.locator('summary').click()
        assert.match(await extra.textContent(),/AtlasProbe0/)
      }else assert(!fs.readFileSync('pilot/reading/reference/atlas.config.json','utf8').includes('AtlasProbe'))
      await part.locator('fieldset').last().locator('input').first().check()
      assert.equal(await extra.count(),0)
      return
    }
    if(overlap){
      await page.goto(url+'#book=0&claim=2&mode=article')
      const box=page.locator('[data-paired]')
      await box.locator('table').waitFor()
      assert.match(await box.textContent(),/With 86 replacements/)
      assert.equal(await box.locator('a').count(),5)
      const input=box.getByLabel('Exact replacements')
      assert.equal(await input.inputValue(),'87')
      assert.equal(await box.locator('select').inputValue(),'joint')
      assert.match(await box.textContent(),/0 gained, 0 lost/)
      if(mode==='reference')assert.equal(await box.locator(':enabled').count(),0)
      else{
        await input.fill('88')
        await box.getByLabel('Gains',{exact:true}).fill('1')
        assert.match(await box.textContent(),/1 gained, 0 lost/)
      }
      await box.locator('a').last().click()
      await page.locator('#finder .termTree button.active').first().waitFor()
      return
    }
    if(habitats){
      const worked=mode==='walkthrough'
      await page.goto(url+'#book=0&claim='+(worked?4:1)+'&mode=article')
      await page.locator('#reader [data-trace]').first().waitFor({state:'attached'})
      const terms=await page.evaluate(async()=>await (await fetch('atlas.json')).json())
      assert.equal(terms.length,worked?4:3)
      if(worked){
        assert.match(await page.locator('#reader').textContent(),/Woodland · Site B from 1\/10 to 2\/10/)
        await page.locator('#reader summary').filter({hasText:'How the argument maps'}).click()
        const link=page.locator('#reader [data-trace]').first()
        const route=await link.getAttribute('data-trace')
        await link.click()
        await page.locator('#finder .termTree button.active[data-route="'+route+'"]').waitFor()
      }else assert(!JSON.stringify(terms).includes('separateReadings'))
      return
    }
    if(gauges){
      await page.goto(url+'#book=0&claim=4&mode=article')
      await page.locator('#reader [data-evidence]').waitFor()
      const note=page.locator('[data-application]')
      if(mode==='walkthrough'){
        await note.locator(':scope > summary').click()
        await note.getByText('Compare the hypothesis in Lean').click()
        assert.equal(await note.locator('code').nth(1).textContent(),'0 ≤ 3 / 25')
      }else{
        assert(!JSON.stringify(await page.evaluate(async()=>await (await fetch('atlas.config.json')).json())).includes('Why does the proof use'))
      }
      await page.locator('#reader [data-evidence]').click()
      const modal=page.locator('#articleEvidence')
      await modal.locator('form').waitFor()
      const menu=modal.locator('select').first()
      const option=menu.locator('option').filter({hasText:'Reporting a loss'}).first()
      await menu.selectOption(await option.getAttribute('value'))
      await modal.locator('[data-references=direct]').getByText(/Check archived occurrences/).click()
      const inputs=modal.locator('[data-applied-hypotheses]')
      await inputs.locator(':scope > summary').click()
      await inputs.getByText('hd · 0 ≤ 3 / 25',{exact:true}).waitFor()
      assert.equal(await note.count(),Number(mode==='walkthrough'))
      return
    }
    await page.goto(url+'#book=0&claim=4&id=4&mode=lean&view=tree')
    await page.locator('#proof [data-helper-route="value/body/arg/value"]').waitFor({state:'attached'})
    const step=page.locator('[data-worked-step]')
    if(mode==='walkthrough'){
      await step.locator(':scope > summary').click()
      await step.getByText(/Inspect Lean evidence/).click()
      assert.equal(await step.locator('[data-worked-route]').count(),1)
    }else{
      assert.equal(await step.count(),0)
      assert(!JSON.stringify(await page.evaluate(async()=>await (await fetch('atlas.config.json')).json())).includes('Why does the loss interval'))
    }
  }finally{await page.close();server.kill()}
}
const atlas=(...args)=>execFileSync('proof-atlas',args,{encoding:'utf8'})
const collect=(...args)=>JSON.parse(atlas('cohort','article','pilot','--plan',plan,...args))

async function run(browser){
  if(!ceilings)atlas('init','article','--example',rounding?'nearest':windows?'touching':menu?'tags':overlap?'overlap':habitats?'order':gauges?'weighing-applied':separate?'weighing-guided':'transfer')
  if(!ceilings||!fs.existsSync('pilot'))atlas('assign','article','pilot','--plan',plan,'--pairs','1','--modes',...(separate?['reference','walkthrough']:['located','guided']))
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.setDefaultTimeout(5000)
  page.on('pageerror',err=>errors.push(err.message))
  page.on('request',req=>{if(req.url().startsWith('http'))errors.push(req.url())})
  const save=async path=>{
    const ready=page.waitForEvent('download')
    await page.click('#download')
    await (await ready).saveAs(path)
  }
  for(const name of ['0001','0002']){
    if(separate){
      const row=JSON.parse(fs.readFileSync('pilot/allocation.json')).assignments.find(r=>r.page===name+'.html')
      await reading(browser,row.mode)
    }
    await page.goto(pathToFileURL('pilot/pages/'+name+'.html').href)
    if(separate){
      const data=JSON.parse(await page.textContent('#data'))
      assert.equal(data.mode,'assessment')
      assert.deepEqual(data.formal,[])
      assert.equal(await page.textContent('#condition'),'New cases · Reader closed')
    }
    const values=rounding?['2.5','-3.2','1.23','6.12']:ceilings?['14','11','14','12']:windows?['1','0','2','3']:menu?['5','6','4','7']:overlap?['3','5','2','1']:habitats?['3','4','2','1']:gauges?['0.03','0.15','0.05','0.15']:separate?['0.29','-0.04','0.20','-0.08']:['0.23','-0.05','0.19','0.35']
    for(const [i,quantity] of values.entries()){
      if(rounding||ceilings||windows||menu||overlap||gauges){
        const citations=rounding?[[2,7],[1,4],[3,6],[0,5]][i]:ceilings?[[2,7],[6,11],[0,8],[1,4]][i]:windows?[[3,10],[5,8],[0,9],[4,11]][i]:menu||overlap?[[0,5],[1,7],[2,4],[3,6]][i]:[[5],[2,4],[1],[0,6]][i]
        for(const j of citations)await page.locator('#passages button').nth(j).click()
        assert.equal(await page.locator('#passages [aria-pressed=true]').count(),citations.length)
      }else await page.locator('#passages button').nth((habitats?[1,2,4,6]:separate?[2,0,3,1]:[3,4,1,3])[i]).click()
      await page.locator('input[value='+([0,3].includes(i)?'supported':'unsupported')+']').check()
      await page.fill('#quantity',quantity)
      await page.fill('#reason','Identical synthetic explanation')
      await page.click('#next')
    }
    await save('pilot/responses/'+name+'.json')
  }
  const pending=collect('--blind','sheets')
  assert.deepEqual(pending.primary.all_assigned_mean_bounds,[-4,4])
  assert.equal(pending.primary.complete_pairs,0)
  const sheets=fs.readdirSync('sheets')
  assert.equal(sheets.length,2)
  for(const [i,sheet] of sheets.entries()){
    await page.goto(pathToFileURL('sheets/'+sheet).href)
    const data=JSON.parse(await page.textContent('#data'))
    assert.deepEqual(Object.keys(data).sort(),['items','sheet'])
    assert.equal(sheet,data.sheet+'.html')
    for(let j=0;j<4;j++){
      for(const field of ['reasoning','assumption','scope','condition_disclosed']){
        const yes=field!=='condition_disclosed' && (field!=='reasoning'||j!==0)
        await page.locator('input[name='+field+'][value='+(yes?'Yes':'No')+']').check()
      }
      await page.fill('textarea','Synthetic note')
      await page.click('#next')
    }
    await save('pilot/reviews/'+i+'.json')
  }
  const result=collect()
  assert.equal(result.primary.complete_pairs,1)
  assert.deepEqual(result.primary.all_assigned_mean_bounds,[0,0])
  for(const group of Object.values(result.groups)){
    assert.equal(group.correct_verdict,4)
    assert.equal(group.correct_quantity,4)
    assert.equal(group.localized,4)
    assert.deepEqual(group.primary_histogram,{'3':1})
  }
  assert.deepEqual(errors,[])
  console.log('Offline paired study passed with identical synthetic responses and distinct review sheets')
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{await run(browser)}finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
