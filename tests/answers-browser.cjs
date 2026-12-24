// Run beside reader sites with attached counterexample reports.
const {chromium}=require('playwright')
const {spawn,execFileSync}=require('node:child_process')
const {once}=require('node:events')
const fs=require('node:fs')
const assert=require('node:assert/strict')
async function test(browser,dir){
 const read=name=>JSON.parse(fs.readFileSync(dir+'/'+name+'.json'))
 const report=JSON.parse(read('atlas.config').replayEvidence.report)
 const books=read('books')
 const server=spawn('python3',['-u','-c',`import sys
from functools import partial
from http.server import SimpleHTTPRequestHandler
from proof_atlas.cli import ReaderServer
server=ReaderServer(('127.0.0.1',0),partial(SimpleHTTPRequestHandler,directory=sys.argv[1]))
print('port',server.server_port)
server.serve_forever()`,dir],{stdio:['ignore','pipe','ignore']})
 const page=await browser.newPage()
 const errors=[]
 page.on('pageerror',err=>errors.push(err.message))
 page.setDefaultTimeout(15000)
 try{
  const [line]=await once(require('node:readline').createInterface({input:server.stdout}),'line')
  const url='http://127.0.0.1:'+String(line).match(/port (\d+)/)[1]+'/#'
  page.on('requestfailed',req=>console.log('request failed',req.url(),req.failure()))
  const grid=JSON.parse(read('atlas.config').replayEvidence.guide).grid
  const id=grid.index
  const find=b=>b.claims.concat(b.passages).findIndex(c=>c.ids.includes(id))
  const book=books.findIndex(b=>find(b)>=0)
  const claim=find(books[book])
  const hash=new URLSearchParams({book,claim,mode:'article'})
  await page.setViewportSize({width:375,height:840})
  await page.goto(url+hash)
  const panel=page.locator('#reader [data-input-grid]')
  await panel.locator(':scope > summary').click()
  const recorded=JSON.parse(read('atlas.config').replayEvidence.guide).recorded
  if(recorded){
   const log=panel.locator('[data-log]')
   await log.locator(':scope > summary').click()
   assert.equal(await log.locator('tbody tr').count(),3)
   if(recorded.csv===fs.readFileSync(__dirname+'/../examples/grids/touching.csv','utf8')){
    const diagram=log.locator('[data-windows]')
    await diagram.locator(':scope > summary').click()
    const boxes=diagram.getByRole('checkbox')
    const group=name=>diagram.locator('[data-windows-model='+name+']')
    const summary=name=>group(name).locator('p[aria-live]').textContent()
    assert.match(await summary('A'),/Only offset 0 fits.*Lower bound 0 from line 3.*Upper bound 0 from line 2/)
    assert.match(await summary('B'),/No fit.*by 2.*line 4.*line 2/)
    for(const width of [375,1024]){
     await page.setViewportSize({width,height:900})
     const bounds=async(name,row)=>group(name).locator('[data-window-row="'+row+'"] > span:last-child > span').boundingBox()
     const first=await bounds('A','Line 2')
     const second=await bounds('A','Line 3')
     const point=await bounds('A','Shared')
     assert.ok(first.width>0&&Math.abs(first.x+first.width-second.x)<1)
     assert.ok(Math.abs(point.x+point.width/2-second.x)<1)
     assert.ok(Math.abs((await bounds('B','Line 4')).width-first.width)<1)
     assert.ok(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
     if(process.env.WINDOW_PREVIEW){
      await page.setViewportSize({width,height:1800})
      await diagram.evaluate(el=>el.scrollIntoView({block:'center',behavior:'instant'}))
      await diagram.screenshot({path:'intervals-'+width+'.png'})
     }
    }
    await boxes.nth(0).uncheck()
    assert.match(await summary('A'),/from 0 to 1 fits/)
    assert.match(await summary('B'),/Only offset 2 fits/)
    await boxes.nth(0).check()
    await boxes.nth(2).uncheck()
    for(const name of ['A','B'])assert.match(await summary(name),/Only offset 0 fits/)
    assert.deepEqual(errors,[])
    console.log('Checked touching intervals at two widths and both minimum omissions')
    return
   }
   assert.equal(await log.locator('[data-locate]').count(),4)
   for(const button of await log.locator('[data-locate]').all()){
    const n=await button.getAttribute('data-locate')
    await button.click()
    assert.equal(await log.locator('[data-selected]').getAttribute('data-line'),n)
    assert.equal(await log.locator('[role=status]').textContent(),'Line '+n+' · '+recorded.csv.split('\n')[Number(n)-1])
   }
   if(recorded.sensitivity?.A.windows){
    const diagram=log.locator('[data-windows]')
    await diagram.locator(':scope > summary').click()
    const boxes=diagram.getByRole('checkbox')
    assert.equal(await boxes.count(),3)
    for(let mask=0;mask<8;mask++){
     for(let j=0;j<3;j++)await boxes.nth(j).setChecked(!!(mask&(1<<j)))
     for(const name of ['A','B']){
      const group=diagram.locator('[data-windows-model='+name+']')
      const msg=await group.locator('p[aria-live]').textContent()
      const v=name==='A'?-1:2
      if(!mask)assert.match(msg,/No evidence retained/)
      else if(mask===4)assert.ok(msg.includes('Only offset '+v+' fits.'))
      else if(mask<4)assert.match(msg,/Only offset 0 fits/)
      else assert.ok(msg.includes('No fit.')&&msg.includes('line 4')&&msg.includes(mask&1?'line 2':'line 3'))
      assert.equal(await group.locator('[data-inactive]').count(),3-mask.toString(2).split('1').length+1)
     }
    }
    await boxes.nth(0).uncheck()
    await diagram.getByText('Keep all lines').click()
    assert.equal(await diagram.locator('[data-inactive]').count(),0)
    for(const name of ['A','B']){
     const group=diagram.locator('[data-windows-model='+name+']')
     await group.locator('summary').click()
     for(const key of ['data','selected','possible']){
      const type=recorded.claims.find(x=>x.name===key+name).type
      assert.equal(await group.locator('[data-window-claim='+key+name+']').textContent(),type)
     }
    }
    assert.ok(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
    console.log('Checked all subsets for both diagrams and six Lean statements')
   }
   const ready=page.waitForEvent('download')
   if(recorded.sensitivity){
    for(const section of await log.locator('[data-sensitivity]').all()){
     await section.locator('summary').click()
     await section.getByText(/Preview without line 4/).click()
     assert.equal(await log.locator('[data-omitted]').getAttribute('data-line'),'4')
     assert.match(await log.locator(':scope > div > [aria-live=polite]').textContent(),/A fits at offsets 0 to 0 · B fits at offsets 0 to 0/)
     await log.getByText('Show all lines').click()
     assert.equal(await log.locator('[data-omitted]').count(),0)
    }
    assert.equal(await log.locator('[data-sensitivity]').count(),2)
   }
   await log.getByText('Download original CSV').click()
   await (await ready).saveAs('readings.csv')
   assert.equal(fs.readFileSync('readings.csv','utf8'),recorded.csv)
   await log.getByText('Inspect transcription and fit proofs').click()
   assert.match(await log.textContent(),/transcription.*decodeRun runCSV/s)
   assert.ok(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
   console.log('Checked original CSV and four conflict links')
  }
  const measurement=panel.locator('[data-measurement]')
  await measurement.locator(':scope > summary').click()
  const e=measurement.getByLabel('Maximum absolute error')
  const z=measurement.getByLabel('Hypothetical reading')
  const result=measurement.locator(':scope > [role=status]')
  await e.fill('1')
  await z.fill('202')
  assert.match(await result.textContent(),/No reading fits both.*202 fits only B/)
  await e.fill('2')
  assert.match(await result.textContent(),/Shared readings · 202 to 203.*202 fits both models/)
  await z.fill('207')
  assert.match(await result.textContent(),/207 fits neither/)
  await e.fill('-1')
  assert.match(await result.textContent(),/Enter whole numbers/)
  await e.fill('0')
  await measurement.locator('select').selectOption({index:0})
  assert.match(await result.textContent(),/204 fits both/)
  await measurement.locator('details > summary').first().click()
  assert.match(await measurement.textContent(),/observedOnly/)
  assert.ok(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  const count=await page.evaluate(async()=>{
    const {compatibleReadings}=await import('/article-evidence.js')
    let n=0
    for(let a=-4;a<=4;a++)for(let b=-4;b<=4;b++)for(let e=0;e<=5;e++){
      const values=v=>Array.from({length:2*e+1},(_,i)=>v+i-e)
      const left=values(a),right=values(b),both=left.filter(x=>right.includes(x))
      for(let z=-10;z<=10;z++){
        const r=compatibleReadings(a,b,e,z)
        if(r.separate!==!both.length||r.fitsA!==left.includes(z)||r.fitsB!==right.includes(z)||
          (both.length&&(r.low!==both[0]||r.high!==both.at(-1))))throw Error('Incorrect interval')
        n++
      }
    }
    return n
  })
  console.log(count,'reading combinations')
  const offset=measurement.locator('[data-offset]')
  await offset.locator('summary').click()
  const run=offset.locator('[role=status]')
  const saveDesign=async name=>{
   const ready=page.waitForEvent('download')
   await offset.getByText('Save measurement plan').click()
   await (await ready).saveAs(name+'.json')
  }
  assert.match(await run.textContent(),/together separate/)
  const labels=offset.locator('input[type=checkbox]')
  await labels.nth(1).uncheck()
  assert.match(await run.textContent(),/Labels 0 and 2 together/)
  await saveDesign('pair')
  await labels.first().uncheck()
  assert.match(await run.textContent(),/Both models can explain/)
  assert.match(await run.textContent(),/add label 0/)
  await saveDesign('extend')
  await offset.getByLabel('Maximum absolute offset').fill('1')
  assert.match(await run.textContent(),/Label 2 alone/)
  await saveDesign('single')
  await offset.getByLabel('Maximum separate error per reading').fill('1')
  await labels.first().check()
  assert.match(await run.textContent(),/No finite choice/)
  assert.equal(await run.locator('tbody tr').count(),2)
  assert.ok(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  await saveDesign('ambiguous')
  await offset.getByLabel('Maximum absolute offset').fill('-1')
  assert.ok(await offset.getByText('Save measurement plan').isDisabled())
  await offset.getByLabel('Maximum absolute offset').fill('1')
  const checked=await page.evaluate(async()=>{
    const {sharedOffset,designResult}=await import('/article-evidence.js')
    function possible(rows,c,e){
     for(let u=-c;u<=c;u++)for(let v=-c;v<=c;v++){
      if(rows.every(([,a,b])=>{
       for(let z=a+u-e;z<=a+u+e;z++)if(Math.abs(z-b-v)<=e)return true
       return false
      }))return true
     }
     return false
    }
    let count=0
    for(let d=-4;d<=4;d++)for(let f=-4;f<=4;f++)for(let g=-4;g<=4;g++)
    for(let c=0;c<=3;c++)for(let e=0;e<=3;e++){
     const rows=[[0,d+1,1],[1,f-2,-2],[2,g,0]]
     const first=[rows[0]]
     const result=designResult(rows,first,c,e)
     if(possible(first,c,e)){
      const cost=possible(rows,c,e)?null:rows.slice(1).some(r=>!possible([...first,r],c,e))?1:2
      if((result.add?.length??null)!==cost)throw Error('wrong extension size')
      if(result.add&&possible([...first,...result.add.map(i=>rows[i])],c,e))throw Error('bad recommendation')
     }else if(result.separate?.[0]!==0)throw Error('one label should suffice')
     const {separate,u,v,readings}=sharedOffset(rows,c,e)
     if(Boolean(separate)===possible(rows,c,e))throw Error('wrong result')
     if(separate){
      if(possible(separate.map(i=>rows[i]),c,e))throw Error('bad separator')
      if(separate.length>1&&rows.some(r=>!possible([r],c,e)))throw Error('unnecessary pair')
     }else{
      if(Math.abs(u)>c||Math.abs(v)>c||readings.length!==3)throw Error('bad offset')
      for(const [i,z] of readings)if(Math.abs(z-rows[i][1]-u)>e||Math.abs(z-rows[i][2]-v)>e)throw Error('bad example')
     }
     count++
    }
    return count
  })
  console.log(checked,'shared offset comparisons')
  const fit=measurement.locator('[data-run-fit]')
  await fit.locator(':scope > summary').click()
  const saveFit=fit.getByText('Save readings and fit')
  assert.ok(await saveFit.isDisabled())
  await fit.getByLabel('Reading at label 0').fill('204')
  for(const [name,value,e,models] of [['onlyB',201,0,'B'],['onlyA',204,0,'A'],['neither',203,0,''],['both',203,1,'AB']]){
   await fit.getByLabel('Reading at label 2').fill(String(value))
   await fit.getByLabel('Separate error limit for this run').fill(String(e))
   for(const model of ['A','B']){
    const card=fit.locator('[data-fit="'+model+'"]')
    assert.equal(await card.locator('strong').textContent(),'Model '+model+(models.includes(model)?' fits':' does not fit'))
    if(name==='neither')assert.match(await card.textContent(),/require incompatible offsets/)
   }
   const ready=page.waitForEvent('download')
   await saveFit.click()
   await (await ready).saveAs(name+'.json')
  }
  await fit.locator('[data-fit=A] summary').click()
  assert.match(await fit.locator('[data-fit=A]').textContent(),/203 − \(204\) = -1/)
  assert.ok(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  await fit.getByLabel('Reading at label 1').fill('202.5')
  assert.ok(await saveFit.isDisabled())
  const runs=await page.evaluate(async()=>{
    const {fitRun,runSensitivity,commonWindow}=await import('/article-evidence.js')
    let count=0
    for(let i=-4;i<=4;i++)for(let j=-4;j<=4;j++)for(let k=-4;k<=4;k++)
    for(let c=0;c<=3;c++)for(let e=0;e<=3;e++){
     const residuals=[i,j,k]
     const offsets=Array.from({length:2*c+1},(_,n)=>n-c)
     const windows=residuals.map((r,j)=>[j+2,r-e,r+e])
     for(let mask=0;mask<8;mask++){
      const excluded=new Set(windows.filter((_,j)=>!(mask&(1<<j))).map(w=>w[0]))
      const {lower,upper,left,right}=commonWindow(windows,c,excluded)
      const actual=offsets.filter(u=>lower<=u&&u<=upper)
      const expected=offsets.filter(u=>residuals.every((r,j)=>excluded.has(j+2)||Math.abs(r-u)<=e))
      if(!left||!right||String(actual)!==String(expected))throw Error('wrong interval')
     }
     const sets=offsets.map(offset=>({offset,lines:residuals.flatMap((r,n)=>Math.abs(r-offset)>e?[2+n]:[])}))
     const least=Math.min(...sets.map(x=>x.lines.length))
     const options=sets.filter((x,n)=>x.lines.length===least&&sets.findIndex(y=>String(y.lines)===String(x.lines))===n)
     const actual=runSensitivity(residuals,c,e)
     if(actual.minimum!==least||options.length!==actual.options.length||options.some(({offset,lines},n)=>
      actual.options[n].offset!==offset||String(actual.options[n].lines)!==String(lines)))throw Error('wrong omissions')
     const need=u=>Math.max(...residuals.map(x=>Math.abs(x-u)))
     const valid=offsets.filter(u=>need(u)<=e)
     const {minimum,interval,conflict}=fitRun(residuals,c,e)
     if(minimum!==Math.min(...offsets.map(need)))throw Error('wrong error limit')
     if(JSON.stringify(interval)!==JSON.stringify(valid.length?[valid[0],valid.at(-1)]:null))throw Error('bad offset range')
     if(!valid.length){
      if(offsets.some(u=>conflict.every(t=>Math.abs(residuals[t]-u)<=e)))throw Error('bad conflict')
      if(conflict.length===2&&residuals.some(x=>offsets.every(u=>Math.abs(x-u)>e)))throw Error('unnecessary pair')
     }
     count++
    }
    return count
  })
  console.log(runs,'entered reading checks')
  const part=panel.locator('[data-partial]')
  await part.locator(':scope > summary').click()
  const answers=JSON.parse(read('atlas.config').replayEvidence.guide).answers
  for(const [i,item] of answers.entries()){
   const button=part.locator('[data-load-answer]').nth(i)
   await button.click()
   assert.equal(await button.getAttribute('aria-pressed'),'true')
   const general=part.locator('[data-rule]')
   assert.equal(await general.getAttribute('data-rule'),item.status)
   const note=general.locator('[data-answer]')
   assert.equal(await note.getAttribute('data-answer'),item.digest)
   await note.locator('summary').first().click()
   assert.equal(await note.locator('pre').first().textContent(),item.statement)
   assert.match(await part.locator('[role=status]').textContent(),/4 combinations match/)
   assert.ok(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
   const ready=page.waitForEvent('download')
   await part.locator(':scope > button').click()
   const file='answer'+i+'.json'
   await (await ready).saveAs(file)
   assert.equal(JSON.parse(fs.readFileSync(file)).answer,item.digest)
   await part.locator('fieldset').last().locator('input').first().check()
   assert.equal(await note.count(),0)
   await button.click()
   await panel.locator('form select').last().selectOption({index:2})
   assert.equal(await note.count(),0)
   console.log(item.title,item.status)
  }
  assert.deepEqual(errors,[])
 }finally{await page.close();server.kill()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const dir of process.argv.slice(2))await test(browser,dir)}
 finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
