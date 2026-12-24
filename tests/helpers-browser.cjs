// Run on a portable edition packed with a --scan-helpers report.
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const assert=require('node:assert/strict')
const fs=require('node:fs')

async function inspect(browser,dir){
 const load=name=>JSON.parse(fs.readFileSync(dir+'/'+name+'.json'))
 const books=load('books')
 const report=JSON.parse(load('atlas.config').replayEvidence.report)
 const server=spawn('proof-atlas',['serve',dir,'--port','0'],{stdio:['ignore','pipe','inherit']})
 try{
  const url=await Promise.race([once(server.stdout,'data').then(([data])=>data.toString().trim()),
   once(server,'exit').then(()=>{throw Error('Reader failed to start')})])
  const cases=new Map()
  for(const [book,b] of books.entries()){
   for(const [claim,item] of b.claims.concat(b.passages).entries()){
    for(const id of item.ids){
     const row=report.results[id]
     for(const hit of row.helpers){
      const key=hit.candidates.length>1?'ambiguous':report.mode==='source'?hit.name==='widthLimit'?'width':'':hit.route.split('/')[0]
      if(key&&!cases.has(key))cases.set(key,{book,claim,id,row,hit})
      if(row.helper_details){
       const detail=row.helper_details[row.helpers.indexOf(hit)]
       const section=detail.outside_scan?'outside':detail.internal?'internal':detail.source?'located':'other'
       if(!cases.has(section))cases.set(section,{book,claim,id,row,hit})
       if(row.name==='JacobiConcrete.Floquet.period_translation'&&/\.(shift1|shift2|path_eq)$/.test(hit.name)){
        assert.deepEqual([book,claim,id],[0,6,667])
        assert.equal(detail.internal,false)
        assert.equal(detail.source.file,'FloquetGeometry.lean')
        cases.set(hit.name,{book,claim,id,row,hit})
       }
      }
     }
    }
   }
  }
  assert(cases.size)
  const visited=new Set()
  for(const {book,claim,id,row,hit} of cases.values()){
   if(visited.has(hit))continue
   visited.add(hit)
   const page=await browser.newPage()
   page.setDefaultTimeout(20000)
   await page.goto(url+'#'+new URLSearchParams({book,claim,id,mode:'lean',view:'tree'}))
   const panel=page.locator('#proof .replay')
   await panel.locator(':scope > summary').click()
   assert.equal(await panel.locator('[data-helper-route]').count(),row.helpers.length)
   if(hit.candidates.length>1)assert.ok((await panel.textContent()).includes(hit.candidates.map(c=>c.kind+' in '+c.module).join(' or ')))
   const link=panel.locator('[data-helper-route="'+hit.route+'"]')
   assert.equal(await link.textContent(),hit.name+' ↗')
   if(row.helper_details){
    const detail=row.helper_details[row.helpers.indexOf(hit)]
    const group=panel.locator('[data-helper-group="'+(detail.outside_scan?3:detail.internal?2:detail.source?0:1)+'"]')
    assert.equal(await group.evaluate(el=>el.open),Boolean(detail.outside_scan||detail.source&&!detail.internal))
    if(!await group.evaluate(el=>el.open))await group.locator('summary').click()
    const entry=link.locator('xpath=../..')
    assert.equal(await entry.locator('code').first().textContent(),detail.statement)
    if(detail.source)assert.equal(await entry.locator('code').last().textContent(),detail.source.text)
    if(detail.outside_scan)assert.match(await entry.textContent(),/supporting module outside the scan/)
    if(detail.outside_scan||hit.candidates.length>1)assert.ok((await entry.textContent()).includes('Module in this replay · '+detail.module))
   }
   const popup=page.waitForEvent('popup')
   await link.click()
   const tree=await popup
   tree.setDefaultTimeout(20000)
   const active=tree.locator('#finder .termTree button.active[data-route="'+hit.route+'"] b')
   assert.equal(await active.textContent(),hit.name)
   console.log(dir,row.name,hit.route.split('/')[0],hit.name)
   await tree.close()
   await page.close()
  }
 }finally{server.kill()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const dir of process.argv.slice(2))await inspect(browser,dir)}
 finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
