// Run beside the built records, subsets and coverage sites.
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const assert=require('node:assert/strict')
const fs=require('node:fs')
async function run(browser,dir){
 const server=spawn('python3',['-u','-c',`
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
class Server(ThreadingHTTPServer):
    request_queue_size = 128
with Server(("127.0.0.1",0),SimpleHTTPRequestHandler) as server:
    print("port",server.server_port)
    server.serve_forever()
`],{cwd:dir,stdio:['ignore','pipe','ignore']})
 const page=await browser.newPage({viewport:{width:390,height:844}})
 const errors=[]
 page.on('pageerror',err=>errors.push(err.message))
 page.setDefaultTimeout(18000)
 try{
  const [line]=await once(server.stdout,'data')
  const url='http://127.0.0.1:'+String(line).match(/port (\d+)/)[1]+'/'
  const open=()=>page.goto(url+'#book=0&claim=2&mode=article')
  await open()
  const panel=page.locator('[data-subsets]')
  const boxes=panel.locator('input')
  await boxes.first().waitFor()
  const csv=fs.readFileSync(dir+'/datasets/UCBAdmissions.csv','utf8').trim().split(/\r?\n/)
  const rows=await panel.evaluate(host=>{
   const out=[]
   for(let mask=0;mask<=63;mask++){
    const boxes=host.querySelectorAll('input')
    boxes.forEach((box,i)=>box.checked=Boolean(mask&(1<<i)))
    boxes[0].dispatchEvent(new Event('change',{bubbles:true}))
    out.push({cells:[...host.querySelectorAll('td')].map(td=>td.textContent),
     records:[...host.querySelectorAll('[data-record]')].map(el=>el.textContent),
     link:host.querySelector('[data-subset-route]')?.dataset.subsetRoute,
     overflow:host.scrollWidth-host.clientWidth})
   }
   return out
  })
  assert.deepEqual(rows[0].cells,[])
  assert.deepEqual(rows[0].records,[])
  assert.equal(rows[0].link,undefined)
  for(const [mask,row] of rows.entries()){
   assert(row.overflow<=1,'overflow '+row.overflow)
   if(!mask)continue
   const expected=csv.map((s,i)=>i+' · '+s).filter((s,i)=>i&&mask&(1<<Math.floor((i-1)/4)))
   assert.deepEqual(row.records,expected)
   assert.equal(Boolean(row.link),dir!=='records')
   assert.equal(row.cells.length,6)
  }
  assert.equal(rows.filter(r=>r.cells[1]!==r.cells[4]).length,47)
  assert.deepEqual(rows[63].cells,['44.52%','>','30.35%','38.73%','<','43.00%'])
  if(dir==='coverage'){
   const overview=panel.locator('[data-coverage]')
   await overview.locator('summary').first().click()
   await overview.locator('[data-omit="60"]').click()
   assert.deepEqual(await panel.locator('td').allTextContents(),rows[60].cells)
   await overview.getByText('Inspect the Lean checks').click()
   assert.equal(await overview.locator('a').count(),8)
   const {coverage}=JSON.parse(await panel.getAttribute('data-subsets'))
   for(const key of ['all','bound','witnesses']){
    const popup=page.waitForEvent('popup')
    await overview.locator('[data-coverage-route="'+key+'"]').click()
    const tree=await popup
    await tree.waitForLoadState("domcontentloaded")
    await tree.locator('#finder .termTree button.active[data-route="'+coverage.proof[key]+'"]').waitFor()
    await tree.close()
   }
  }
  await boxes.nth(0).uncheck()
  await boxes.nth(1).uncheck()
  assert.deepEqual(await panel.locator('td').allTextContents(),['25.50%','<','26.50%','26.77%','>','25.91%'])
  if(dir!=='records'){
   const popup=page.waitForEvent('popup')
   await panel.locator('[data-subset-route]').click()
   const tree=await popup
   await tree.locator('#finder .termTree button.active[data-route="'+rows[60].link+'"]').waitFor({timeout:20000})
   await tree.close()
   const count=await page.evaluate(async rows=>{
    const {follow,fetchTerm}=await import('./term.js')
    const {markerPositions}=await import('./finder.js')
    const terms=await (await fetch('atlas.json')).json()
    const packet=await fetchTerm(0,terms[0])
    const markers=markerPositions(packet)
    return rows.filter(r=>r.link&&follow(packet,r.link)&&markers.has(r.link)).length
   },rows)
   assert.equal(count,63)
  }
  await panel.getByText('All rows',{exact:true}).click()
  assert.equal(await panel.locator('[data-record]').count(),24)
  if(dir==='coverage'){
   const data=JSON.parse(await panel.getAttribute('data-subsets'))
   // Rehash the changed fragment so this reaches the marker check.
   const body=fs.readFileSync(dir+'/read/0-2.html','utf8').replace(data.coverage.proof.bound+'&quot;',data.coverage.proof.all+'&quot;')
   const editions=JSON.parse(fs.readFileSync(dir+'/read/editions.json'))
   editions['0-2'].html=require('node:crypto').createHash('sha256').update(body).digest('hex')
   await page.route('**/read/editions.json',r=>r.fulfill({json:editions}))
   await page.route('**/read/0-2.html',r=>r.fulfill({body}))
   await page.reload()
   await page.locator('[data-subsets][role=alert]').waitFor()
   assert.equal(await panel.locator('[data-coverage-route]').count(),0)
   await page.unroute('**/read/0-2.html')
   await page.unroute('**/read/editions.json')
  }
  await page.route('**/datasets/*.csv',r=>r.fulfill({body:'changed'}))
  await page.reload()
  await page.locator('[data-subsets][role=alert]').waitFor()
  assert.equal(await boxes.count(),0)
  assert.deepEqual(errors,[])
  console.log(dir,'all selections, narrow layout, reset and CSV substitution passed')
 }finally{await page.close();server.kill()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const dir of ['records','subsets','coverage'])await run(browser,dir)}
 finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
