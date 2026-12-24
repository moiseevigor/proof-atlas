// Run with the installed wheel and Playwright in a fresh directory.
const {chromium}=require('playwright')
const {spawn,execFileSync}=require('node:child_process')
const {once}=require('node:events')
const fs=require('node:fs')
const assert=require('node:assert/strict')
const crypto=require('node:crypto')
const sha=text=>crypto.createHash('sha256').update(text).digest('hex')

async function test(browser,dir){
 const echo=dir==='echo'
 execFileSync('proof-atlas',['init',dir,'--example',dir])
 const server=spawn('proof-atlas',['serve',dir,'--port','0'],{stdio:['ignore','pipe','inherit']})
 const page=await browser.newPage({viewport:{width:1440,height:940}})
 const errors=[]
 page.on('pageerror',err=>{errors.push(err.message);console.error(err.message)})
 page.setDefaultTimeout(6000)
 try{
  const url=await Promise.race([once(server.stdout,'data').then(([data])=>data.toString().trim()),
   once(server,'exit').then(()=>{throw Error('Server failed')})])
  const visit=()=>page.goto(url+'#book=0&claim=3&mode=article')
  await visit()
  const open=()=>page.locator('#reader [data-evidence]').click()
  const root=page.locator('#articleEvidence')
  const menu=root.locator('select').first()
  const review=root.locator('form')
  await open()
  await review.waitFor()
  assert.equal(await menu.locator('option').count(),echo?8:7)
  if(echo){
   await root.getByText('Shared citations · 1').waitFor()
   assert.match(await root.innerText(),/One dawn recording is cited by 2, 3/)
   assert.equal(await root.locator('[role=alert]').count(),0)
   assert.match(await root.innerText(),/cannot establish two separate field encounters/)
  }
  await menu.selectOption('2')
  await review.waitFor()
  assert.match(await root.innerText(),echo?/Reading path · 4 → 2 → 1/:/Reading path · 4 → 3 → 2 → 1/)
  assert.equal(await root.locator('pre').count(),2)
  assert.match(await root.locator('pre').last().textContent(),echo?/microphone M/:/UCBAdmissions/)
  await review.locator('input').fill('Synthetic')
  await review.locator('select').selectOption({label:'Partial support'})
  await review.locator('textarea').fill('<simulated> reason')
  await review.locator('button').click()
  await root.getByText('Saved locally · Partial support').waitFor()
  await root.getByText('Show updated judgments').click()
  await root.getByText(/Local judgment · Partial support/).waitFor()
  if(echo){
   await menu.selectOption('3')
   await root.getByText(/Local judgment · Unreviewed/).waitFor()
  }
  await menu.selectOption(echo?'7':'6')
  await review.waitFor()
  assert.equal(await root.locator('pre').count(),1)
  await review.locator('input').fill('Synthetic')
  await review.locator('textarea').fill('Only one source')
  await review.locator('button').click()
  await root.getByText('Saved locally · Uncertain').waitFor()
  await page.keyboard.press('Escape')
  await page.locator('#review').click()
  await page.locator('[data-evidence-note]').filter({hasText:'Partial support'}).click()
  await root.getByText(/Local judgment · Partial support/).waitFor()
  await root.locator('[data-evidence-target="0"]').click()
  await page.locator('#returnPath [data-caller]').click()
  await page.locator('#review').click()
  const download=page.waitForEvent('download')
  await page.locator('#export').click()
  const records=JSON.parse(fs.readFileSync(await (await download).path()))
  assert.equal(records.length,2)
  assert.ok(records.every(x=>x.kind==='article-evidence'&&!x.packetHash))
  assert.equal(records.find(x=>x.cited===null).claim,echo?'recording':'scope')
  await page.keyboard.press('Escape')
  if(!echo){
   await page.goto(url+'#book=0&claim=2&mode=lean&id=0')
   await page.locator('#referenceStatus').waitFor()
   await page.locator('#review').click()
   await page.getByText('Current link · Unreviewed').waitFor()
   await page.locator('#form input').fill('Synthetic')
   await page.locator('#form select').selectOption({label:'Verified by reviewer'})
   await page.locator('#form textarea').fill('Simulated link review')
   await page.locator('#form button').click()
   await page.locator('#referenceStatus').waitFor()
   await page.locator('#review').click()
   await page.getByText('Current link · Verified by reviewer').waitFor()
   await page.locator('[data-evidence-note]').filter({hasText:'Partial support'}).click()
   await root.getByText(/Local judgment · Partial support/).waitFor()
   await page.keyboard.press('Escape')
   await visit()
  }
  await page.setViewportSize({width:360,height:770})
  await open()
  await review.waitFor()
  assert.ok(await root.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  await page.keyboard.press('Escape')
  // Revise one reading without changing the manuscript. A newly pinned page
  // must not inherit the previous human verdict.
  const path='read/0-0.html'
  const html=fs.readFileSync(dir+'/'+path,'utf8')+'<p>New interpretation</p>'
  await page.route(url+path,r=>r.fulfill({contentType:'text/html',body:html}))
  await page.route(url+'read/editions.json',async r=>{
   const response=await r.fetch(),data=await response.json()
   data['0-0'].html=sha(html)
   await r.fulfill({response,json:data})
  })
  await page.reload()
  await page.locator('#reader [data-evidence]').waitFor()
  await page.locator('#review').click()
  await page.locator('[data-evidence-note]').filter({hasText:'Partial support'}).click()
  await root.getByText(/Saved context differs/).waitFor()
  assert.equal(await root.locator('blockquote').count(),0)
  await page.unroute(url+'read/editions.json')
  await page.reload()
  await open()
  await menu.selectOption('2')
  await root.getByText(/Review unavailable/).waitFor()
  assert.equal(await review.count(),0)
  if(echo){
   await page.route(url+'books.json',async r=>{
    const response=await r.fetch(),books=await response.json()
    books[0].claims[0].cites={'3':4}
    await r.fulfill({response,json:books})
   })
   await page.reload()
   await open()
   await root.getByText(/Citation cycle · 4 → 2 → 1 → 4/).waitFor()
  }
  assert.deepEqual(errors,[])
  console.log(dir,'passed')
 }finally{
  await page.close()
  server.kill()
 }
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{
  for(const name of ['echo','admissions'])await test(browser,name)
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
