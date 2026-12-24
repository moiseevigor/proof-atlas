// Run next to built sites from the three guided packages.
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const fs=require('node:fs')
const assert=require('node:assert/strict')
const crypto=require('node:crypto')
async function test(browser,dir){
 const read=name=>JSON.parse(fs.readFileSync(dir+'/'+name,'utf8'))
 const config=read('atlas.config.json'),books=read('books.json'),terms=read('atlas.json')
 const notes=JSON.parse(config.replayEvidence.guide).entries
 const server=spawn('python3',['-u','-m','http.server','0','--bind','127.0.0.1','--directory',dir],{stdio:['ignore','pipe','ignore']})
 const page=await browser.newPage()
 const errors=[]
 page.on('pageerror',err=>errors.push(err.message))
 page.setDefaultTimeout(8500)
 try{
  const [line]=await once(server.stdout,'data')
  const url='http://127.0.0.1:'+String(line).match(/port (\d+)/)[1]+'/'
  const root=page.locator('#premiseReview')
  async function open(note){
   const book=books.findIndex(b=>b.file===note.article)
   const items=books[book].claims.concat(books[book].passages)
   const claim=items.findIndex(i=>i.id===note.statement)
   const id=items[claim].ids.find(i=>terms[i].name===note.declaration)
   await page.goto('about:blank')
   await page.goto(url+'#'+new URLSearchParams({book,claim,id,mode:'lean',view:'tree'}))
   const panel=page.locator('#proof .inputRoles')
   await panel.locator(':scope > summary').click()
   return panel.locator('p').filter({has:page.locator('[data-route="'+note.route+'"]')})
  }
  for(const note of notes){
   const item=await open(note)
   await item.getByText('Review hypothesis').click()
   await root.locator('form').waitFor()
   assert.ok(!(await root.innerText()).includes(note.explanation))
   await page.locator('#close').click()
   await item.getByText('Read guide').click()
   await root.locator('form').waitFor()
   assert.equal(await root.locator('pre').first().textContent(),note.domain)
   assert.equal(await root.locator('pre').last().textContent(),note.quote)
   assert.ok((await root.innerText()).includes(note.explanation))
   assert.ok((await root.innerText()).includes(note.question))
   assert.equal(await root.locator('blockquote').count(),0)
   await root.locator('select').first().selectOption('-1')
   await root.getByText(/No passage selected/).waitFor()
   assert.ok(!(await root.innerText()).includes(note.explanation))
  }
  if(dir==='drift'){
   const note=notes[0]
   const evidence=config.replayEvidence
   evidence.guide=evidence.guide.replace('One probe recorded','Different observation')
   await page.route('**/atlas.config.json',route=>route.fulfill({json:config}))
   await open(note)
   await page.getByText(/Reading guide unavailable/).waitFor()
   evidence.guide_sha256=crypto.createHash('sha256').update(evidence.guide).digest('hex')
   const item=await open(note)
   await item.getByText('Read guide').click()
   await page.locator('#premiseReview[role=alert]').waitFor()
   assert.equal(await root.locator('form').count(),0)
  }
  assert.deepEqual(errors,[])
  console.log(dir,notes.length,'guided and independent review pairs passed')
 }finally{await page.close();server.kill()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const dir of process.argv.slice(2))await test(browser,dir)}
 finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
