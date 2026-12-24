// Run beside reader sites with attached alternative proof reports.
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
  const alt=JSON.parse(read('atlas.config').replayEvidence.guide).alternative
  assert.equal(alt.results.length,dir==='tags'?1:2)
  for(const row of alt.results){
   const id=row.index
   const find=b=>b.claims.concat(b.passages).findIndex(c=>c.ids.includes(id))
   const book=books.findIndex(b=>find(b)>=0)
   const claim=find(books[book])
   const hash=new URLSearchParams({book,claim,mode:'article'})
   await page.goto('about:blank')
   await page.goto(url+hash)
   const panel=page.locator('#reader [data-alternative="'+id+'"]')
   await panel.locator(':scope > summary').click()
   assert.match(await panel.textContent(),/Same statement without Classical.choice/)
   assert.ok((await panel.textContent()).includes('Alternative proof · '+row.after.join(', ')))
   await panel.locator('details > summary').first().click()
   assert.equal(await panel.locator('pre').first().textContent(),row.statement)
   assert.equal(await panel.locator('pre').nth(1).textContent(),alt.body)
   await panel.locator('a').click()
   await page.locator('#finder .termTree button.active[data-route="'+row.route+'"]').waitFor()
   console.log(dir,id,row.target,row.after)
  }
  assert.deepEqual(errors,[])
 }finally{await page.close();server.kill()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const dir of process.argv.slice(2))await test(browser,dir)}
 finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
