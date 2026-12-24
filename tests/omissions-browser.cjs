// Run with installed-reader build directories as arguments.
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const fs=require('node:fs')
const assert=require('node:assert/strict')
async function test(browser,dir){
 const read=name=>JSON.parse(fs.readFileSync(dir+'/'+name+'.json'))
 const report=JSON.parse(read('atlas.config').replayEvidence.report)
 const rows=report.results.filter(r=>r.omissions.length)
 assert.equal(rows.length,1)
 const {index:id,omissions:[test]}=rows[0]
 const books=read('books')
 const find=b=>b.claims.concat(b.passages).findIndex(c=>c.ids.includes(id))
 const book=books.findIndex(b=>find(b)>=0)
 const claim=find(books[book])
 const server=spawn('python3',['-u','-m','http.server','0','--bind','127.0.0.1','--directory',dir],{stdio:['ignore','pipe','ignore']})
 const page=await browser.newPage()
 const errors=[]
 page.on('pageerror',e=>errors.push(e.message))
 try{
  const [line]=await once(server.stdout,'data')
  const url='http://127.0.0.1:'+String(line).match(/port (\d+)/)[1]+'/'
  await page.goto(url+'#'+new URLSearchParams({book,claim,id,mode:'lean',view:'tree'}))
  const panel=page.locator('#proof .inputRoles')
  await panel.locator(':scope > summary').click()
  const details=panel.locator('[data-omission]')
  assert.equal(await details.getAttribute('data-omission'),test.route)
  await details.locator('summary').click()
  for(const key of ['original','without'])await details.getByText(test[key],{exact:true}).waitFor()
  await details.getByText('Original proof binder →').click()
  await page.locator('#finder .termTree button.active[data-route="'+test.binder+'"]').waitFor()
  assert.deepEqual(errors,[])
  console.log(rows[0].name,book,claim,id,test.route,test.binder)
 }finally{server.kill();await page.close()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const dir of process.argv.slice(2))await test(browser,dir)}finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
