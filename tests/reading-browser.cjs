// Run next to form.html and then beside the comparison site. Synthetic returns only.
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const assert=require('node:assert/strict')
const fs=require('node:fs')
const {pathToFileURL}=require('node:url')

async function fill(page,code,readings){
 await page.goto(pathToFileURL('form.html').href)
 assert(!/Refuted|deliberately|29\/110|9\/10|Confirmed/.test(await page.content()))
 await page.locator('#code').fill(code)
 await page.locator('#save').click()
 assert(await page.locator('section textarea').nth(1).evaluate(el=>el===document.activeElement))
 for(const [i,[scope,order,words,note]] of readings.entries()){
  const box=page.locator('section').nth(i)
  await box.locator('textarea').first().evaluate((el,text)=>{
   const at=el.value.indexOf(text)
   if(at<0)throw Error('Missing phrase')
   el.focus()
   el.setSelectionRange(at,at+text.length)
  },words)
  await box.locator('button').click()
  assert.equal(await box.locator('textarea').nth(1).inputValue(),words)
  await box.locator('select').first().selectOption(scope)
  const sign=box.locator('select').last()
  assert.equal(await sign.isDisabled(),!order)
  if(order)await sign.selectOption(order)
  await box.locator('textarea').last().fill(note)
 }
 assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
 const download=page.waitForEvent('download')
 await page.click('#save')
 await (await download).saveAs(code+'.json')
}

async function inspect(page){
 const server=spawn('python3',['-u','-c',`
from http.server import SimpleHTTPRequestHandler,ThreadingHTTPServer
class Server(ThreadingHTTPServer):
    request_queue_size=128
with Server(("127.0.0.1",0),SimpleHTTPRequestHandler) as server:
    print(server.server_port)
    server.serve_forever()
`],{cwd:'review',stdio:['ignore','pipe','ignore']})
 try{
  const [line]=await once(server.stdout,'data')
  await page.goto('http://127.0.0.1:'+String(line).trim()+'/')
  const report=JSON.parse(fs.readFileSync('review/report.json'))
  assert.deepEqual(report.counts,{same:1,ambiguous:1,other:1,different:3,different_verdict:2,same_verdict_different_formula:1})
  const results=report.passages.flatMap(p=>[p.evidence,...p.reviews.flatMap(r=>[r.evidence,...(r.separation?.evidence||[])]).filter(Boolean)].map(e=>({...e,excerpt:p.excerpt})))
  const witness=report.passages[0].reviews[1].separation.witness
  assert.deepEqual([witness.row,witness.column,witness.old,witness.new,witness.distance,witness.author,witness.reader],['Woodland','Site B',1,2,1,false,true])
  await page.getByText('Inspect the single-cell checks in Lean').click()
  const links=page.locator('a')
  assert.equal(await links.count(),11)
  assert.equal(new Set(results.map(r=>r.link)).size,10)
  assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
  for(const [i,item] of results.entries()){
   const popup=page.waitForEvent('popup')
   await links.nth(i).click()
   const tree=await popup
   await tree.locator('#finder .termTree button.active[data-route="'+item.route+'"]').waitFor()
   const url=new URL(tree.url())
   assert.equal(await links.nth(i).getAttribute('href'),item.link)
   assert.equal(url.pathname,'/'+item.link.split('#')[0])
   const terms=JSON.parse(fs.readFileSync('review'+url.pathname+'atlas.json'))
   const params=new URLSearchParams(url.hash.slice(1))
   assert.equal(terms[params.get('id')].sha,item.packet)
   assert.equal(terms[params.get('id')].quote,item.excerpt)
   await tree.close()
  }
  console.log('Eleven proof destinations, ten distinct links, counts and narrow layout passed')
 }finally{server.kill()}
}

;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 const page=await browser.newPage({viewport:{width:390,height:844}})
 page.setDefaultTimeout(15000)
 const errors=[]
 page.on('pageerror',err=>errors.push(err.message))
 try{
  if(process.argv[2]==='write'){
   const last=['pooled','<','all visits','Synthetic error. Treat all visits as pooling and overlook the common mix.']
   await fill(page,'synthetic-a',[
    ['each','>','in each habitat','The phrase covers both habitats separately.'],
    ['ambiguous',null,'Across all surveyed plots','Synthetic abstention to test ambiguity.'],last])
   await fill(page,'synthetic-b',[
    ['0','>','higher at site A','Synthetic error. Interpret the comparison as restricted to meadow.'],
    ['other',null,'all surveyed plots','Synthetic response outside the available formulas.'],last])
   console.log('Two synthetic forms downloaded')
  }else await inspect(page)
  assert.deepEqual(errors,[])
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
