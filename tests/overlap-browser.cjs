// Run beside the installed overlap site and editor.
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const fs=require('node:fs')
const assert=require('node:assert/strict')
async function test(browser,dir){
 const read=name=>JSON.parse(fs.readFileSync(dir+'/'+name+'.json'))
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
  await page.setViewportSize({width:370,height:840})
  const box=page.locator('[data-paired]')
  const open=async()=>{
   await page.goto('about:blank')
   await page.goto(url+'book=0&claim=2&mode=article')
   await box.locator('table').waitFor()
  }
  await open()
  const r=box.getByLabel('Exact replacements')
  const outcome=box.locator('select')
  const value=box.getByLabel('Value',{exact:true})
  const cells=async()=>box.locator('td').evaluateAll(nodes=>nodes.map(el=>Number(el.textContent)))
  assert.deepEqual(await cells(),[104,87,191,0,59,59,104,146,250])
  await outcome.selectOption('total')
  await value.fill('88')
  assert.equal(await box.locator('td').count(),0)
  await r.fill('1')
  await value.fill('88')
  assert.equal((await cells())[1]+(await cells())[3],88)
  await box.getByRole('button',{name:'87',exact:true}).click()
  assert.match(await box.innerText(),/All matched units could have stayed unchanged/)
  assert.deepEqual(await cells(),[104,0,104,0,59,59,104,59,163])
  await outcome.selectOption('net')
  await r.fill('88')
  assert.match(await box.innerText(),/Net change 1\./)
  await outcome.selectOption('joint')
  await box.getByLabel('Gains',{exact:true}).fill('2')
  assert.match(await box.innerText(),/at least 89 replacements/)
  assert.equal(await box.locator('td').count(),0)
  await box.getByLabel('Losses',{exact:true}).fill('1')
  assert.equal((await cells())[8],162)
  await r.fill('250')
  assert.match(await box.innerText(),/No units remain/)
  assert.deepEqual(await cells(),Array(9).fill(0))
  assert.ok(await box.evaluate(e=>e.scrollWidth<=e.clientWidth+1))
  const checked=await page.evaluate(async()=>{
   const {overlap}=await import('/detections.js')
   let cases=0
   function check(ok){if(!ok)throw Error('Incorrect table')}
   for(let n=1;n<=10;n++)for(let r=0;r<=n;r++){
    const raw=new Set()
    for(let p=0;p<=n-r;p++)for(let l=0;l<=n-r-p;l++)for(let g=0;g<=n-r-p-l;g++)
     for(let x=0;x<=r;x++)for(let y=0;y<=r;y++)raw.add([p+l+x,p+g+y,l,g].join())
    for(let a=0;a<=n;a++)for(let b=0;b<=n;b++){
     const change=overlap(n,a,b,r,false),net=overlap(n,a,b,r,true)
     const valid=({p,l,g,z,x,y})=>p+l+g+z+r===n&&p+l+x===a&&p+g+y===b&&x<=r&&y<=r&&Math.min(p,l,g,z,x,y)>=0
     const ds=new Set(),ts=new Set()
     for(let l=0;l<=n;l++)for(let g=0;g<=n;g++){
      const row=change.joint(l,g)
      const ok=raw.has([a,b,l,g].join())
      check(ok===!row.error)
      if(ok){check(valid(row));ds.add(g-l);ts.add(g+l)}
     }
     for(let v=-n;v<=n;v++)for(const [set,test] of [[ds,net],[ts,change]]){
      const witness=test.witness(v)
      check(set.has(v)===!!witness)
      if(witness)check(valid(witness))
     }
     cases++
    }
   }
   return cases
  })
  console.log(checked,'survey configurations')
  for(let i=0;i<5;i++){
   if(i)await open()
   const link=box.locator('a').nth(i)
   const route=new URLSearchParams((await link.getAttribute('href')).slice(1)).get('route')
   await link.click()
   await page.locator('#finder .termTree button.active[data-route="'+route+'"]').waitFor()
  }
  assert.deepEqual(errors,[])
 }finally{await page.close();server.kill()}
}
async function author(browser){
 const page=await browser.newPage()
 await page.goto(require('node:url').pathToFileURL('editor.html').href)
 for(const id of ['question','name','lead'])await page.fill('#'+id,'Survey')
 await page.click('#pairs summary')
 await page.check('#replacements')
 const select=text=>page.locator('#source').evaluate((el,text)=>{
  const pos=el.value.indexOf(text)
  if(pos<0)throw Error(text)
  el.focus()
  el.setSelectionRange(pos,pos+text.length)
 },text)
 for(const [role,text] of [['total','250'],['first','191'],['second','104']]){
  await select(text)
  await page.click('[data-pick='+role+']')
 }
 assert.match(await page.textContent('#pairPreview'),/unchanged · 87/)
 await select('Does this drop imply that fewer of the revisited ponds had ice?')
 await page.click('#pairAdd')
 const save=page.waitForEvent('download')
 await page.click('#save')
 await (await save).saveAs('plan.json')
 const plan=JSON.parse(fs.readFileSync('plan.json'))
 assert.equal(plan.statements[2].replacement_sensitivity,true)
 await page.close()
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{
  await test(browser,'site')
  await author(browser)
  require('node:child_process').execFileSync('proof-atlas',['annotate','overlap.md','plan.json','article','--compile'])
  assert.equal(fs.readFileSync('article/lean/ReplacementCounts2.lean','utf8'),fs.readFileSync('site/lean/ReplacementCounts2.lean','utf8'))
  console.log('5 Lean routes and editor proof reproduction passed')
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
