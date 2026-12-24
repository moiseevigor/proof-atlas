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
  const records=await panel.evaluate(panel=>{
   const controls=Array.from(panel.querySelectorAll('select'))
   const search=panel.querySelector(':scope > details')
   search.open=true
   const picks=Array.from(search.querySelectorAll('button'))
   const rows=[]
   const form=panel.querySelector('form')
   function choose(indices){
    controls.forEach((c,j)=>c.selectedIndex=indices[j])
    controls[0].dispatchEvent(new Event('change',{bubbles:true}))
    if(panel.querySelector('[data-point]'))throw Error('Stale result')
   }
   function walk(indices){
    if(indices.length<controls.length){
     for(let i=0;i<controls[indices.length].options.length;i++)walk([...indices,i])
     return
    }
    choose(indices)
    form.requestSubmit()
    const result=panel.querySelector('[data-point]')
    const bits=Array.from(result.querySelectorAll('strong'),s=>s.textContent.includes('Yes'))
    const text=panel.querySelector('[role=status]').textContent
    const n=Number(result.dataset.point)
    const neighbors=picks.map(button=>{
     choose(indices)
     if(button.disabled)return null
     button.click()
     return Number(panel.querySelector('[data-point]').dataset.point)
    })
    rows.push({indices,bits,text,n,neighbors})
   }
   walk([])
   return rows
  })
  assert.equal(records.length,{tags:49,samples:60,se2:64}[dir])
  for(const [n,{bits,indices,neighbors,text,n:actual}] of records.entries()){
   assert.equal(actual,n)
   assert.deepEqual(bits,grid.results[n].cells.map(c=>c.holds))
   const failed=bits.slice(0,-1).filter(x=>!x).length
   assert.ok(text.includes(!failed?'All assumptions':bits.at(-1)?'still holds':failed===1?'Counterexample':'fail together'))
   if(dir==='se2'){
    const [cut,s,m]=indices.map((v,j)=>JSON.parse(grid.plan.axes[j].choices[v].lean))
    assert.deepEqual(bits,[new Set(s).size===s.length,new Set(m).size===m.length,
     s.every(i=>i>0&&2*i<cut),m.every(i=>2*i+1<cut),cut>0,1+s.length+m.length<=cut])
   }
   for(const [i,pick] of neighbors.entries()){
    const candidates=records.filter(r=>!r.bits.at(-1)&&r.bits.slice(0,-1).every((b,j)=>b===(j!==i)))
    const distance=r=>indices.filter((v,j)=>r.indices[j]!==v).length
    assert.equal(pick,candidates.sort((a,b)=>distance(a)-distance(b))[0]?.n??null)
   }
  }
  assert.ok(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
  await page.setViewportSize({width:1300,height:850})
  for(const route of [...grid.conditions.map(c=>c.route),grid.conclusion]){
   if(!await panel.evaluate(el=>el.open))await panel.locator(':scope > summary').click()
   await panel.locator('form button').click()
   const links=panel.locator('[data-point] a')
   const pos=(await links.evaluateAll(xs=>xs.map(x=>new URLSearchParams(x.hash.slice(1)).get('route')))).indexOf(route)
   assert.ok(pos>=0)
   await links.nth(pos).click()
   await page.locator('#finder .termTree button.active[data-route="'+route+'"]').waitFor()
  }
  console.log(dir,records.length,'rows',records.length*grid.conditions.length,'nearest selections checked')
  assert.deepEqual(errors,[])
 }finally{await page.close();server.kill()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const dir of process.argv.slice(2))await test(browser,dir)}
 finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
