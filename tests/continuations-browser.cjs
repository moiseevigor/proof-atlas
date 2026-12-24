// Run beside static sites named for their matching citations --chains reports.
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const fs=require('node:fs')
const assert=require('node:assert/strict')
const read=path=>JSON.parse(fs.readFileSync(path+'.json'))

async function run(browser,dir){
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
  const url='http://127.0.0.1:'+String(line).match(/port (\d+)/)[1]+'/'
  const {chains,unlisted}=read(dir)
  assert.deepEqual(unlisted,[])
  const books=read(dir+'/books'),terms=read(dir+'/atlas')
  await page.goto(url)
  const actual=await page.evaluate(async rows=>{
   const {continuation}=await import('./article-evidence.js')
   const terms=await (await fetch('atlas.json')).json(),books=await (await fetch('books.json')).json()
   return rows.map(({book,origin,middle,target})=>{
    const all=books[book].claims.concat(books[book].passages)
    return continuation(terms,all[origin].ids,all[middle].ids,all[target].ids)
   })
  },chains.paths)
  assert.deepEqual(actual,chains.paths.map(({book,origin,middle,target,repeated,...rest})=>rest))
  const seen=new Set()
  for(const item of chains.paths){
   const {book,origin,middle,target,status,left,right}=item
   if(seen.has(status)||item.repeated)continue
   seen.add(status)
   const all=books[book].claims.concat(books[book].passages)
   await page.goto(url+'?case='+status+'#book='+book+'&claim='+origin+'&mode=article')
   await page.locator('#reader [data-evidence]').click()
   const modal=page.locator('#articleEvidence')
   const menu=modal.locator('select').first()
   const choice=Object.keys(all[origin].cites).indexOf(String(middle))
   await modal.locator('form').waitFor()
   if(choice!==0){
    const old=await modal.locator('form').elementHandle()
    await menu.selectOption(String(choice))
    await old.waitForElementState('hidden')
   }
   await modal.locator('[data-continuations] > summary').click()
   const section=modal.locator('[data-chain-target="'+target+'"]')
   await section.locator(':scope > summary').click()
   assert.equal(await section.getAttribute('data-chain-status'),status)
   if(left.length+right.length){
    if(status==='alternate'){
     const last=right.at(-1).origin
     const packet=url+'terms/'+last+'.gz'
     await page.route(packet,r=>r.fulfill({body:fs.readFileSync(dir+'/terms/'+(last===0?1:0)+'.gz')}))
     await section.getByText(/Check archived occurrences/).click()
     await section.getByText(/Could not confirm/).waitFor()
     assert.equal(await section.locator('[data-reference-route]').count(),0)
     await page.unroute(packet)
    }
    await section.getByText(/Check archived occurrences/).click()
    await section.getByText(/Matched archived occurrences/).waitFor()
    for(const step of [...left,...right]){
     const link=section.locator('[data-reference-route]').filter({hasText:'Inspect occurrence'})
     const paths=await link.evaluateAll(nodes=>nodes.map(el=>el.href))
     const matched=paths.some(href=>{
      const params=new URLSearchParams(new URL(href).hash.slice(1))
      return params.get('route')===step.route&&params.get('id')===String(step.origin)
     })
     if(all.some(a=>a.ids.includes(step.origin)))assert.ok(matched)
     assert.ok((await section.innerText()).includes(terms[step.target].name))
    }
    if(status==='alternate'){
     const link=section.locator('[data-reference-route]').last()
     const popup=page.waitForEvent('popup')
     await link.click()
     const tree=await popup
     const step=right.at(-1)
     const active=tree.locator('#finder .termTree button.active[data-route="'+step.route+'"]')
     await active.waitFor()
     assert.equal(await active.locator('b').textContent(),terms[step.target].name)
     await tree.close()
    }
   }
   const old=await section.elementHandle()
   await section.getByText(/Read the second citation/).click()
   await old.waitForElementState('hidden')
   await modal.locator('form').waitFor()
   assert.ok((await modal.locator('h3').filter({hasText:'Statement under review'}).textContent()).includes(all[middle].title))
   assert.ok((await modal.locator('h3').filter({hasText:'Cited statement'}).textContent()).includes(all[target].title))
   console.log(dir,status,origin,middle,target)
  }
  assert.deepEqual(errors,[])
  console.log(dir,chains.paths.length,'routes compared')
 }finally{await page.close();server.kill()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const dir of process.argv.slice(2))await run(browser,dir)}
 finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
