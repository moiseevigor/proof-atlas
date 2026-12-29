// node tests/figures-browser.cjs SITE [PICTURES] · SITE is the built example of docs/figures.md
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {once}=require('node:events')
const assert=require('node:assert/strict')
const [site,pictures]=process.argv.slice(2)
async function main(){
 const server=spawn('python3',['-u','-c','from http.server import *\nclass S(ThreadingHTTPServer): request_queue_size=128\ns=S(("127.0.0.1",0),SimpleHTTPRequestHandler)\nprint(s.server_port)\ns.serve_forever()'],{cwd:site,stdio:['ignore','pipe','ignore']})
 const browser=await chromium.launch({executablePath:process.env.CHROMIUM||undefined})
 try{
  const [line]=await once(server.stdout,'data')
  const url='http://127.0.0.1:'+String(line).trim()+'/',start='#book=0&claim=0&id=0&mode=lean&view=read'
  const page=async(width,height,change)=>{
   const p=await (await browser.newContext({viewport:{width,height}})).newPage()
   p.errors=[];p.on('pageerror',e=>p.errors.push(e.message));p.on('request',r=>{if(!r.url().startsWith(url)&&!/^(data|blob):/.test(r.url()))p.errors.push('external '+r.url())})
   p.setDefaultTimeout(10000)
   if(change)await p.route('**/'+change[0],async route=>{const r=await route.fetch();await route.fulfill({response:r,body:change[1](await r.text())})})
   return p}
  const outputs=p=>p.locator('#figure output').allInnerTexts()
  const shot=(p,name)=>pictures&&p.screenshot({path:pictures+'/'+name+'.png'})
  let p=await page(1440,1000)
  await p.goto(url+start)
  await p.locator('#proof[data-ready]').waitFor()
  assert.equal(await p.locator('#figure').isVisible(),false)
  await p.click('#tabVisual')
  assert.equal(await p.locator('#content').isVisible(),false)
  await p.locator('#figure input').first().focus()
  for(let i=0;i<30;i++)await p.keyboard.press('ArrowRight')
  assert.deepEqual(await outputs(p),['0.7','0.5'])
  assert.match(await p.innerText('#figure .readout'),/y 0\.7, slope 0, curvature -11\.2/)
  await p.waitForFunction(()=>location.hash.includes('0.7'))
  await shot(p,'visual')
  // Full width and Escape, with the slider still focused: nothing is lost.
  await p.click('[data-enlarge=verify]')
  await shot(p,'wide')
  await p.locator('#figure input').first().focus()
  await p.keyboard.press('Escape')
  assert.equal(await p.evaluate(()=>document.querySelector('main').dataset.expanded),'')
  assert.deepEqual(await outputs(p),['0.7','0.5'])
  // The proof tab comes back where it was, and so does the figure.
  await p.click('#tabProof');assert.equal(await p.locator('#proof').isVisible(),true)
  await p.click('#tabVisual');assert.deepEqual(await outputs(p),['0.7','0.5'])
  // From a place in the figure to the exact position in the Lean term, and back.
  await p.click('text=Flat at the left end');await p.waitForFunction(()=>/x%3A0(&|$)/.test(location.hash))
  await p.click('#figure .toProof')
  await p.waitForFunction(()=>new URLSearchParams(location.hash.slice(1)).get('route')==='type/body/fn/arg/arg')
  await p.locator('#finder .termTree .active').first().waitFor()
  await shot(p,'position')
  assert.equal(await p.locator('#figure').isVisible(),false)
  await p.goBack();await p.locator('#figure output').first().waitFor()
  assert.deepEqual(await outputs(p),['0.7','0'])
  // A saved review keeps the address, so the state opens again from it.
  const saved=await p.evaluate(()=>location.hash)
  await p.click('#review');await p.fill('[name=reviewer]','A reader');await p.selectOption('[name=status]',{index:1});await p.fill('[name=reason]','Looked at the left end');await p.click('#form .primary')
  await p.locator('#figure output').first().waitFor()
  const note=await p.evaluate(()=>Object.entries(localStorage).filter(([k])=>k.includes('/note/')).map(([,v])=>JSON.parse(v).url))
  assert.deepEqual(note,[saved])
  assert.deepEqual(p.errors,[])
  for(const [name,hash,change,expected] of [
   ['saved',saved,null,null],
   ['other version',saved.replace(/figpin=\w+/,'figpin=000000000000'),null,/another version of this figure/],
   ['bad value',saved.replace('0.7','7'),null,/outside 0 to 1/],
  ]){
   p=await page(1440,1000,change);await p.goto(url+hash);await p.locator('#figure output').first().waitFor()
   assert.deepEqual(await outputs(p),expected?['0.4','0.5']:['0.7','0'],name)
   if(expected)assert.match(await p.innerText('#figure .notice'),expected,name)
   assert.deepEqual(p.errors,[],name)
  }
  // The reader refuses on its own, whatever the check before it said.
  const pinned=async change=>{const raw=await (await fetch(url+'figures.json')).text(),doc=JSON.parse(raw);change(doc.figures[0]);const text=JSON.stringify(doc)
   const old=Buffer.from(await crypto.subtle.digest('SHA-256',Buffer.from(raw))).toString('hex'),now=Buffer.from(await crypto.subtle.digest('SHA-256',Buffer.from(text))).toString('hex');return {text,old,now}}
  for(const [name,change,expected] of [
   ['stale',d=>{d.term.sha='0'.repeat(64)},/Lean result changed/],['renderer',d=>{d.renderer='surface/1'},/cannot draw surface\/1/],
   ['derivative',d=>{d.functions.dy='31*h*x*(1-x)*(1-2*x)'},/not the derivative/],['broken',d=>{delete d.params},/cannot be read/]]){
   const {text,old,now}=await pinned(change)
   p=await page(1440,1000,['atlas.config.json',t=>t.replace(old,now)]);await p.route('**/figures.json',r=>r.fulfill({body:text}))
   await p.goto(url+start);await p.click('#tabVisual')
   assert.match(await p.innerText('#figure .withheld'),expected,name)
   assert.ok(await p.locator('#figure img').evaluate(i=>i.decode().then(()=>true)),name)
   assert.equal(await p.locator('#figure .attach').count(),0,name)
   if(name==='stale')await shot(p,'withheld')
   assert.deepEqual(p.errors,[],name)
  }
  // Tampered figures, and an edition without any: the proof reads as before.
  for(const change of [['figures.json',t=>t+' '],['atlas.config.json',t=>{const c=JSON.parse(t);delete c.pins.figures;return JSON.stringify(c)}]]){
   p=await page(1440,1000,change);await p.goto(url+start);await p.locator('#proof[data-ready]').waitFor()
   assert.equal(await p.locator('#figureTabs').isVisible(),false)
   assert.equal(await p.locator('#evidence .notice').count(),change[0]==='figures.json'?1:0);assert.deepEqual(p.errors,[])
  }
  // A host that keeps figures with comments gets three short texts: never a picture or a script.
  p=await page(1440,1000)
  await p.addInitScript(()=>{const on={};window.sent=[];window.bistro={context:null,send:(type,body)=>window.sent.push([type,body]),on:(t,f)=>{(on[t]=on[t]||[]).push(f)},say:d=>{window.bistro.context=d;(on.context||[]).forEach(f=>f(d))}}})
  await p.goto(url+saved);await p.locator('#figure output').first().waitFor()
  assert.equal(await p.locator('#figure .attach').isVisible(),false)
  await p.evaluate(()=>window.bistro.say({figures:true}));await p.click('#figure .attach')
  const pin=JSON.parse(await (await fetch(url+'atlas.config.json')).text()).pins.figures
  assert.deepEqual(await p.evaluate(()=>window.sent),[['figure',{figure:'arch',at:'h:0.7,x:0',pin}]]);assert.deepEqual(p.errors,[])
  // An address from before the Focus view that opens the pyramid still opens it.
  p=await page(1440,1000);await p.goto(url+'#book=0&claim=0&explore=2');await p.locator('main[data-mode=geometry] #expand[aria-pressed=true]').waitFor()
  p=await page(390,844);await p.goto(url+saved);await p.locator('#figure output').first().waitFor()
  assert.ok(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth&&document.querySelector('#figure').scrollWidth<=document.querySelector('#figure').clientWidth))
  await shot(p,'phone');assert.deepEqual(p.errors,[])
  console.log('figures in the reader: all checks passed')
 }finally{await browser.close();server.kill()}
}
main().catch(e=>{console.error(e);process.exit(1)})
