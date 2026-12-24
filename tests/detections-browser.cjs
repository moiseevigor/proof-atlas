// Run beside the built prevalence and allocations sites.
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
  await page.goto(url+'#book=0&claim=3&mode=article')
  const panel=page.locator('[data-detections]')
  await panel.locator('input').first().waitFor()
  const counts=await panel.evaluate(host=>{
   const [a,b]=host.querySelectorAll('input')
   const totals=[0,0,0]
   for(let x=0;x<=81;x++)for(let y=0;y<=29;y++){
    a.value=x
    b.value=y
    a.dispatchEvent(new Event('input'))
    const i=Math.sign(x-y-52)+1
    totals[i]++
    const expected='Occupied plots · Site A '+(29+x)+'/110 '+['<','=','>'][i]+' Site B '+(81+y)+'/110'
    if(host.querySelector('[role=status]').textContent!==expected)throw Error(expected)
    const [m,w]=[...host.querySelectorAll('details li')].map(li=>li.textContent.match(/\d+/g).map(Number))
    if(m[0]+w[0]!==x||m[2]+w[2]!==y||m[0]>1||m[2]>20||w[0]>80||w[2]>9)throw Error('allocation')
   }
   return totals
  })
  assert.deepEqual(counts,[1995,30,435])
  for(const [i,n] of [0,51,52,53].entries()){
   await panel.locator('button').nth(i).click()
   assert.equal(await panel.locator('input').first().inputValue(),String(n))
   assert.equal(await panel.locator('input').nth(1).inputValue(),'0')
  }
  assert(await panel.evaluate(h=>h.scrollWidth<=h.clientWidth+1))
  const {paths}=JSON.parse(await panel.getAttribute('data-detections'))
  const certified=dir==='allocations'
  assert.equal(new Set(paths).size,certified?10:6)
  if(certified){
   const checked=await panel.evaluate(host=>{
    const [a,b,x,y]=host.querySelectorAll('input')
    const select=host.querySelector('select')
    let cases=0
    for(const j of [0,1]){
     select.value=j
     select.dispatchEvent(new Event('change'))
     for(const [slider,total,max,cap,other,col] of [[x,a,81,j?80:1,j?1:80,0],[y,b,29,j?9:20,j?20:9,2]]){
      for(let n=0;n<=max;n++){
       total.value=n
       total.dispatchEvent(new Event('input'))
       const values=Array.from({length:cap+1},(_,i)=>i).filter(k=>n-k>=0&&n-k<=other)
       if(+slider.min!==values[0]||+slider.max!==values.at(-1)||slider.disabled!==(values.length===1))throw Error('bounds')
       const result=host.querySelector('[role=status]').textContent
       for(const k of values){
        slider.value=k
        slider.dispatchEvent(new Event('input'))
        const rows=[...host.querySelectorAll('details li')].map(li=>li.textContent.match(/\d+/g).map(Number))
        if(rows[j][col]!==k||rows[1-j][col]!==n-k||host.querySelector('[role=status]').textContent!==result)throw Error('changed total')
        cases++
       }
      }
     }
    }
    return cases
   })
   assert.equal(checked,2*(2*81+21*10))
  }
  for(const [i,path] of paths.entries()){
   if(i>=6)await panel.locator('select').selectOption(String((i-6)%2))
   const popup=page.waitForEvent('popup')
   const pos=i>=6?Math.floor((i-6)/2):i+(certified?2:0)
   await panel.locator('a').nth(pos).click()
   const tree=await popup
   await tree.locator('#finder .termTree button.active[data-route="'+path+'"]').waitFor()
   await tree.close()
  }
  const editions=JSON.parse(fs.readFileSync(dir+'/read/editions.json'))
  const original=fs.readFileSync(dir+'/read/0-3.html','utf8')
  const body=certified?original.replace(paths[6],paths[7]):original.replace('first&quot;: 52','first&quot;: 53')
  assert(body!==original)
  editions['0-3'].html=require('node:crypto').createHash('sha256').update(body).digest('hex')
  await page.route('**/read/editions.json',r=>r.fulfill({json:editions}))
  await page.route('**/read/0-3.html',r=>r.fulfill({body}))
  await page.reload()
  await page.locator('[data-detections][role=alert]').waitFor()
  assert.equal(await panel.locator('input').count(),0)
  assert.deepEqual(errors,[])
  console.log(dir,counts,paths.length,'Lean destinations, allocations, presets and tampering checked')
 }finally{await page.close();server.kill()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const dir of process.argv.slice(2).length?process.argv.slice(2):['site'])await run(browser,dir)}
 finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
