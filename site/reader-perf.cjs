// Run against the local SE(2) walkthrough. Only measurements go to stdout.
const {chromium}=require('playwright')
const base=process.env.ATLAS_URL||'http://127.0.0.1:8897/'
const cases=[[1440,0,1647],[390,0,1647],[1440,7,1199],[1440,37,1440]]
async function measure(browser,[width,claim,id]){
 if(process.env.PHONE)width=390
 const page=await browser.newPage({viewport:{width,height:900},hasTouch:width<500})
 page.setDefaultTimeout(60000)
 page.on('pageerror',err=>console.error(err.message))
 let packets=0
 page.on('request',req=>{if(req.url().includes('/terms/'))packets++})
 await page.addInitScript(()=>{
  window.stalls=[]
  new PerformanceObserver(list=>stalls.push(...list.getEntries().map(e=>e.duration))).observe({type:'longtask',buffered:true})
 })
 await page.goto(base+'#book=1&claim='+claim+'&mode=geometry&view=read&id='+id+(claim?'':'&layout=paper'))
 await page.waitForFunction(()=>document.querySelector('#reader .prose')?.textContent.length>20)
 const ready=await page.evaluate(()=>Math.round(performance.now()))
 await page.waitForTimeout(2500)
 if(process.env.SHOT)await page.screenshot({path:process.env.SHOT+width+'-'+id+'.png'})
 const stats=await page.evaluate(async claim=>{
  const stream=document.querySelector('#stream')
  const measure=async fn=>{
   const t=performance.now()
   fn()
   await new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(resolve)))
   return Math.round(performance.now()-t)
  }
  const visible=[...document.querySelectorAll('header button,header select,#reading>.bar>*')].filter(e=>e.getClientRects().length).length
  const dom=document.getElementsByTagName('*').length
  const toggle=await measure(()=>document.querySelector('#coverage').click())
  const gaps=[]
  let t=performance.now()
  for(let n=0;n<60;n++){
   stream.scrollTop+=(claim===37?-1:1)*(n<30?1:-1)*60
   await new Promise(requestAnimationFrame)
   const now=performance.now()
   gaps.push(Math.round(now-t));t=now
  }
  await new Promise(resolve=>setTimeout(resolve,450))
  return {visible,dom,toggle,p95:gaps.sort((a,b)=>a-b)[56],maxGap:gaps.at(-1),blocked:Math.round(stalls.reduce((a,b)=>a+b-50,0)),worst:Math.round(Math.max(0,...stalls))}
 },claim)
 const before=packets
 const start=Date.now()
 await page.locator('#compare').click()
 await page.waitForFunction(()=>document.querySelector('#articleReview [role=status]')?.textContent.includes('passages'))
 await page.evaluate(()=>new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(resolve))))
 const compare=Date.now()-start
 const reviewDOM=await page.evaluate(()=>document.getElementsByTagName('*').length)
 console.log(JSON.stringify({width,id,ready,...stats,packets:before,compare,reviewDOM}))
 await page.close()
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{
  const repeat=Number(process.env.REPEATS||1)
  if(process.env.MASSIVE){
   for(let i=0;i<repeat;i++)
    for(const sample of cases.slice(2))await measure(browser,sample)
  }else{
   for(const sample of cases)await measure(browser,sample)
   for(let i=1;i<repeat;i++)await measure(browser,cases[0])
  }
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
