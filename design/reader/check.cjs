const {chromium}=require("playwright")
const assert=require("node:assert/strict")
const base=process.cwd()+'/build/reader-proposals/'
;(async()=>{
 const b=await chromium.launch({channel:'chrome'})
 try{
 for(const width of [1440,390,1024,320]){
 const p=await b.newPage({viewport:{width,height:900},deviceScaleFactor:width>1200?.75:1})
 p.setDefaultTimeout(2500)
 const errors=[]
 p.on('pageerror',err=>errors.push(err.message))
 const click=s=>p.locator(s).click()
 for(const view of ['paper','review','structure']){
 await p.goto('file://'+base+view+'.html')
 await p.waitForTimeout(180)
 assert.deepEqual(errors,[])
 if(width===1440||width===390)await p.screenshot({path:base+view+(width===390?'-mobile':'')+'.png'})
 assert.equal(await p.locator('article section').count(),8)
 assert(await p.evaluate(()=>document.body.scrollWidth<=innerWidth))
 if(view==='paper'){
 await p.mouse.move(1,270)
 await click('header [data-tool=coverage]')
 assert.equal(await p.locator('.badge:visible').count(),8)
 await click('header [data-tool=toc]')
 await click('#sections button:nth-child(5)')
 await click('header [data-tool=lean]')
 assert.match(await p.innerText('#review'),/have half/)
 await click('#level2')
 assert.match(await p.innerText('#review'),/Decidable.casesOn/)
 await click('#next')
 assert.match(await p.innerText('#review'),/Eq.mpr/)
 await p.keyboard.press('Escape')
 assert.equal(await p.locator('aside:visible,.badge:visible').count(),0)
 }
 if(view==='review'){
 await click('#expand')
 assert.equal(await p.locator('.line').count(),15)
 await click('#level0')
 assert.equal(await p.locator('.line').count(),0)
 await p.evaluate(()=>window.scrollTo(0,document.body.scrollHeight))
 await p.waitForSelector('#review :text("No Lean link")')
 }
 if(view==='structure'){
 for(let i=0;i<5;i++)await click('#out')
 const at=()=>p.locator('#plot [data-i="4"] circle').first().getAttribute('cx')
 const x=await at()
 const box=await p.locator('#plot').boundingBox()
 await p.mouse.move(box.x+40,box.y+55)
 await p.mouse.down()
 await p.mouse.move(box.x+110,box.y+100,{steps:6})
 await p.mouse.up()
 assert.notEqual(await at(),x)
 await click('#reset')
 await click('#plot [data-i="3"] circle:last-of-type')
 assert.match(await p.innerText('#caption'),/Base case/)
 await click('#term')
 assert.match(await p.innerText('#caption'),/value\/body/)
 await click('#inspect')
 assert.match(await p.innerText('#review'),/Eq.refl/)
 }
 assert.deepEqual(errors,[])
 }
 console.log(width,'passed')
 await p.close()
 }
 }finally{await b.close()}
})()
