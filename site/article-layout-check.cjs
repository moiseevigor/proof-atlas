const {chromium}=require('playwright')
const assert=require('node:assert/strict')
;(async()=>{
 const b=await chromium.launch({channel:'chrome'})
 try{
 for(const [port,book,claim,id] of [[8898,0,12,175],[8897,1,7,1199]])for(const width of [1480,390]){
 const p=await b.newPage({viewport:{width,height:950},hasTouch:width<600})
 p.setDefaultTimeout(15000)
 const errors=[]
 p.on('pageerror',err=>errors.push(err.message))
 await p.goto('http://127.0.0.1:'+port+'/#book='+book+'&claim='+claim+'&id='+id+'&mode=geometry&view=read')
 await p.waitForSelector('#reader .prose .katex')
 await p.waitForTimeout(900)
 const shot=async label=>{if(process.env.SHOT)await p.screenshot({path:process.env.SHOT+port+'-'+width+'-'+label+'.png'})}
 const click=s=>p.locator(s).first().click()
 await shot('article')
 await click('#coverage')
 await shot('coverage')
 const check=()=>p.evaluate(()=>{
  const legend=document.querySelector('#reader .legend')
  const labels=[...legend.children].filter(x=>x.offsetWidth).map(x=>x.getBoundingClientRect())
  const overlap=labels.some((x,i)=>labels.slice(i+1).some(y=>x.right+5>y.left&&x.left<y.right&&x.top<y.bottom&&y.top<x.bottom))
  return {overlap,page:document.documentElement.scrollWidth>innerWidth,legend:legend.scrollWidth>legend.clientWidth+1}
 })
 console.log(port,width,await check())
 assert.deepEqual(await check(),{overlap:false,page:false,legend:false})
 await click('#compare')
 await p.waitForFunction(()=>document.querySelector('#articleReview [role=status]')?.textContent.includes('passages'))
 await p.waitForTimeout(400)
 await shot('compare')
 const compare=await p.locator('.pair[data-claim="'+claim+'"] .prose').evaluate(el=>el.clientWidth)
 await p.keyboard.press('Escape')
 if(width<600)await click('#modes [data-mode=lean]')
 await click('#proof [data-view=lean]')
 await p.waitForSelector('#proof>pre')
 await p.waitForTimeout(350)
 await shot('source')
 const result=await p.evaluate(async compare=>{
  const {checkedFragment}=await import('./continuous.js')
  const books=await (await fetch('books.json')).json()
  const original=document.querySelector('#reader .prose')
  const stats={claims:0,displays:0,localScroll:0,unavailable:[],overflow:[]}
  const fixture=document.createElement('div')
  fixture.style.cssText='position:fixed;left:-5000px;top:0;visibility:hidden'
  document.body.append(fixture)
  const widths=new Set([compare,original.clientWidth])
  for(const [i,b] of books.entries())for(const [j,c] of b.claims.entries()){
   const key=i+'-'+j
   const data=await checkedFragment(b,c,key)
   if(data.problem){stats.unavailable.push(key);continue}
   stats.claims++
   const el=original.cloneNode(false)
   fixture.replaceChildren(el)
   el.innerHTML=data.fragment
   for(const w of widths){
    fixture.style.width=w+'px'
    const list=el.querySelectorAll('.katex-display')
    stats.displays+=list.length
    for(const node of list)if(node.scrollWidth>node.clientWidth+1)stats.localScroll++
    if(el.scrollWidth>el.clientWidth+2){
     const x=el.getBoundingClientRect().right
     const offending=Array.from(el.querySelectorAll('*')).find(n=>n.getBoundingClientRect().right>x+2&&!n.closest('.display'))
     stats.overflow.push([key,w,el.scrollWidth,offending?.className,offending?.textContent.slice(0,20)])
    }
   }
  }
  fixture.remove()
  return {...stats,widths:[...widths]}
 },compare)
 console.log(JSON.stringify(result))
 assert.deepEqual(errors,[])
 if(result.overflow.length||result.unavailable.length)process.exitCode=1
 await p.close()
 }
 }finally{await b.close()}
})().catch(err=>{console.error(err);process.exitCode=1})