// Isolate presentation on warm, checked articles. Control injection is test-only.
const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const zlib=require('node:zlib')
const fs=require('node:fs')
const cases=[[8897,1,7,1199],[8897,1,37,1440],[8898,0,12,175]]
const source=fs.readFileSync('src/proof_atlas/reader/public/continuous.js','utf8')
const control=source.replace('export function leanMarkup(source,numbered=false){',String.raw`export function leanMarkup(source,numbered=false){
 if(window.variant==='plain'||(!numbered&&window.variant==='previous'))return e(source)
 if(window.variant==='previous')return source.split('\n').map((line,i)=>{
  const text=e(line).replace(/\b(theorem|lemma|def|by|have|induction|with|exact|rfl|rw|apply|simp|constructor|omega)\b/g,'<b>$1</b>')
  return '<span class="sourceLine" data-row="'+(i+1)+'">'+text+'</span>'
 }).join('\n')`)
async function check(browser,width,[port,book,claim,id]){
 const p=await browser.newPage({viewport:{width,height:950},hasTouch:width<600})
 p.setDefaultTimeout(15000)
 const errors=[]
 p.on('pageerror',err=>errors.push(err.message))
 await p.route('**/continuous.js',r=>r.fulfill({contentType:'text/javascript',body:control}))
 const base='http://127.0.0.1:'+port+'/'
 await p.goto(base+'#book='+book+'&claim='+claim+'&id='+id+'&mode=geometry&view=read')
 if(width<600)await p.click('#modes [data-mode=lean]')
 await p.waitForSelector('#proof[data-ready]')
 const packet=JSON.parse(zlib.gunzipSync(await (await p.request.get(base+'terms/'+id+'.gz')).body()))
 await p.waitForTimeout(900)
 const modes=['plain','previous','color']
 for(let n=0;n<3;n++)for(const variant of [...modes.slice(n),...modes.slice(0,n)]){
  const row=await p.evaluate(async({variant,claim,text})=>{
   window.variant=variant
   const frame=()=>new Promise(requestAnimationFrame)
   const wait=async ready=>{
    const limit=performance.now()+8000
    while(!ready()){
     if(performance.now()>limit)throw Error('Missing source or comparison')
     await frame()
    }
    await frame();await frame()
   }
   const el=s=>document.querySelector(s)
   const click=s=>el(s).click()
   const now=()=>performance.now()
   const t=now()
   click('#proof [data-view=lean]')
   await wait(()=>el('#proof>pre')?.textContent===text)
   const sourceMs=Math.round(now()-t)
   const sourceNodes=el('#proof>pre').getElementsByTagName('*').length
   click('#proof [data-view=read]')
   await wait(()=>el('#proof [data-view=read].active'))
   const pre='#articleReview .pair[data-claim="'+claim+'"] pre'
   const boundary=text.search(/:=\s*by\b/)
   const prefix=boundary<0?text:text.slice(0,boundary).trimEnd()
   const start=now()
   click('#compare')
   await wait(()=>el('#articleReview [role=status]')?.textContent.includes('passages')&&el(pre)?.textContent===prefix)
   const compareMs=Math.round(now()-start)
   const compareNodes=el(pre).getElementsByTagName('*').length
   const sheet=el('.sheets'),gaps=[]
   let prev=now()
   for(let i=0;i<24;i++){
    sheet.scrollTop+=(claim===37?-1:1)*(i<12?1:-1)*60
    await frame()
    const time=now();gaps.push(time-prev);prev=time
   }
   click('#articleReview .done')
   await wait(()=>!el('#articleReview'))
   return {sourceMs,sourceNodes,compareMs,compareNodes,p95:Math.round(gaps.sort((a,b)=>a-b)[22]),chars:text.length}
  },{variant,claim,text:packet.lean})
  if(variant==='color')assert(row.compareNodes>0&&row.sourceNodes>0)
  console.log(JSON.stringify({width,id,variant,...row}))
 }

 await p.close()
 assert.deepEqual(errors,[])
}
;(async()=>{
 const b=await chromium.launch({channel:'chrome'})
 try{for(const width of [1480,390])for(const sample of cases)await check(b,width,sample)}
 finally{await b.close()}
})().catch(err=>{console.error(err);process.exitCode=1})