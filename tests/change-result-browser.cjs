// Run after the exported records have been compiled, replayed and packed.
const {chromium}=require('playwright')
const {spawn,execFileSync}=require('node:child_process')
const {once}=require('node:events')
const assert=require('node:assert/strict')
const fs=require('node:fs')
const path=require('node:path')
const folder=fs.mkdtempSync('checked-')
async function run(browser){
 const server=spawn('python3',['-u','-m','http.server','0','--bind','127.0.0.1','--directory',folder],{stdio:['ignore','pipe','ignore']})
 const errors=[]
 try{
  const [line]=await once(server.stdout,'data')
  const base='http://127.0.0.1:'+String(line).match(/port (\d+)/)[1]+'/'
  for(const name of ['left','right','excluded','empty','precise']){
   const dir=path.join(folder,name)
   const source=dir+'-data'
   execFileSync('python3',['-m','zipfile','-e',name+'.zip',source])
   execFileSync('proof-atlas',['build',source,dir])
   const page=await browser.newPage()
   page.setDefaultTimeout(7500)
   page.on('pageerror',err=>errors.push(err.message))
   const url=base+name+'/#book=0&claim=0&mode=article'
   for(let i=0;i<3;i++){
    await page.goto(url)
    const details=page.locator('#reader details').filter({hasText:'How the argument maps to Lean'}).first()
    await details.waitFor()
    if(!await details.evaluate(el=>el.open))await details.locator('summary').first().click()
    const link=details.locator('dd').nth(i).locator('a[data-trace^="type/"]').first()
    const route=await link.getAttribute('data-trace')
    await link.click()
    await page.locator('#finder .termTree .active[data-route="'+route+'"]').waitFor()
    await page.locator('#proof .replay summary').filter({hasText:'Source recompiled'}).waitFor()
   }
   await page.close()
   console.log(name,'replay and three statement links passed')
  }
  assert.deepEqual(errors,[])
 }finally{server.kill()}
}
;(async()=>{
 const browser=await chromium.launch({channel:'chrome'})
 try{await run(browser)}finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
