// Each argument is a comparison site produced by compare-link --site.
const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const {createInterface}=require('node:readline')
const assert=require('node:assert/strict')
const fs=require('node:fs')

async function test(browser,site){
  const server=spawn('python3',['-u','-c',`
from http.server import ThreadingHTTPServer,SimpleHTTPRequestHandler
ThreadingHTTPServer.request_queue_size=128
with ThreadingHTTPServer(('127.0.0.1',0), SimpleHTTPRequestHandler) as server:
 print('port',server.server_port)
 server.serve_forever()
`],{cwd:site,stdio:['ignore','pipe','ignore']})
  const page=await browser.newPage({viewport:{width:320,height:780}})
  const errors=[]
  page.setDefaultTimeout(10000)
  page.on('pageerror',e=>errors.push(e.message))
  try{
    const {value:line}=await createInterface({input:server.stdout})[Symbol.asyncIterator]().next()
    const url='http://127.0.0.1:'+String(line).match(/port (\d+)/)[1]+'/'
    await page.goto(url)
    await page.locator('details').evaluateAll(nodes=>nodes.forEach(n=>n.open=true))
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
    const data=JSON.parse(fs.readFileSync(site+'/comparison.json'))
    if(data.definitions?.cases){
      const cases=data.definitions.cases
      const answers=page.locator('details').filter({has:page.getByText('Check this input',{exact:true})})
      assert.equal(await answers.count(),cases.length)
      for(const [i,row] of cases.entries()){
        const group=answers.nth(i)
        const title=group.locator('summary')
        await title.click()
        assert.equal(await group.locator('h3').isVisible(),false)
        await title.click()
        assert.equal(await group.locator('h3').innerText(),row.changed?'Different answers':'Same answer')
        for(const [side,label] of [['before','Original'],['after','Candidate']]){
          const result=row[side].holds?'Holds':'Does not hold'
          assert.ok(await group.getByText(label+' · '+result,{exact:true}).isVisible())
        }
      }
    }
    const expected=[]
    for(const side of ['before','after']){
      const entry=data[side]
      if(entry)for(const key of ['link','occurrence'])if(entry[key])expected.push(side+'/'+entry[key])
    }
    for(const diff of Object.values(data.differences||{}))if(diff)for(const side of ['before','after'])expected.push(side+'/'+diff[side])
    if(data.definitions){
      for(const side of ['before','after']){
        for(const row of Object.values(data.definitions[side].records))expected.push(side+'/'+row.link)
      }
    }
    const links=await page.locator('nav a').evaluateAll(nodes=>nodes.map(n=>n.getAttribute('href')))
    assert.deepEqual([...links].sort(),expected.sort())
    await page.setViewportSize({width:1440,height:940})
    for(const [i,link] of links.entries()){
      await page.locator('details').evaluateAll(nodes=>nodes.forEach(n=>n.open=true))
      await page.locator('nav a').nth(i).click()
      try{await page.getByText(/Citation matched/).first().waitFor()}
      catch(error){
        console.error(site,i,page.url(),errors, (await page.locator('body').innerText()).slice(0,600))
        throw error
      }
      const route=new URLSearchParams(link.split('#')[1]).get('route')
      if(route)await page.locator('#finder .termTree button.active[data-route="'+route+'"]').waitFor()
      await page.goBack()
      await page.locator('article').waitFor()
    }
    if(data.before.name==='pairFloor'){
      assert.notEqual(data.before.occurrence,data.after.occurrence)
      await page.goto(url+'after/'+data.before.occurrence)
      await page.locator('#citationNotice[role=alert]').waitFor()
      await page.goto(url+'after/'+data.after.occurrence)
      await page.getByText(/Citation matched/).first().waitFor()
      await page.getByRole('button',{name:'Cite this step'}).click()
      assert.equal(await page.getByLabel('Citation URL').inputValue(),url+'after/'+data.after.occurrence)
      await page.route('**/lean/Sensor.lean',r=>r.fulfill({body:'def sensorFloor : Nat := 7'}))
      await page.reload()
      await page.locator('#citationNotice[role=alert]').waitFor()
    }
    assert.deepEqual(errors,[])
    console.log(site,links.length,'pinned comparison targets opened')
  }finally{await page.close();server.kill()}
}
async function run(){
 const browser=await chromium.launch({channel:'chrome'})
 try{for(const site of process.argv.slice(2))await test(browser,site)}finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
