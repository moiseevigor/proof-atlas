const {chromium}=require('playwright')
const {spawn}=require('node:child_process')
const assert=require('node:assert/strict')
const base=process.env.ATLAS_URL || 'http://127.0.0.1:18918/'
// The reader imports many modules at once. Avoid dropping requests on a short listen queue.
const serve = `
from http.server import ThreadingHTTPServer, SimpleHTTPRequestHandler
ThreadingHTTPServer.request_queue_size = 128
ThreadingHTTPServer(("127.0.0.1",18918), SimpleHTTPRequestHandler).serve_forever()
`
const server=process.env.ATLAS_URL ? null : spawn('python',['-c',serve],{cwd:'build/pages',stdio:'ignore'})

async function check(){
  const browser=await chromium.launch(process.env.CHROME?{channel:'chrome'}:{})
  try{
    const page=await browser.newPage()
    page.setDefaultTimeout(30000)
    const errors=[]
    page.on('pageerror',e=>errors.push(e.message))
    page.on('response',r=>{if(r.status()>=400)errors.push(r.status()+' '+r.url())})
    await page.goto(base)
    const bistro='https://bistroresearch.com/'
    for(const url of [base,base+'gallery/']){
      await page.goto(url)
      assert.deepEqual(await page.locator('.bistroLinks a').evaluateAll(nodes=>nodes.map(a=>a.href)),
        ['contribute#projects','projects','p/proof-atlas'].map(path=>bistro+path))
    }
    await page.goto(base)
    const preview=await page.locator('.preview .entry,.preview .study').evaluateAll(nodes=>nodes.map(a=>a.href))
    await page.getByText('Gallery',{exact:true}).click()
    await page.waitForSelector('.shelf')
    const links=await page.locator('.entry').evaluateAll(nodes=>nodes.map(a=>a.href))
    const studies=await page.locator('.study').evaluateAll(nodes=>nodes.map(a=>a.href))
    assert.equal(links.length,3)
    assert.equal(studies.length,4)
    assert.deepEqual(preview,[...links,...studies])
    const navigation = () => page.locator('header a, footer a').evaluateAll(nodes=>nodes.map(a=>[a.innerText,a.href]))
    await page.goto(base)
    const homeLinks = await navigation()
    for (const width of [1280,768,390,320]){
      await page.setViewportSize({width,height:830})
      for(const url of [base,base+'demo/',base+'gallery/',...links]){
        await page.goto(url)
        assert.deepEqual(await navigation(),homeLinks,url)
        assert.ok(await page.locator('body').evaluate(el=>el.classList.contains('atlas_landing')),url)
        assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width,url)
        assert.equal(await page.locator('link[rel=canonical]').getAttribute('href'),url.replace(base,'https://proofatlas.dev/'))
        if(url===base && process.env.BISTRO_SHOT)
          await page.locator('.bistro').screenshot({path:process.env.BISTRO_SHOT+width+'.png'})
        if(url===base && process.env.GALLERY_SHOT)
          await page.locator('.preview').screenshot({path:process.env.GALLERY_SHOT+width+'home.png'})
        if(url===base+'gallery/' && process.env.GALLERY_SHOT)
          await page.screenshot({path:process.env.GALLERY_SHOT+width+'.png',fullPage:true})
      }
    }
    for (const width of [1280,390]) {
      await page.setViewportSize({width,height:840})
      await page.goto(base+'gallery/')
      await page.locator('.research .primary').click()
      await page.waitForSelector('#articleReview[data-ready]')
      assert.equal(await page.getAttribute('#geometryTab','aria-pressed'),String(width>950))
      await page.waitForSelector('[data-fragment="proof-step-9"].chosenMark')
    }
    // Long declaration names should use the first line beside their disclosure marker.
    await page.setViewportSize({width:1074,height:820})
    await page.goto(base+'se2/#book=2&claim=29&id=1451&node=lean')
    const declaration = page.locator('#articleReview[data-ready] .pair[data-claim="29"] details[data-term="1451"][open] summary')
    await declaration.waitFor()
    assert.equal(await page.locator('#readerLoading').count(),0)
    assert.equal(await declaration.textContent(),'SE2Inverse.Separatrix.signed_region_chart_analytic')
    assert.ok(await declaration.evaluate(el => {
      const label = el.querySelector('span')
      return label.offsetTop - el.offsetTop < parseFloat(getComputedStyle(el).lineHeight)
        && el.scrollWidth <= el.clientWidth
    }))
    // With both panels docked the article should have equal gutters.
    await page.setViewportSize({width:1512,height:840})
    await page.click('#contentsTab')
    await page.waitForFunction(() => {
      const sheet = document.querySelector('#articleReview .sheets')
      const row = sheet.querySelector('.pair[data-claim="29"]')
      const paper = row.querySelector('.comparisonPaper').getBoundingClientRect()
      const lean = row.querySelector('.statements').getBoundingClientRect()
      const left = sheet.getBoundingClientRect().left
      const gap = lean.left - paper.right
      return gap > 0 && Math.abs(paper.left - left - gap) <= 1
        && Math.abs(left + sheet.clientWidth - lean.right - gap) <= 1
        && sheet.scrollWidth === sheet.clientWidth
    })
    await page.click('.outlineTabs button:last-child')
    await page.waitForSelector('#toc select')
    await page.click('.outlineTabs button:first-child')
    assert.ok(await page.locator('#toc .outlineScroll').evaluate(list =>
      list.getBoundingClientRect().top >= list.previousElementSibling.getBoundingClientRect().bottom))
    // Looking down on the pyramid places the root at the canvas center.
    await page.click('#geometryTab')
    await page.click('#edges')
    await page.waitForSelector('#dependencies .depCenter')
    await page.click('#expand')
    await page.click('#flat')
    const previousDependency = await page.textContent('.depCenter code')
    await page.locator('#graph').click()
    await page.waitForSelector('#space.large.dependenciesOpen .depCenter code',{timeout:3000})
    assert.equal(new URLSearchParams(new URL(page.url()).hash.slice(1)).get('node'),'root')
    assert.notEqual(await page.textContent('.depCenter code'),previousDependency)
    await page.goBack()
    await page.waitForFunction(name =>
      document.querySelector('#space.large.dependenciesOpen .depCenter code')?.textContent === name,
      previousDependency)
    await page.setViewportSize({width:1280,height:840})
    for(const url of links){
      await page.goto(url)
      const slug=new URL(url).pathname.split('/')[2]
      assert.deepEqual(await page.locator('.nextTask a').evaluateAll(nodes=>nodes.map(a=>a.href)),
        [bistro+'contribute?start='+slug+'&task=0#projects',bistro+'gallery/'+slug])
      const names=await page.locator('a[href$=".lean"]').allInnerTexts()
      const data=await page.request.get(url+'reader/atlas.json')
      assert.deepEqual((await data.json()).map(row=>row.name),names)
      await page.locator('a.readArticle').click()
      await page.waitForSelector('#articleReview[data-ready]')
      assert.equal(await page.locator('.pair').count(),slug==='collatz'?7:2)
      assert.equal(await page.getAttribute('#leanTab','aria-pressed'),'false')
      await page.click('#leanTab')
      await page.waitForSelector('.statements')
      await page.locator('.atlas_note').click()
      assert.equal(page.url(),url)
      for (const selector of ['a.read','a.comparison']){
        await page.goto(url)
        await page.locator(selector).click()
        console.log(page.url())
        await page.waitForSelector('#finder .termTree').catch(async error=>{
          console.log(errors,(await page.locator('body').innerText()).slice(0,490))
          throw error
        })
        assert.equal(await page.locator('.atlas_note').evaluate(a=>a.href),url)
        await page.locator('.atlas_return').click()
        assert.equal(page.url(),base+'gallery/')
      }
    }
    const orbitURL = base+'gallery/collatz/reader/'
    for (const width of [1280,390]) {
      await page.setViewportSize({width,height:900})
      await page.goto(orbitURL)
      await page.waitForSelector('#articleReview[data-ready]')
      const orbit = page.locator('.atlas_orbit')
      assert.equal(await orbit.evaluate(el=>el.scrollWidth<=el.clientWidth+1),true)
      const output = orbit.locator('output')
      assert.match(await output.innerText(),/Step 5 of 9.*16 ÷ 2 = 8/)
      await orbit.locator('input[type=range]').press('ArrowLeft')
      assert.match(await output.innerText(),/Step 4 of 9.*3 × 5/)
      for (const [n,total] of [[1,0],[21,7],[27,111],[32,5]]) {
        await orbit.getByRole('button',{name:String(n),exact:true}).click()
        assert.ok((await output.innerText()).includes('of '+total+' '))
      }
      await orbit.locator('input[type=number]').fill('85')
      await orbit.getByText('Trace',{exact:true}).click()
      assert.match(await output.innerText(),/Step 1 of 9/)
      const paths = await page.locator('.atlas_proofRoute').evaluateAll(links=>links.map(a=>a.href))
      assert.equal(paths.length,7)
      await orbit.getByText('Dependencies of the proof for 12').click()
      await page.getByText('Selected result',{exact:true}).first().waitFor()
      assert.match(await page.locator('body').innerText(),/twelveReachesOne/)
      for (const url of paths) {
        await page.goto(url)
        await page.waitForSelector('#finder .termTree')
        assert.equal(new URL(page.url()).hash,new URL(url).hash)
      }
    }
    // The same binder name h occurs in several branches. Check complete
    // occurrence paths, including after a reload and a change of viewport.
    await page.goto(base+'gallery/twin-primes/reader/#book=0&claim=0&mode=geometry&view=tree&id=0&route=value')
    const flow=page.locator('.proofFlow')
    const selected=()=>new URLSearchParams(new URL(page.url()).hash.slice(1)).get('route')
    async function inspect(button){
      const path=await button.getAttribute('data-route')
      await button.click()
      assert.equal(selected(),path)
      assert.equal(await page.locator('.termTree .active').getAttribute('data-route'),path)
    }
    const composition=flow.locator('.composition')
    const branch=label=>composition.locator('.flowBranches button').filter({has:page.locator('small').getByText(label,{exact:true})})
    await inspect(composition.locator('.premiseList button').filter({hasText:'Original proof'}))
    const split=selected()
    assert.equal(split,'value'+'/body'.repeat(6)+'/arg/body/body')
    for(let i=0;i<4;i++){
      await inspect(branch('Right'))
      assert.equal(selected(),split+'/arg/body'.repeat(i+1))
    }
    await inspect(branch('Left'))
    await inspect(composition.locator('.premiseList button').filter({hasText:'Elimination'}))
    assert.equal(selected(),split+'/arg/body'.repeat(4)+'/fn/arg/body/fn/fn/fn')
    await page.goto(base+'gallery/twin-primes/reader/#book=0&claim=0&mode=geometry&view=tree&id=0&route=value')
    await inspect(flow.getByRole('button',{name:/odd :/}))
    const odd=selected()
    await flow.getByText('Trace uses of odd').click()
    await flow.getByText('Go to use').click()
    await inspect(flow.locator('.flowSelection'))
    assert.equal(selected(),odd)
    await page.reload()
    await flow.locator('section:not(.composition) > .flowBranches:not([data-layout])').waitFor()
    for(let i=1;i<=5;i++){
      await inspect(flow.locator('section:not(.composition) > .flowBranches:not([data-layout]) > div').first().locator('button').first())
      assert.equal(await flow.locator('.flowBar span').last().innerText(),i+' / 5')
      if(i<5)await inspect(flow.getByRole('button',{name:'Next case split'}))
    }
    await page.reload()
    await page.setViewportSize({width:360,height:830})
    assert.equal(await flow.locator('.flowBar span').last().innerText(),'5 / 5')
    assert.ok(await flow.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
    await inspect(flow.locator('section:not(.composition) > .flowBranches:not([data-layout]) > div').last().locator('button').last())
    assert.match(await flow.locator('.flowCall').innerText(),/Eq.ndrec/)
    const transport=flow.locator('section').filter({hasText:'Equality transport'}).first()
    assert.equal(await transport.locator('.flowBar span').innerText().then(s=>s.split(' / ')[1]),'6')
    assert.equal(await transport.locator('button').filter({hasText:'Rule'}).getAttribute('data-route'),selected())
    await flow.locator('.flowCall summary').click()
    await inspect(flow.locator('.flowCall details button').first())
    await page.setViewportSize({width:1280,height:840})
    await page.goto(base+'gallery/collatz/reader/#book=0&claim=0&mode=geometry&view=tree&id=0&route=value')
    for(const width of [1280,360]){
      await page.setViewportSize({width,height:830})
      await inspect(branch('Successor'))
      assert.equal(selected(),'value/body/fn/arg/body/body/body')
      await page.reload()
      await inspect(composition.getByRole('button',{name:/Return to inference · Successor/}))
      assert.equal(selected(),'value/body')
      assert.ok(await composition.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
    }
    await page.setViewportSize({width:1280,height:840})
    // Follow the rewrite of the local step, then the split inside its proof.
    const splits=composition.locator('details').filter({has:page.locator('summary').filter({hasText:'Split occurrences'})})
    for(const width of [1280,360]){
      await page.setViewportSize({width,height:830})
      await inspect(branch('Successor'))
      const rewrites=composition.locator('details').filter({hasText:'Rewrite evidence · 3'})
      assert.match(await rewrites.textContent(),/walk.eq_2[\s\S]+half[\s\S]+Use ih/)
      await inspect(rewrites.getByRole('button',{name:/Remaining goal/}).first())
      assert.equal(selected(),'value/body/fn/arg/body/body/body/fn/fn/arg')
      await inspect(rewrites.getByRole('button',{name:/Open local proof/}))
      const half='value/body/fn/arg/body/body/value'
      assert.equal(selected(),half)
      assert.match(await splits.locator('summary').innerText(),/2 of 11 reached/)
      if(!await splits.evaluate(el=>el.open))await splits.locator('summary').click()
      await inspect(splits.getByRole('button',{name:/Decidable.casesOn/}))
      assert.equal(selected(),half+'/arg/arg')
      assert.equal(await splits.getByRole('button',{name:/Conditional · index only/}).count(),9)
      assert.ok(await composition.evaluate(el=>el.scrollWidth<=el.clientWidth+1))
      for(const [which,rule] of [['False','if_neg'],['True','if_pos']]){
        await inspect(branch(which))
        const evidence=composition.locator('details').filter({hasText:'Rewrite evidence · 1'})
        if(!await evidence.evaluate(el=>el.open))await evidence.locator('summary').click()
        await inspect(evidence.getByRole('button',{name:new RegExp(rule)}))
        assert.ok(await composition.locator(':scope > button[aria-current]').innerText().then(s=>s.includes(rule)))
        await inspect(splits.getByRole('button',{name:/Decidable.casesOn/}))
      }
      const paths=new Set()
      for(let j=0;j<9;j++){
        await inspect(splits.getByRole('button',{name:/Conditional · index only/}).nth(j))
        paths.add(selected())
      }
      assert.equal(paths.size,9)
      await inspect(splits.getByRole('button',{name:/Nat.recAux/}))
    }
    await page.setViewportSize({width:1280,height:840})
    await inspect(flow.getByRole('button',{name:/Induction hypothesis/i}))
    assert.equal(selected(),'value/body/fn/arg/body')
    assert.equal(await flow.getByRole('button',{name:/Inside successor branch/i}).getAttribute('data-route'),'value/body/fn/arg')
    assert.equal(await flow.getByText('Trace uses of ih').count(),1)
    // An expanded tree of this size cannot be materialized in a browser.
    await page.evaluate(async()=>{
      const {stepIndex}=await import('./proof-flow.js')
      const z={kind:[4,8],children:[[],[0,0,0]],payloads:[{name:'T'},{}],value:1}
      for(let i=2;i<=81;i++){
        z.kind.push(5)
        z.children.push([i-1,i-1])
        z.payloads.push({})
        z.value=i
      }
      const {locals}=stepIndex(z)
      if(locals.total!==2n**80n)throw Error('Shared occurrence count')
      for(const rank of [1n,123456789123456789n,locals.total]){
        if(locals.enclosing(locals.at(rank))!==rank)throw Error('Shared occurrence route')
      }
    })
    const checks=[
      ['44.52%', '38.73%','Common'], ['2.98','2.99','9'],
      ['Gap 4.10','Overlap 0.52','4'], ['0.2 °C','0.0 °C','3']
    ]
    for(const [index,url] of studies.entries()){
      console.log(url)
      await page.goto(url)
      await page.waitForSelector('#reader .prose')
      const panel=page.locator('.atlas_study')
      await panel.locator('summary').click()
      const start=index===2?'?start=hubble-tension&task=0':''
      assert.equal(await panel.locator('details a').first().getAttribute('href'),bistro+'contribute'+start+'#projects')
      assert.ok(await panel.locator('details p').isVisible())
      const [before,after,value]=checks[index]
      const result=panel.locator('output')
      assert.ok((await result.innerText()).includes(before),await result.innerText())
      if(index===0) await panel.locator('select').selectOption(value)
      else await panel.locator('input').fill(value)
      assert.ok((await result.innerText()).includes(after),await result.innerText())
      await panel.getByText('Inspect the original proof').click()
      await page.waitForSelector('#finder .termTree')
      const zip=await page.request.get(new URL('edition.zip',url).href)
      assert.equal(zip.status(),200)
      await page.locator('.atlas_return').click()
      assert.equal(page.url(),base+'gallery/')
    }
    const cubes=base+'gallery/sums-of-three-cubes/reader/#book=0&claim=0&mode=geometry&view=tree&id=0&route=value/fn/fn'
    for(const width of [1280,360]){
      await page.setViewportSize({width,height:800})
      for(const url of [cubes,cubes.replace('geometry','article'),...studies]){
        await page.goto(url)
        await page.waitForSelector('#reader .prose',{state:'attached'})
        if(await page.locator('#tools').isVisible())await page.keyboard.press('m')
        const back=page.locator('.atlas_return')
        assert.ok(await back.isVisible())
        assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width,url)
        if(process.env.GALLERY_SHOT && [cubes,studies[1]].includes(url))
          await page.screenshot({path:process.env.GALLERY_SHOT+width+(url===cubes?'tree':'study')+'.png'})
        await back.click()
        assert.equal(page.url(),base+'gallery/')
      }
    }
    const map=await page.request.get(base+'sitemap.xml')
    const urls=Array.from((await map.text()).matchAll(/<loc>(.*?)<\/loc>/g), match=>match[1])
    assert.deepEqual(urls,[base,base+'demo/',base+'gallery/',...links].map(url=>url.replace(base,'https://proofatlas.dev/')))
    assert.deepEqual(errors,[])
    console.log('Gallery links, proof terms, studies, layouts and sitemap passed')
  }finally{await browser.close()}
}
check().catch(e=>{console.error(e);process.exitCode=1}).finally(()=>server?.kill())
