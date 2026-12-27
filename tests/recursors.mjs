import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {gunzipSync} from 'node:zlib'
import {createHash} from 'node:crypto'
import {rewriteTrail,splitCoverage,arithmeticTree,formula,certificate,composition,stepIndex,strategy,preview} from '../src/proof_atlas/reader/public/proof-flow.js'
import {catalogue} from '../src/proof_atlas/reader/public/recursors.js'
import {follow} from '../src/proof_atlas/reader/public/term.js'

function call(name,n){
 const z={kind:[4],payloads:[{name}],children:[[]],value:0}
 for(let i=0;i<n;i++){
  z.kind.push(9,5)
  z.payloads.push({value:i},{})
  z.children.push([],[z.value,z.value+1])
  z.value+=2
 }
 return z
}
const slots=r=>[r.major,...r.branches.map(b=>b[0])]
assert.equal(new Map(catalogue).size,catalogue.length)
for(const [name,[arity,major,branches]] of catalogue){
 const key=branches.length>1?'cases':'reductions'
 assert.equal(stepIndex(call(name,arity-1))[key].total,0n)
 const z=call(name,arity+1)
 const index=stepIndex(z)
 assert.equal(index[key].total,1n)
 assert.equal(index[key].at(1n),'value/fn')
 const positions=slots(index.ruleAt(z.value-2))
 const exact=call(name,arity)
 const root=composition(exact,1536,stepIndex(exact)).rows[0]
 assert.equal(root.name,name)
 assert.deepEqual(root.edges.map(e=>e.path),positions.map(i=>'value'+'/fn'.repeat(arity-1-i)+'/arg'))
 const applied=composition(z,1536,index)
 assert.equal(applied.rows[0].elimination,undefined)
 assert.equal(applied.rows[1].route,'value/fn')
 assert.equal(applied.rows[1].name,name)
 assert.equal(new Set(positions).size,branches.length+1)
 for(const i of positions)assert.ok(i>=0&&i<arity&&Number.isInteger(i))
}
assert.equal(stepIndex(call('Unknown.casesOn',6)).cases.total,0n)
for(const [name,n,expected] of [
 ['List.Perm.rec',9,[8,2,3,4,5]],['Ordering.casesOn',5,[1,2,3,4]],
 ['Nat.recOn',4,[1,2,3]],['False.elim',2,[1]],['Eq.ndrec',6,[5,3]]
]){
 const z=call(name,n)
 assert.deepEqual(slots(stepIndex(z).ruleAt(z.value)),expected)
}
for(const [name,n,roles] of [['List.casesOn',5,['input','input']],['List.rec',5,['input','input','ih']],
 ['Nat.casesOn',4,['input']],['Nat.rec',4,['input','ih']]]){
 const z=call(name,n)
 assert.deepEqual(stepIndex(z).ruleAt(z.value).branches[1][2],roles)
}
// A branch with a binder keeps both the lambda and the exact body.
const split=call('Or.casesOn',6)
const right=split.children[split.value][1]
split.kind.push(0,6)
split.payloads.push({index:0},{binderName:'h'})
split.children.push([],[right,split.kind.length-2])
split.children.push([split.children[split.value][0],split.kind.length-1])
split.payloads.push({})
split.value=split.kind.push(5)-1
const proof=composition(split,1536,stepIndex(split))
assert.deepEqual(proof.rows[0].edges.at(-1),{role:'Right',path:'value/arg',target:'value/arg/body'})
assert.equal(proof.rows.at(-1).edges[0].path,'value/arg')
assert.equal(composition(split,1,stepIndex(split)).truncated,true)
assert.equal(composition(split).rows.length,1)
// A shared proof argument retains a distinct occurrence in each premise.
const chain=call('Eq.trans',6)
chain.children[chain.value][1]=chain.children[chain.value-2][1]
const tree=composition(chain)
assert.deepEqual(tree.rows.map(r=>r.route),['value','value/fn/arg','value/arg'])
assert.equal(tree.rows[0].edges[0].path,'value/fn/fn/fn/arg')
assert.equal(composition(chain,1).truncated,true)
for(const n of [5,7])assert.equal(composition(call('Eq.trans',n)).rows[0].title,undefined)
assert.equal(composition(call('Unknown.intro',4)).rows[0].title,undefined)
// Structural fixture, independent of the private Lean packets.
function sumFixture(reverse=false,factors=false,shape){
 const z={kind:[],children:[],payloads:[]}
 function put(kind,payload,children=[]){
  z.kind.push(kind)
  z.children.push(children)
  return z.payloads.push(payload)-1
 }
 function app(name,...args){
  let i=put(4,{name})
  for(const a of args)i=put(5,{},[i,a])
  return i
 }
 const t=app('Real'),inst=app('inst')
 function n(value){
  const literal=put(9,{value:String(value),literalKind:'natVal'})
  const nat=app('OfNat.ofNat',app('Nat'),literal,app('instOfNatNat',literal))
  const dict=value===0?app('Zero.toOfNat0',t,app('Real.instZero')):
   value===1?app('One.toOfNat1',t,app('Real.instOne')):
   app('instOfNatAtLeastTwo',t,literal,app('Real.instNatCast'),
    app('Nat.instAtLeastTwoHAddOfNat',nat,app('Nat.instNeZeroSucc',nat)))
  return app('OfNat.ofNat',t,literal,dict)
 }
 const zero=n(0),x=n(2),y=n(3)
 const op=(name,a,b)=>{
  const prefix=name.split('.')[0]
  return app(name,t,t,t,app('inst'+prefix,t,app('Real.inst'+prefix.slice(1))),a,b)
 }
 if(factors){
  const diff=op('HSub.hSub',n(1234),n(123))
  const ref=put(0,{index:0})
  if(typeof factors==='string'){
   // Two outer variables deliberately have identical printed names.
   const variable=put(0,{index:reverse?2:3})
   const shifted=op('HSub.hSub',variable,n(1))
   let weight=variable
   if(shape==='collect')weight=op('HAdd.hAdd',n(3),op('HMul.hMul',n(2),shifted))
   if(shape==='zero')weight=op('HSub.hSub',variable,variable)
   if(shape==='square'||shape==='strict'){
    const expanded=op('HSub.hSub',op('HMul.hMul',variable,variable),op('HMul.hMul',n(2),variable))
    weight=op('HAdd.hAdd',expanded,n(shape==='square'?1:2))
   }
   const product=op('HMul.hMul',weight,diff)
   const body=app('terms',app('proof',product,ref),app('proof',zero,inst))
   const binder=put(6,{binderName:'contra'},[inst,body])
   const goal=app('le_of_not_gt',t,inst,n(123),n(1234),binder)
   const hypothesis=app(factors,t,app('Real.inst'+factors.slice(0,2)),zero,put(0,{index:1}))
   const h=put(6,{binderName:'h'},[hypothesis,goal])
   const inner=put(6,{binderName:'x'},[t,h])
   z.value=put(6,{binderName:'x'},[t,inner])
   const root='value/body/body/body',route=root+'/arg/body'
   const terms=['/fn/arg','/arg'].map((suffix,i)=>({
    number:i+1,sign:'≤',expr:route+suffix+'/fn/arg',proof:route+suffix+'/arg'
   }))
   return strategy(z,{rows:[{route:root}]},{route,terms}).factor
  }
  const first=app('proof',op('HMul.hMul',n(5),diff),ref)
  const other=reverse?op('HSub.hSub',n(123),n(1234)):diff
  const second=app('proof',op('HMul.hMul',other,other),ref)
  const body=app('terms',first,second,app('proof',zero,inst))
  const binder=put(6,{name:'h'},[inst,body])
  z.value=app('le_of_not_gt',t,inst,n(123),n(1234),binder)
  const route='value/arg/body'
  const terms=['/fn/fn/arg','/fn/arg','/arg'].map((suffix,i)=>({
   number:i+1,sign:'≤',expr:route+suffix+'/fn/arg',proof:route+suffix+'/arg'
  }))
  return strategy(z,{rows:[{route:'value'}]},{route,terms}).factor
 }
 const sum=op('HAdd.hAdd',x,y)
 const lt=app('LT.lt',t,app('Real.instLT'),sum,zero)
 const add=app('Mathlib.Tactic.Linarith.add_lt_of_le_of_neg',t,inst,inst,inst,
  reverse?x:y,reverse?y:x,zero,app('hx'),app('hy'))
 const rewrite=app('Eq.mp',lt,app('Goal'),app('Identity'),add)
 z.value=app('Mathlib.Tactic.Linarith.lt_irrefl',t,inst,zero,rewrite)
 return z
}
const example=sumFixture()
const balance=certificate(example,'value')
assert.deepEqual(balance.terms.map(t=>t.sign),['≤','<'])
assert.deepEqual(balance.terms.map(t=>example.payloads[follow(example,t.proof).node].name),['hx','hy'])
assert.equal(certificate(sumFixture(true),'value'),undefined)

const shared=call('Or.casesOn',6)
for(let i=0;i<64;i++){
 shared.children.push([shared.value,shared.value])
 shared.kind.push(5)
 shared.value++
}
const huge=stepIndex(shared).cases
assert.equal(huge.total,2n**64n)
assert.equal(huge.at(huge.total),'value'+'/arg'.repeat(64))
assert.equal(huge.enclosing(huge.at(huge.total)),huge.total)
console.log(catalogue.length,'generated rules passed')
// A second copy stays in the multiplier. Reversing the subtraction must
// prevent this exact syntactic match.
const repeated=sumFixture(false,true)
assert.equal(repeated.expression,'(1234 − 123) × (5 + (1234 − 123))')
assert.equal(new Set(repeated.weights.map(w=>w.path)).size,2)
assert.equal(sumFixture(true,true),undefined)
assert.equal(sumFixture(false,'LT.lt').witness.strict,true)
assert.equal(sumFixture(false,'LE.le'),undefined)
assert.equal(sumFixture(true,'LT.lt'),undefined)
const recovered=sumFixture(false,'LT.lt','collect').witness
assert.equal(recovered.normalized,true)
assert.equal(recovered.strict,true)
assert.equal(sumFixture(true,'LT.lt','collect'),undefined)
assert.equal(sumFixture(false,'LT.lt','zero'),undefined)
// (x-1)^2 can vanish at positive x. Adding one makes division safe.
assert.equal(sumFixture(false,'LT.lt','square'),undefined)
assert.equal(sumFixture(false,'LT.lt','strict').witness.children[0].children[1].derived,true)
const fixture=i=>JSON.parse(readFileSync(new URL('./semantic-fixtures/'+i+'.json',import.meta.url)))
assert.equal(formula(fixture(0),'type/body/fn/arg'),'(((−(x)) ^ 2) + (x ^ 2))')
assert.equal(formula(fixture(1),'type/fn/arg'),'(((−(1)) ^ 2) + (1 ^ 2))')
assert.equal(arithmeticTree(fixture(2),'type/fn/arg'),undefined)
assert.equal(formula(fixture(2),'type/fn/arg'),'…')
assert.equal(formula(fixture(3),'type/fn/arg'),'(2 × 3)')
// Compare result-directed traversal to the independent whole-term index.
// Wrappers and proof positions are exact. Never descend into an id type argument.
for(const [name,n] of [['id',2],['if_pos',6],['if_neg',6],['Decidable.byContradiction',3],['Eq.refl',2]]){
 for(const arity of [n-1,n,n+1]){
  const z=call(name,arity)
  const {rows}=composition(z,1536,stepIndex(z))
  assert.equal(rows[0].name,arity===n?name:undefined)
  if(name==='id'&&arity===n)assert.deepEqual(rows.map(r=>r.route),['value','value/arg'])
 }
}
for(const [module,count,splits,transports] of [['Collatz',39,2,0],['Twins',52,5,6]]){
 const z=JSON.parse(gunzipSync(readFileSync(new URL('../site/editions/'+module+'.json.gz',import.meta.url)))).packet
 const index=stepIndex(z)
 const {rows,truncated}=composition(z,1536,index)
 assert.equal(truncated,false)
 assert.equal(rows.length,count)
 const found=rows.filter(r=>r.elimination)
 assert.equal(found.filter(r=>r.name==='Eq.ndrec').length,transports)
 assert.equal(found.length,splits+transports)
 for(const row of found){
  const group=row.name==='Eq.ndrec'?index.reductions:index.cases
  assert.equal(group.at(group.enclosing(row.route)),row.route)
  for(const edge of row.edges){
   assert.ok(edge.target===edge.path||edge.target.startsWith(edge.path+'/'))
   assert.ok(rows.some(r=>r.route===edge.target))
   follow(z,edge.target)
  }
 }
 if(module==='Twins'){
  assert.equal(index.cases.total,5n)
  assert.equal(index.reductions.total,6n)
 }else{
  const byRoute=new Map(rows.map(r=>[r.route,r]))
  const trail=rewriteTrail(byRoute,byRoute.get('value/body/fn/arg/body/body/body'))
  assert.deepEqual(trail.map(r=>r.reason.title||r.reason.opaque),['walk.eq_2','Use local fact half','Use ih'])
  const half='value/body/fn/arg/body/body/value'
  assert.equal(trail[1].definition.path,half)
  assert.equal(trail[2].reason.edges[0].path,'value/body/fn/arg/body')
  const decision=byRoute.get(half+'/arg/arg')
  assert.equal(decision.name,'Decidable.casesOn')
  const coverage=splitCoverage(z,index,rows)
  assert.equal(coverage.count,2)
  assert.deepEqual(coverage.samples.filter(s=>s.reached).map(s=>s.name),['Nat.recAux','Decidable.casesOn'])
  const rest=coverage.samples.filter(s=>!s.reached)
  assert.equal(rest.length,9)
  assert.ok(rest.every(s=>s.name==='ite'&&s.route.startsWith(decision.route+'/')))
  assert.equal(new Set(rest.map(s=>s.route)).size,9)
  assert.equal(new Set(rest.map(s=>s.node)).size,1)
  // These suffixes are from the fixed compiled packet. One motive and four
  // positions per branch, independent of the order used by the index.
  const inside=['/fn/fn/fn/arg/body/fn/arg']
  for(const branch of ['/fn/arg/body','/arg/body']){
   for(const suffix of ['/fn/fn/fn/arg/fn/arg','/fn/arg/fn/arg/fn/arg/fn/arg',
      '/fn/arg/arg/fn/fn/fn/arg/arg','/fn/arg/arg/fn/arg/fn/fn/fn/arg']){
    inside.push(branch+suffix)
   }
  }
  assert.deepEqual(rest.map(s=>s.route),inside.map(s=>decision.route+s))
  assert.equal(rows.filter(r=>!r.title).length,5)
  for(const [j,name] of ['if_neg','if_pos'].entries()){
   const branch=decision.edges[j+1]
   const evidence=rewriteTrail(byRoute,byRoute.get(branch.target))[0].reason
   assert.equal(evidence.name,name)
   const use=byRoute.get(evidence.edges[1].target)
   assert.equal(use.edges[0].path,branch.path)
  }
  assert.equal(rows.filter(r=>r.opaque?.startsWith('powersReachOne._proof_')).length,2)
  assert.equal(index.cases.total,11n)
  assert.equal(rows[0].name,'Nat.recAux')
  assert.deepEqual(rows[0].edges.map(e=>e.target),['value/body/arg','value/body/fn/fn/arg','value/body/fn/arg/body/body/body'])
 }
}
if(!process.argv[2])process.exit(0)

const read=path=>readFileSync(process.argv[2]+path)
const hash=data=>createHash('sha256').update(data).digest('hex')
const raw=read('/public/data/proof-atlas/goedel-sample-manifest.js').toString()
assert.equal(hash(raw),'12aa51e78c3758a1dd23aa9b3bbec66934c163e7d4c8b6034ad0c1bd3520e3d1')
const rows=JSON.parse(raw.slice(raw.indexOf('=')+1).trim().replace(/;$/,'')).edition.declarations
// Separate oracle for the forms in this pinned sample. Walk backwards from
// applications and propagate path multiplicities down from the proof root.
const expected=new Map([['Or.casesOn',[6,3,4,5]],['Eq.ndrec',[6,5,3]],['False.elim',[2,1]]])
const totals={}
let proofs=0,nodes=0,expanded=0,covered=0,links=0,ms=0
for(const d of rows.filter(d=>d.kind==='theorem'&&d.bodyAvailable)){
 const bytes=gunzipSync(read(d.indexFile))
 assert.equal(hash(bytes),d.indexSha256)
 const z=JSON.parse(bytes)
 ;[z.type,z.value]=z.roots
 const start=performance.now()
 const {cases,reductions,ruleAt}=stepIndex(z)
 ms+=performance.now()-start
 const weight=Array(z.kind.length).fill(0n)
 weight[z.value]=1n
 let count=0n
 for(let i=z.value;i>=0;i--){
  if(!weight[i])continue
  for(const c of z.children[i])weight[c]+=weight[i]
  let head=i
  const args=[]
  while(z.kind[head]===5){
   args.push(z.children[head][1])
   head=z.children[head][0]
  }
  const name=z.payloads[head].name
  if(z.kind[head]!==4||expected.get(name)?.[0]!==args.length){
   assert.ok(!ruleAt(i),name)
   continue
  }
  assert.equal(ruleAt(i).name,name)
  count+=weight[i]
  totals[name]=(totals[name]||0)+Number(weight[i])
 }
 assert.equal(count,cases.total+reductions.total)
 assert.equal(weight.reduce((a,b)=>a+b),BigInt(d.proofOccurrences))
 for(const navigation of [cases,reductions])for(let i=1n;i<=navigation.total;i++){
  const path=navigation.at(i)
  assert.equal(navigation.enclosing(path),i)
  const {node}=follow(z,path)
  const rule=ruleAt(node)
  const args=[]
  let head=node
  while(z.kind[head]===5){
   args.unshift(z.children[head][1])
   head=z.children[head][0]
  }
  assert.deepEqual([args.length,...slots(rule)],expected.get(z.payloads[head].name))
  for(const slot of slots(rule)){
   const route=path+'/fn'.repeat(rule.arity-1-slot)+'/arg'
   assert.equal(follow(z,route).node,args[slot])
   links++
  }
 }
 proofs++
 nodes+=z.kind.length
 expanded+=Number(d.proofOccurrences)
 if(count)covered++
 console.log(d.name,d.proofOccurrences,String(count))
}
console.log({proofs,nodes,expanded,covered,totals,links,indexMs:Math.round(ms),peakKiB:process.resourceUsage().maxRSS})

// Exercise the actual reader component at phone width, with no external server.
async function testBrowser(browser){
 const page=await browser.newPage({viewport:{width:360,height:800}})
 await page.route('**/*',route=>{
  const file=new URL(route.request().url()).pathname.slice(1)
  if(!file)return route.fulfill({contentType:'text/html',body:'<link rel="stylesheet" href="/style.css"><div class="se2_atlas"><details open class="proofFlow"></details></div>'})
  if(file==='proof.json')return route.fulfill({contentType:'application/json',body:packet})
  return route.fulfill({path:'src/proof_atlas/reader/public/'+file})
 })
 let packet,rendered=0,squareClicks=0,proofViews=0
 await page.goto('http://localhost/')
 for(const d of rows.filter(d=>d.kind==='theorem'&&d.bodyAvailable)){
  packet=gunzipSync(read(d.indexFile))
  assert.equal(hash(packet),d.indexSha256)
  const result=await page.evaluate(async()=>{
   const {proofFlow,stepIndex}=await import('/proof-flow.js')
   const {readerInputs}=await import('/inputs.js')
   const {follow}=await import('/term.js')
   const z=await (await fetch('/proof.json',{cache:'no-store'})).json()
   ;[z.type,z.value]=z.roots
   const host=document.querySelector('details')
   const show=proofFlow(host,z,readerInputs(z,''),path=>show(path))
   show('value')
   const index=stepIndex(z)
   let checked=0
   for(const group of [index.cases,index.reductions]){
    for(let i=1n;i<=group.total;i++){
     const path=group.at(i)
     show(path)
     const rule=index.ruleAt(follow(z,path).node)
     const panel=[...host.querySelectorAll('button[aria-current]')].find(b=>b.querySelector('small')?.textContent==='Rule')?.closest('section')
     if(!panel)throw Error('Missing rule '+path)
     const targets=new Set([...panel.querySelectorAll('button[data-route]')].map(b=>b.dataset.route))
     for(const slot of [rule.major,...rule.branches.map(b=>b[0])]){
      if(!targets.has(path+'/fn'.repeat(rule.arity-1-slot)+'/arg'))throw Error('Missing argument')
      checked++
     }
     if(host.scrollWidth>host.clientWidth+1)throw Error('Overflow '+rule.name)
    }
   }
   if(checked)return {checked}
   host.onclick=e=>{
    const button=e.target.closest('button[data-route]')
    if(button)show(button.dataset.route)
   }
   const panel=()=>host.querySelector('.composition')
   if(!panel())throw Error('Missing composition')
   const squares=()=>[...panel().querySelectorAll('details button')].filter(b=>b.querySelector('small')?.textContent==='Square bound')
   const paths=squares().map(b=>b.dataset.route)
   for(const path of paths){
    const button=squares().find(b=>b.dataset.route===path)
    button.closest('details').open=true
    button.click()
    const active=panel().querySelector(':scope > button[aria-current]')
    if(active?.dataset.route!==path||active.querySelector('span').textContent!=='sq_nonneg')throw Error('Wrong square')
    if(host.scrollWidth>host.clientWidth+1)throw Error('Composition overflow')
    const parent=panel().querySelector(':scope > button')
    const route=parent.dataset.route
    parent.click()
    if(panel().querySelector(':scope > button[aria-current]')?.dataset.route!==route)throw Error('Wrong parent')
   }
   return {checked,squares:paths.length}
  })
  rendered+=result.checked
  if(!result.checked){
   proofViews++
   squareClicks+=result.squares
  }
 }
 assert.equal(proofViews,16)
 assert.equal(squareClicks,129)
 console.log('Chrome verified',proofViews,'compositions and',squareClicks,'square links and returns')
 assert.equal(rendered,links)
 console.log('Chrome verified',rendered,'rendered links')
}
if(process.argv.includes('--browser')){
 const {createRequire}=await import('node:module')
 const {chromium}=createRequire(import.meta.url)('playwright')
 const browser=await chromium.launch(process.env.CHROME?{channel:'chrome'}:{})
 try{await testBrowser(browser)}finally{await browser.close()}
}

// Labels keep their operands. A trailing * marks an instance the reader does
// not know, and never appears on a known one.
{
 const z={kind:[],children:[],payloads:[]}
 const put=(k,p,c=[])=>{z.kind.push(k);z.children.push(c);return z.payloads.push(p)-1}
 const named=name=>put(4,{name})
 const app=(name,...args)=>args.reduce((f,x)=>put(5,{},[f,x]),named(name))
 const real=()=>named('Real')
 const n=()=>put(9,{literalKind:'natVal',value:'2'})
 const show=i=>{z.value=i;return preview(z,'value')}
 const neg=inst=>app('Neg.neg',real(),named(inst),n())
 assert.equal(show(neg('Real.instNeg')),'−2')
 assert.equal(show(neg('Custom.neg')),'−2 *')
 const pow=app('HPow.hPow',real(),named('Nat'),real(),named('Custom.pow'),neg('Real.instNeg'),n())
 assert.equal(show(pow),'(−2) ^ 2 *')
 for(const [name,sign] of [['LT.lt','<'],['LE.le','≤'],['GT.gt','>'],['GE.ge','≥']]){
  assert.equal(show(app(name,real(),named(name.endsWith('t')?'Real.instLT':'Real.instLE'),n(),n())),'2 '+sign+' 2')
  assert.equal(show(app(name,named('Nat'),named('Custom.order'),n(),n())),'2 '+sign+' 2 *')
 }
 assert.equal(show(app('LT.lt',real(),named('Real.instLT'),n(),n())),'2 < 2')
 assert.equal(show(app('LT.lt',real(),named('Real.instLT'),n())),'LT.lt …')
}
