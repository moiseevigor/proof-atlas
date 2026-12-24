import {exercise} from './preservation.mjs'
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {composition,certificate,formula,strategy,arithmeticTree} from '../src/proof_atlas/reader/public/proof-flow.js'
import {follow,ports} from '../src/proof_atlas/reader/public/term.js'
import {binderUses} from '../src/proof_atlas/reader/public/locate.js'

import {applicationSpine} from '../src/proof_atlas/reader/public/call-inputs.js'
// Compare every displayed use with its complete argument route. Derive
// the target independently from the declaration type, including reversed ≥.
function strategyAudit(z,argument,c,used,squares){
 const plan=strategy(z,argument,c,{preferExpansion:process.argv.includes('--prefer-expansion')})
 if(!plan)return null
 let path='type'
 while(z.kind[follow(z,path).node]===7)path+='/body'
 const target=applicationSpine(z,path)
 if(!target||target.args.length!==4||!['LT.lt','GT.gt','LE.le','GE.ge'].includes(target.name))return null
 const [a,b]=target.args.slice(2).map(p=>formula(z,p))
 const [lower,upper]=target.name.startsWith('G')?[b,a]:[a,b]
 assert.equal(plan.lower,lower)
 assert.equal(plan.upper,upper)
 assert.equal(plan.strict,['LT.lt','GT.gt'].includes(target.name))
 const evidence=new Set(),matched=new Set(),opposite=[],other=[],weighted=[]
 let supported=0
 for(const part of plan.parts){
  const t=part.term
  for(const f of part.facts){
   assert.ok(f.route===t.proof||f.route.startsWith(t.proof+'/'))
   const ref=follow(z,f.route)
   assert.equal(ref.scope[z.payloads[ref.node].index].path,f.binder)
   evidence.add(f.binder)
  }
  for(const base of part.bases){
   assert.ok(base.route===t.proof||base.route.startsWith(t.proof+'/'))
   assert.ok(squares.includes(base.route))
   assert.equal(base.base,base.route+'/arg')
   matched.add(base.route)
  }
  if(part.kind==='Opposite bound')opposite.push(t.number-1)
  else{
   other.push({text:part.contribution,reason:part.reason,sign:t.sign})
   if(part.square)weighted.push({index:t.number-1,weight:part.square.weight,base:part.square.base})
   if(part.bases.length||part.facts.length)supported++
  }
 }
 assert.equal(plan.independent,binderUses(z,plan.contrary).total===0)
 function checkSign(p){
  if(!p)return
  if(p.children)return p.children.forEach(checkSign)
  if(p.derived){
   assert.ok(!p.route&&['Square','Numeral'].includes(p.rule))
   follow(z,p.origin)
   return
  }
  follow(z,p.route)
  if(p.rule!=='Hypothesis')return
  assert.ok(p.route.startsWith('value')&&plan.contrary.startsWith(p.route+'/body/'))
  const d=applicationSpine(z,p.route+'/domain')
  assert.ok(['LT.lt','GT.gt','LE.le','GE.ge'].includes(d.name))
  const sides=d.args.slice(2).map(path=>formula(z,path))
  if(d.name.startsWith('G'))sides.reverse()
  assert.deepEqual(sides,[p.lower,p.upper])
  assert.equal(p.strict,['LT.lt','GT.gt'].includes(d.name))
 }
 other.forEach(t=>checkSign(t.reason))
 checkSign(plan.factor?.witness)
 if(plan.factor){
  assert.deepEqual(plan.factor.weights.map(w=>w.number-1),opposite)
  for(const w of plan.factor.weights){
   const expr=c.terms[w.number-1].expr
   assert.ok(w.path===expr||w.path.startsWith(expr+'/'))
   assert.equal(formula(z,w.path),plan.factor.base)
  }
 }
 return {strict:plan.strict,factor:plan.factor,lower,upper,opposite,other,supported,weighted,independent:plan.independent,
  contrary:evidence.has(plan.contrary),hypotheses:used.filter(p=>evidence.has(p)).length,
  squares:matched.size}
}
const read=f=>readFileSync(process.argv[2]+'/'+f,'utf8')
const chosen=JSON.parse(read('selection.json'))
const initial=process.argv.includes('--initial')
assert.equal(new Set(chosen.map(d=>d.name)).size,initial?20:24)
const paths=read('paths.tsv').trim().split('\n').map(s=>s.split('\t')[1])
const data=[]
// Independent bottom-up scan of the complete body, with no composition pruning.
function inventory(z,name,n){
 const hits=[]
 for(let i=0;i<z.kind.length;i++){
  let h=i,k=0
  while(z.kind[h]===5){k++;h=z.children[h][0]}
  const match=k===n&&z.kind[h]===4&&z.payloads[h].name===name
  hits.push(match?2:z.children[i].some(j=>hits[j])?1:0)
 }
 const found=[]
 function visit(i,path){
  if(!hits[i])return
  if(hits[i]===2)found.push(path)
  z.children[i].forEach((j,k)=>visit(j,path+'/'+ports[z.kind[i]][k]))
 }
 visit(z.value,'value')
 return found
}
for(const {name,tactic} of chosen){
 const i=paths.indexOf(name)
 if(i===-1){data.push({name,tactic,failed:true});continue}
 const z=JSON.parse(read(i+'.json'))
 assert.equal(z.name,name)
 const {rows,truncated}=composition(z)
 const byPath=new Map(rows.map(r=>[r.route,r]))
 const all=inventory(z,'Mathlib.Tactic.Linarith.lt_irrefl',4)
 const squares=inventory(z,'sq_nonneg',7)
 const used=[],reached=new Set()
 let path='value',node=z.value
 while(z.kind[node]===6){
  let domain=z.children[node][0]
  while(z.kind[domain]===5)domain=z.children[domain][0]
  const head=z.payloads[domain].name
  if(!initial)assert.ok(['Real','Nat','Eq','LT.lt','LE.le','GT.gt','GE.ge'].includes(head))
  if(head!=='Real'&&head!=='Nat'){
   if(binderUses(z,path).total)used.push(path)
  }
  path+='/body';node=z.children[node][1]
 }
 for(const r of rows)for(const e of r.edges){
  if(e.role==='Binder')reached.add(e.path)
  if(e.role==='Function'){
   const f=follow(z,e.path)
   reached.add(f.scope[z.payloads[f.node].index].path)
  }
 }
 const sums=[]
 for(const route of all){
  if(!byPath.has(route))continue
  const c=certificate(z,route)
  if(!c)continue
  const queue=[c.tree],leaves=[]
  let internals=0
  while(queue.length){
   const term=queue.pop()
   if(!term.children){leaves.push(term);continue}
   const [left,right]=term.children
   const signs=term.children.map(t=>t.sign)
   assert.equal(term.sign,signs.includes('<')?'<':signs.includes('≤')?'≤':'=')
   assert.equal(left.proof,term.proof+'/fn/arg')
   assert.equal(right.proof,term.proof+'/arg')
   assert.equal(left.expr,term.expr+'/fn/arg')
   assert.equal(right.expr,term.expr+'/arg')
   queue.push(right,left)
   internals++
  }
  assert.equal(internals,c.terms.length-1)
  assert.deepEqual(leaves,c.terms)
  const terms=c.terms.map(t=>{
   follow(z,t.proof)
   return {tree:arithmeticTree(z,t.expr),sign:t.sign,text:formula(z,t.expr)}
  })
  assert.ok(terms.some(t=>t.sign==='<'))
  follow(z,c.identity)
  const plan=strategyAudit(z,{rows,truncated},c,used,squares)
  const mutations=process.argv.includes('--mutate')?exercise(z,c,plan):undefined
  sums.push({mutations,plan,terms,route,expanded:z.expanded[follow(z,route).node]})
 }
 data.push({name,tactic,body:z.expanded[z.value],stored:z.kind.length,truncated,
  used:used.length,visible:used.filter(p=>reached.has(p)).length,
  squares:squares.length,linked:squares.filter(p=>byPath.has(p)).length,
  contradictions:all.length,sums})
}
console.log(JSON.stringify(data))
// Local component test. Serve the selected packet from memory only.
if(process.argv.includes('--browser')){
 const {createRequire}=await import('node:module')
 const {chromium}=createRequire(import.meta.url)('playwright')
 const browser=await chromium.launch(process.env.CHROME?{channel:'chrome'}:{})
 try{
  const page=await browser.newPage({viewport:{width:360,height:800}})
  let packet,clicks=0
  await page.route('**/*',route=>{
   const file=new URL(route.request().url()).pathname.slice(1)
   if(!file)return route.fulfill({contentType:'text/html',body:'<link rel="stylesheet" href="/style.css"><div class="se2_atlas"><details open class="proofFlow"></details></div>'})
   if(file==='proof.json')return route.fulfill({contentType:'application/json',body:packet})
   return route.fulfill({path:'src/proof_atlas/reader/public/'+file})
  })
  await page.goto('http://localhost/')
  for(const record of data){
   if(record.failed||!record.sums.length)continue
   packet=read(paths.indexOf(record.name)+'.json')
   clicks+=await page.evaluate(async record=>{
    const {proofFlow,certificate}=await import('/proof-flow.js')
    const {follow}=await import('/term.js')
    const {readerInputs}=await import('/inputs.js')
    const z=await (await fetch('/proof.json',{cache:'no-store'})).json()
    const host=document.querySelector('details')
    const show=proofFlow(host,z,readerInputs(z,''),p=>show(p))
    let selected,checked=0
    host.onclick=e=>{
     selected=e.target.closest('button').dataset.route
     show(selected)
    }
    for(const block of record.sums){
     const c=certificate(z,block.route)
     const targets=[...c.terms.map(t=>t.proof),c.identity,c.route]
     show(block.route)
     for(const b of host.querySelectorAll('.balance>details button')){
      follow(z,b.dataset.route)
      targets.push(b.dataset.route)
     }
     const strategyButtons=[...host.querySelectorAll('.strategy button[data-route]')]
     if(block.plan&&!strategyButtons.length)throw Error('Missing strategy')
     for(const b of strategyButtons)follow(z,b.dataset.route)
     const stack=[c.tree]
     while(stack.length){
      const t=stack.pop()
      if(t.children){targets.push(t.proof,t.expr);stack.push(...t.children)}
     }
     const count=targets.length
     targets.push(...strategyButtons.map(b=>b.dataset.route))
     for(const [i,target] of targets.entries()){
      show(block.route)
      for(const fold of host.querySelectorAll('.balance details'))fold.open=true
      const buttons=host.querySelectorAll('.balance button[data-route]')
      const b=i>=count?host.querySelectorAll('.strategy button[data-route]')[i-count]:[...buttons].find(b=>!b.closest('.strategy')&&b.dataset.route===target)
      if(!b)throw Error('Missing link '+record.name)
      const t=block.terms[i]
      if(t&&b.querySelector('span').textContent!==t.text+' '+t.sign+' 0')throw Error('Formula mismatch')
      if(host.scrollWidth>host.clientWidth+1)throw Error('Overflow '+record.name)
      b.click()
      if(selected!==target||host.querySelector('code').textContent!==target)throw Error('Route mismatch')
      checked++
     }
    }
    return checked
   },record)
  }
  console.error('Verified mobile links:',clicks)
 }finally{await browser.close()}
}
