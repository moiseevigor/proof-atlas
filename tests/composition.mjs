import {binderUses} from '../src/proof_atlas/reader/public/locate.js'
import {execFileSync} from 'node:child_process'
import {composition,stepIndex} from '../src/proof_atlas/reader/public/proof-flow.js'
import {readFileSync} from 'node:fs'
import {gunzipSync} from 'node:zlib'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
import {follow,ports} from '../src/proof_atlas/reader/public/term.js'
const read=path=>readFileSync(process.argv[2]+path)
const hash=data=>createHash('sha256').update(data).digest('hex')
const raw=read('/public/data/proof-atlas/goedel-sample-manifest.js').toString()
assert.equal(hash(raw),'12aa51e78c3758a1dd23aa9b3bbec66934c163e7d4c8b6034ad0c1bd3520e3d1')
const rows=JSON.parse(raw.slice(raw.indexOf('=')+1).trim().replace(/;$/,'')).edition.declarations
function squareOracle(z){
 const contains=[]
 for(let i=0;i<z.kind.length;i++){
  let h=i,n=0
  while(z.kind[h]===5){n++;h=z.children[h][0]}
  const square=n===7&&z.kind[h]===4&&z.payloads[h].name==='sq_nonneg'
  contains.push(square?2:z.children[i].some(j=>contains[j])?1:0)
 }
 const found=new Map()
 function visit(i,path){
  if(!contains[i])return
  if(contains[i]===2){
   const {scope}=follow(z,path)
   function formula(j){
    const p=z.payloads[j]
    if(z.kind[j]===0){
     const binder=scope[p.index]
     assert.ok(/^value(\/body)*$/.test(binder.path))
     return z.payloads[binder.node].binderName
    }
    if(z.kind[j]===9)return String(p.value)
    const args=[]
    while(z.kind[j]===5){args.unshift(z.children[j][1]);j=z.children[j][0]}
    const head=z.payloads[j].name
    if(head==='OfNat.ofNat')return formula(args[1])
    if(head==='Real.sqrt')return 'sqrt('+formula(args.at(-1))+')'
    const op={'HAdd.hAdd':'+','HSub.hSub':'-','HMul.hMul':'*','HPow.hPow':'^','HDiv.hDiv':'/'}[head]
    assert.ok(op,head)
    return '('+formula(args.at(-2))+op+formula(args.at(-1))+')'
   }
   found.set(path,formula(z.children[i][1]))
  }
  z.children[i].forEach((j,s)=>visit(j,path+'/'+ports[z.kind[i]][s]))
 }
 visit(z.value,'value')
 return found
}
const results=[]
for(const d of rows.filter(d=>d.kind==='theorem'&&d.bodyAvailable)){
 const bytes=gunzipSync(read(d.indexFile))
 assert.equal(hash(bytes),d.indexSha256)
 const z=JSON.parse(bytes)
 ;[z.type,z.value]=z.roots
 const {cases,reductions}=stepIndex(z)
 if(cases.total+reductions.total)continue
 const {rows:steps,truncated}=composition(z)
 const open=steps.filter(s=>s.opaque)
 const full=squareOracle(z)
 const linked=steps.filter(s=>s.name==='sq_nonneg').map(s=>s.route)
 const reached=new Set()
 for(const step of steps){
  for(const edge of step.edges){
   follow(z,edge.target)
   if(edge.role==='Binder')reached.add(edge.path)
   if(edge.role==='Function'){
    const {scope,node}=follow(z,edge.path)
    reached.add(scope[z.payloads[node].index].path)
   }
  }
 }
 const assumptions=[],used=[],visible=[]
 let path='value',node=z.value
 while(z.kind[node]===6){
  const name=z.payloads[node].binderName
  // The checked fixture has only h-prefixed hypotheses; this is not a reader heuristic.
  if(name.startsWith('h')){
   assumptions.push(name)
   if(binderUses(z,path).total)used.push(name)
   if(reached.has(path))visible.push(name)
  }
  path+='/body';node=z.children[node][1]
 }

 assert.equal(truncated,false)
 assert.ok(steps[0].title)
 assert.deepEqual(new Set(visible),new Set(used))
 assert.deepEqual(new Set(linked),new Set(full.keys()))
 results.push({name:d.name,source:d.sourceSha256,stored:z.kind.length,expanded:Number(d.proofOccurrences),
  assumptions:assumptions.length,used:used.length,visible:visible.length,steps:steps.length,open:open.length,
  squares:full.size,bases:[...new Set(full.values())]})
}
assert.equal(results.length,16)
if(process.argv[3]){
 const hints=JSON.parse(execFileSync('python3',['tests/square_hints.py',process.argv[3]],{
  input:JSON.stringify(Object.fromEntries(results.map(r=>[r.name,r.source])))
 }))
 for(const r of results){
  r.hints=hints[r.name].length
  r.matches=hints[r.name].filter(base=>r.bases.includes(base)).length
 }
}
const totals={}
for(const r of results){
 r.distinct=r.bases.length
 delete r.bases
 delete r.source
 for(const [key,n] of Object.entries(r))if(typeof n==='number')totals[key]=(totals[key]||0)+n
}
assert.equal(totals.visible,28)
assert.equal(totals.squares,75)
if(process.argv[3]){
 assert.equal(totals.hints,55)
 assert.equal(totals.matches,36)
}
if(process.argv.includes('--markdown')){
 console.log('| Proof | Body occurrences | Reached / referenced hypotheses | Square uses | Source matches / hints | Recognized / visited |')
 console.log('|---|---:|---:|---:|---:|---:|')
 for(const r of [...results,{name:'Total',...totals}]){
  console.log('| '+[r.name.replace('lean_workbook_',''),r.expanded,r.visible+' / '+r.used,r.squares,r.matches+' / '+r.hints,(r.steps-r.open)+' / '+r.steps].join(' | ')+' |')
 }
}else{
 console.table(results)
 console.log(totals)
}
