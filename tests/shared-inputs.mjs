import {readFileSync as read} from 'node:fs'
import {gunzipSync} from 'node:zlib'
import {strict as assert} from 'node:assert'
import {sharedProofs} from '../src/proof_atlas/reader/public/call-inputs.js'

const [root,output]=process.argv.slice(2)
const terms=JSON.parse(read(root+'/atlas.json'))
const records=JSON.parse(JSON.parse(read(root+'/atlas.config.json')).replayEvidence.report).results
const expected=JSON.parse(read(output)).groups
let count=0
function packet(i){return JSON.parse(gunzipSync(read(root+'/terms/'+i+'.gz')))}
for(const [origin,t] of terms.entries()){
 const targets=Object.keys(t.links.value).map(Number).filter(i=>records[i].inputs.some(r=>r.proposition&&!r.instance&&!r.branch))
 if(targets.length<2)continue
 const found=await sharedProofs(packet(origin),t,targets,i=>({packet:packet(i),record:records[i]}))
 assert.deepEqual(found.map(g=>({origin,...g})),expected.filter(g=>g.origin===origin))
 count+=found.length
}
assert.equal(count,expected.length)
console.log(count,'shared proofs matched')
