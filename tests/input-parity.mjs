// Cross-check the sparse Python count against the reader's depth traversal.
import {createInterface} from 'node:readline'
import {readFileSync} from 'node:fs'
import {gunzipSync} from 'node:zlib'
import {pathToFileURL} from 'node:url'
import {join} from 'node:path'
import assert from 'node:assert/strict'
const [reader]=process.argv.slice(2)
const {pairedInputs,readerInputs}=await import(pathToFileURL(join(reader,'public/inputs.js')))
const {binderUses}=await import(pathToFileURL(join(reader,'public/locate.js')))
let count=0,additional=0,remaining=0,aligned=0,branch=0
for await(const line of createInterface({input:process.stdin})){
 const {file,expected,sha,result}=JSON.parse(line)
 const z=JSON.parse(gunzipSync(readFileSync(file)))
 // Exclude project-specific conversion certificates. Compare the shared prefix.
 const {rows,unmatched,result:generic}=pairedInputs(z,'')
 assert.deepEqual(generic,result)
 assert.equal(expected.length,rows.length+unmatched.length)
 if(unmatched.length||expected.some(x=>x.definitions||x.match==="aligned")){
  const archived=readerInputs(z,sha)
  assert.ok(archived.rows.length>=rows.length)
  assert.equal(archived.rows.length+archived.unmatched.length,expected.length)
  for(const [i,row] of rows.entries())assert.equal(archived.rows[i].proof,row.proof)
  if(archived.unmatched.length)assert.deepEqual(archived.result,result)
  else assert.equal(archived.result,null)
  additional+=archived.rows.length-rows.length
  remaining+=archived.unmatched.length
 }
 for(const [i,row] of expected.entries()){
  if(i>=rows.length){
   assert.equal(row.statement,unmatched[i-rows.length].path)
   assert.equal(row.references,null)
   continue
  }
  assert.equal(row.statement,rows[i].statement+'/domain')
  assert.equal(row.binder,rows[i].proof)
  assert.deepEqual(row.definitions??[],rows[i].definitions)
  if(row.match==="aligned")aligned++
  if(row.branch)branch++
  assert.equal(row.branch??null,rows[i].casePath)
  const uses=binderUses(z,row.binder)
  assert.equal(row.references,uses.total)
  assert.equal(row.first_use,uses.total?uses.at(1):null)
  count++
 }
}
console.log(count,'matched input counts and first references agree')
console.log(additional,'more with reader edition records,',remaining,'remain unpaired')
console.log(aligned,'aligned, including',branch,'existential branch inputs')
