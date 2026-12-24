// Check every recovered path in trusted local sites against expanded replay records.
import fs from 'node:fs'
import {gunzipSync} from 'node:zlib'
import assert from 'node:assert/strict'
import {pathToFileURL} from 'node:url'

for(const dir of process.argv.slice(2)){
 const read=file=>fs.readFileSync(dir+'/'+file,'utf8')
 const config=JSON.parse(read('atlas.config.json'))
 const rows=JSON.parse(config.replayEvidence.report).results
 // Load the installed traversal without running the DOM bootstrap.
 const app=read('app.js')
 const source=app.slice(app.indexOf('async function expandAxiomRoutes'),app.indexOf('async function axiomReferences'))
 const imports=`import {ports} from '${pathToFileURL(dir+'/term.js')}'
 import {digest} from '${pathToFileURL(dir+'/clauses.js')}'
 export `
 const {expandAxiomRoutes}=await import('data:text/javascript;base64,'+Buffer.from(imports+source).toString('base64'))
 let count=0
 for(const {index,axiom_routes:record} of rows){
  const z=JSON.parse(gunzipSync(fs.readFileSync(dir+'/terms/'+index+'.gz')))
  const recovered=await expandAxiomRoutes(record,z)
  count+=recovered.length
  if(!index)await assert.rejects(expandAxiomRoutes({...record,paths_sha256:'0'.repeat(64)},z))
 }
 console.log(dir,rows.length,'declarations',count,'verified route digests across references')
}
