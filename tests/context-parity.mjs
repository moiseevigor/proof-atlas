// Run with Node 23+ and the installed package. The browser and Python
// implementations must agree on every traced route, including repeated uses.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {pathToFileURL} from 'node:url'
const python=source=>execFileSync('python',['-c',source],{encoding:'utf8',maxBuffer:32*1024*1024})
const modulePath=python('from proof_atlas import READER; print(READER/"public/finder.js")').trim()
const {logicalContext,markerPositions}=await import(pathToFileURL(modulePath))
const cases=JSON.parse(python(`
from proof_atlas import starter
from proof_atlas.context import logical_context
from proof_atlas.tracing import source_routes
from pathlib import Path
import tempfile, json, gzip
cases=[]
with tempfile.TemporaryDirectory() as tmp:
    for case in ["temperature","mendel","expansion"]:
        root=Path(tmp)/case
        starter.init(root,example=None if case=="temperature" else case)
        for file in sorted((root/"terms").glob("*.gz")):
            packet=json.loads(gzip.decompress(file.read_bytes()))
            routes=source_routes(packet)
            contexts={path:logical_context(packet,path) for uses in routes.values() for path in uses}
            cases.append(dict(packet=packet,routes=routes,contexts=contexts))
print(json.dumps(cases))
`))
let total=0
for(const {packet,routes,contexts} of cases){
 const positions=markerPositions(packet)
 assert.equal(positions.size,Object.keys(contexts).length)
 for(const [span,uses] of Object.entries(routes)){
  for(const path of Object.keys(uses)){
   assert.deepEqual(positions.get(path),{span,routes:Object.keys(uses)})
   assert.deepEqual(logicalContext(packet,path),contexts[path])
   total++
  }
 }
 const swapped=structuredClone(packet)
 swapped.trace.spans.reverse()
 assert.throws(()=>markerPositions(swapped),/Instrumented source mismatch/)
 const marked=packet.trace.packet
 marked.payloads[marked.type]={...marked.payloads[marked.type],unexpected:true}
 assert.throws(()=>markerPositions(packet),/Trace mismatch/)
}
console.log(total,'source positions and contexts matched across',cases.length,'packets')
