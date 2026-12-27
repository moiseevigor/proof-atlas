const fs=require('node:fs')
const path=require('node:path')
const source=fs.readFileSync(path.join(__dirname,'interaction-map.html'),'utf8')
const data=JSON.parse(fs.readFileSync('build/interaction.json','utf8'))
for(const width of [1440,390]){
 for(const key of ['new','old']){
  const trace=data[key+width].find(r=>r.action==='trace')
  if(!trace||trace.before.claim!=='0-0')throw Error('Missing Collatz trace')
 }
}
fs.mkdirSync('build/interaction-review',{recursive:true})
fs.writeFileSync('build/interaction-review/index.html',source.replace('/*RECORDS*/',()=>JSON.stringify(data).replaceAll('<','\\u003c')))
