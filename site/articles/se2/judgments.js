import {follow} from './term.js'
import {digest} from './clauses.js'

export async function judgments(evidence,indexDigest,t,z){
 if(!evidence)return ()=>{}
 const saved=new Map()
 try{
  if(evidence.index!==await indexDigest||evidence.sha256!==await digest(evidence.reports))throw Error()
  for(const report of JSON.parse(evidence.reports)){
   if(report.name!==t.name)continue
   if(report.packet!==t.sha||report.module!==t.module)throw Error()
   for(const row of report.positions){
    const {node,scope}=follow(z,row.route)
    const binder=z.kind[node]===0?scope[z.payloads[node].index]?.path:undefined
    if(node!==row.node||binder!==row.binder||saved.has(row.route)||
       JSON.stringify(scope.map(s=>s.path).reverse())!==JSON.stringify(row.scope)||
       row.route.endsWith('/arg')!==('expected' in row))throw Error()
    for(const text of [row.expression,row.type,...('expected' in row?[row.expected]:[])])
     if(typeof text!=='string'||!text.trim())throw Error()
    saved.set(row.route,{row,report})
   }
  }
 }catch{return host=>host.append('Saved Lean judgments unavailable for this edition.')}
 return (host,path)=>{
  if(!saved.size)return
  function add(parent,tag,text){
   const el=document.createElement(tag)
   el.textContent=text
   parent.append(el)
   return el
  }
  const current=saved.get(path)
  if(current){
   const {row,report}=current
   add(host,'p','Saved Lean judgment · '+report.mode)
   add(host,'code',row.expression+' : '+row.type)
   if(row.expected){
    add(host,'p','Expected argument type')
    add(host,'code',row.expected)
    add(host,'div','Lean reported definitional equality here.')
    add(host,'button','Inspect application').dataset.route=path.slice(0,-4)
   }
   if(row.binder)add(host,'button','Inspect binder').dataset.route=row.binder
   add(host,'div','Unsigned report. This browser checks the position without running Lean.')
  }
  const list=add(host,'details','')
  list.className='savedJudgments'
  add(list,'summary','Saved Lean positions · '+saved.size)
  for(const [route,{row}] of saved){
   const button=add(list,'button',row.expression+' · '+route)
   button.dataset.route=route
   button.disabled=path===route
  }
 }
}
