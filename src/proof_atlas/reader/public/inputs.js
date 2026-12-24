import {cuspEvidence} from './cusp-window.js'
import {depths} from './input-depths.js'
import {escape as e,follow,ports} from './term.js'
import {binderUses} from './locate.js'

// Map each statement variable to its proof binder. A local definition
// added on the proof side cannot stand in for any statement variable.
export function sameDomain(z,left,right,levels,depth){
 const pending=[[left,right,0]],seen=new Set()
 while(pending.length){
  const [a,b,inner]=pending.pop(),key=a+','+b+','+inner
  if(seen.has(key))continue
  seen.add(key)
  const kind=z.kind[a]
  if(kind!==z.kind[b])return false
  const x=z.payloads[a],y=z.payloads[b]
  if(kind===0){
   if(!Number.isSafeInteger(x.index)||x.index<0)return false
   const outer=x.index-inner
   if(outer>=levels.length)return false
   const expected=outer<0?x.index:inner+depth-1-levels[levels.length-1-outer]
   if(y.index!==expected)return false
   continue
  }
  if(a!==b){
   const data=p=>kind===8?{...p,nondep:null}:p
   if(JSON.stringify(data(x))!==JSON.stringify(data(y)))return false
  }
  for(const [i,field] of ports[kind].entries()){
   pending.push([z.children[a][i],z.children[b][i],inner+Number(field==='body')])
  }
 }
 return true
}

function existsBranch(z,type,value,levels,depth){
 const args=[]
 for(let i=0;i<5;i++){
  if(z.kind[value]!==5)return null
  args.push(z.children[value][1])
  value=z.children[value][0]
 }
 if(z.kind[value]!==4||z.payloads[value].name!=='Exists.casesOn')return null
 const [branch,,motive]=args
 if(z.kind[motive]!==6||z.kind[branch]!==6||z.kind[z.children[branch][1]]!==6)return null
 let target=z.children[motive][1]
 while(z.kind[target]===10)target=z.children[target][0]
 if(!sameDomain(z,type,target,levels,depth+1))return null
 return z.children[z.children[branch][1]][1]
}

// Inspect what supplies the remaining quantified result. Its head is not
// necessarily the declaration selected as the article's primary dependency.
function resultExpression(z,type,value,levels,depth,path){
 const args=[]
 while(z.kind[value]===5){
  const [fn,arg]=z.children[value]
  if(fn>=value)throw Error('Expected a bottom-up packet')
  args.push(arg)
  value=fn
 }
 if(z.kind[value]!==4)return null
 const name=z.payloads[value].name
 const result={statement:'type'+'/body'.repeat(levels.length),proof:path,head:path+'/fn'.repeat(args.length),name,arity:args.length}
 if((name==='Eq.mp'||name==='Eq.mpr')&&args.length===4){
  const slot=name==='Eq.mp'?2:3
  let target=args[slot],route=path+'/fn'.repeat(slot)+'/arg'
  while(z.kind[target]===10){
   target=z.children[target][0]
   route+='/expr'
  }
  if(sameDomain(z,type,target,levels,depth)){
   result.target=route
   result.equality=path+'/fn/arg'
   result.transported=path+'/arg'
  }
 }
 return result
}

export function pairedInputs(z,sha){
 const verified=depths[sha]
 let type=z.type,value=z.value,depth=0,path='value',casePath=null
 const rows=[],unmatched=[],levels=[],definitions=[]
 while(z.kind[type]===7||z.kind[type]===8){
  if(z.kind[type]===8){
   if(z.kind[value]!==8)break
   const [declared,assigned,body]=z.children[type]
   const [proofType,proofValue,proofBody]=z.children[value]
   if(!sameDomain(z,declared,proofType,levels,depth)||!sameDomain(z,assigned,proofValue,levels,depth))break
   definitions.push({statement:'type'+'/body'.repeat(levels.length)+'/value',proof:path+'/value'})
   levels.push(depth)
   depth++
   path+='/body'
   type=body
   value=proofBody
   continue
  }
  const next=verified?verified[rows.length]:Infinity
  if(next===undefined)break
  while(depth<next){
   if(z.kind[value]===8){
    value=z.children[value][2]
    depth++
    path+='/body'
    continue
   }
   if(!verified&&!casePath&&z.kind[value]===5){
    const body=existsBranch(z,type,value,levels,depth)
    if(body!==null){
     casePath=path
     value=body
     path+='/arg/body/body'
     depth+=2
     continue
    }
   }
   break
  }
  if((verified&&depth!==next)||z.kind[value]!==6)break
  const different=z.children[type][0]!==z.children[value][0]
  const skipped=depth-levels.length
  if(!verified&&(different||skipped)&&!sameDomain(z,z.children[type][0],z.children[value][0],levels,depth))break
  const name=z.payloads[type].binderName||'anonymous'
  const local=z.payloads[value].binderName||'anonymous'
  let detail=''
  if(verified){
   if(skipped)detail='The proof has '+skipped+' extra local definitions before this input. The archived Lean comparison accounts for them.'
   else if(different)detail='An archived Lean comparison matched the types after substituting local definitions.'
  }else if(casePath){
   detail='The proof opens an existential witness and its property. The branch returns the remaining statement. This input belongs to that branch.'
  }else if(skipped){
   detail='The proof introduces '+skipped+' extra local definitions. The input type refers to the same earlier binders after accounting for those definitions.'
  }else if(different){
   detail='The input types agree when the dependency flag on local definitions is ignored.'
  }
  if(definitions.length)detail+=' Statement and proof agree on '+definitions.length+' preceding local definition'+(definitions.length===1?'':'s')+'.'
  rows.push({statement:'type'+'/body'.repeat(levels.length),proof:path,depth,detail,casePath,definitions:definitions.slice(),
   label:(rows.length+1)+' · '+(name.includes('._@.')?'Unnamed input':name)+(name===local||local.includes('._@.')?'':' → '+local)})
  levels.push(depth)
  type=z.children[type][1]
  value=z.children[value][1]
  depth++
  path+='/body'
 }
 const stop=path
 // An edition-specific list can end just before trailing local definitions.
 while(z.kind[type]===7&&z.kind[value]===8){
  value=z.children[value][2]
  depth++
  path+='/body'
 }
 const result=z.kind[type]===7?resultExpression(z,type,value,levels,depth,path):null
 let position=levels.length
 while(z.kind[type]===7||z.kind[type]===8){
  if(z.kind[type]===8){
   type=z.children[type][2]
   position++
   continue
  }
  const i=rows.length+unmatched.length
  unmatched.push({path:'type'+'/body'.repeat(position++)+'/domain',label:(i+1)+' · '+(z.payloads[type].binderName||'anonymous')})
  type=z.children[type][1]
 }
 return {rows,remaining:unmatched.length>0,unmatched,stop,result}
}

const jump=(path,label)=>'<button data-route="'+e(path)+'">'+e(label)+' →</button>'

export function readerInputs(z,sha){
 const result=pairedInputs(z,sha)
 const cusp=cuspEvidence(z,sha)
 if(cusp){
  if(result.unmatched.length!==1||result.unmatched[0].path!==cusp.input.statement+'/domain')
   throw Error('Unexpected cusp input')
  result.rows.push(cusp.input)
  result.unmatched=[]
  result.remaining=false
  result.result=null
 }
 return result
}

function resultPanel(result,current){
 if(!result)return ''
 const {name,arity,statement,proof,head,target,equality,transported}=result
 const links=[[statement,'Remaining statement'],[proof,arity?'Full application':'Proof constant']]
 if(arity)links.push([head,'Applied constant'])
 if(target)links.push([target,'Matching target type'],[equality,'Equality used'],[transported,'Proof before transport'])
 if(current&&!links.some(([route])=>route===current))return ''
 const why=target?'The proof uses an equality to transport a proof to the remaining statement. The target type matches after aligning the earlier inputs.':
  arity?'The proof applies this constant to '+arity+' argument'+(arity===1?'':'s')+'. The remaining statement is universally quantified.':
  'The proof returns this constant directly. Its internal proof is outside this packet.'
 return '<div class="resultExpression"><p>'+why+'</p><code>'+e(name)+'</code><br>'+
  links.map(([route,title])=>route===current?'<b>'+title+'</b>':jump(route,title)).join(' ')+'</div>'
}

export function inputPanel(host,z,sha){
 const {rows,remaining,unmatched,stop,result}=readerInputs(z,sha)
 if(!rows.length&&!remaining)return
 const note=remaining?resultPanel(result)+'<p>No matching local proof binder was established for these inputs. Reference counts are unknown.</p>'+
  unmatched.map(row=>jump(row.path,row.label)).join('')+(result?'':jump(stop,'Inspect where pairing stopped')):''
 if(!rows.length){host.innerHTML=note;return}
 host.innerHTML='<label>Trace a statement input<select><option value="">Choose a parameter or assumption</option>'+
  rows.map((row,i)=>'<option value="'+i+'">'+e(row.label)+'</option>').join('')+
  '</select></label><div role="status"></div>'+note
 const select=host.querySelector('select'),out=host.querySelector('div')
 select.onchange=()=>{
  const row=rows[select.value]
  if(!row){out.replaceChildren();return}
  out.innerHTML=(row.detail?'<p>'+e(row.detail)+'</p>':'')+jump(row.statement+'/domain','Statement type')+jump(row.proof,'Proof input')
  if(row.definitions?.length){
   const links=row.definitions.map(({statement,proof},i)=>{
    const node=follow(z,statement.slice(0,-'/value'.length)).node
    const name=z.payloads[node].declName||String(i+1)
    return '<p>'+e(name)+' '+jump(statement,'Statement value')+jump(proof,'Proof value')+'</p>'
   })
   out.insertAdjacentHTML('beforeend','<details><summary>Compare local definitions</summary>'+links.join('')+'</details>')
  }
  if(row.casePath)out.insertAdjacentHTML('beforeend',jump(row.casePath,'Open existential case'))
  try{
   const uses=binderUses(z,row.proof)
   const text=uses.total?uses.total.toLocaleString('en-US')+' reference'+(uses.total===1?'':'s')+
    (row.casePath?' in the existential branch, including nested types.':row.branch?' in the pair branch.':' in the proof, including nested types. A reference alone does not establish necessity.'):
    'No explicit references in the proof body. The stated input still applies.'
   out.insertAdjacentHTML('beforeend','<p>'+text+'</p>'+
    (uses.total?jump(uses.at(1),uses.total===1?'See reference':'First reference'):''))
  }catch{
   out.insertAdjacentHTML('beforeend','<p>Reference count unavailable.</p>')
  }
 }
}

export function inputContext(z,rows,path,result){
 const panel=resultPanel(result,path)
 if(panel)return panel
 const {node,scope}=follow(z,path)
 const binder=z.kind[node]===0?scope[z.payloads[node].index]?.path:path.replace(/\/domain$/,'')
 const row=rows.find(x=>x.proof===binder||x.statement===binder)
 if(!row)return ''
 return '<div class="inputTrace">Input '+e(row.label)+'<br>'+
  (path===row.statement+'/domain'?'':jump(row.statement+'/domain','Statement type'))+
  (path===row.proof?'':jump(row.proof,'Proof input'))+'</div>'
}
