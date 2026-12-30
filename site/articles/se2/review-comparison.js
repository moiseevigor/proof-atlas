// An export is a source of records. Its author and independence are unknown.
const statuses=['Supports this step','Partial support','Disputed','Uncertain']
export const key=t=>t?.guide+'/'+t?.position
export function validateReviews(data,targets){
 const grid=targets.has('threshold/Control')
 const schema=grid?'atlas-heilbronn-position-v1':'atlas-se2-position-v1'
 if(data?.schema!==schema||!Array.isArray(data.reviews)||!data.reviews.length)
  throw Error('Choose a nonempty '+(grid?'Heilbronn':'SE(2)')+' proof guide export.')
 const ids=new Set()
 return data.reviews.map((r,i)=>{
  const error='Invalid review '+(i+1)
  if(typeof r?.id!=='string'||!/^[a-f0-9-]{36}$/.test(r.id)||ids.has(r.id)||
     typeof r.date!=='string'||!Number.isFinite(Date.parse(r.date))||
     ![r.reason,r.reviewer].every(x=>typeof x==='string'&&x.trim())||!statuses.includes(r.status))
   throw Error(error)
  ids.add(r.id)
  const target=targets.get(key(r.target))
  if(!target)throw Error(error+' · unknown position')
  for(const [k,v] of Object.entries(target))if(r.target[k]!==v)throw Error(error+' · different '+k)
  return {...r,target}
 })
}

export function compareReviews(a,b,targets){
 const seen=new Set(),groups=new Map()
 for(const [side,file] of [a,b].entries()){
  let rows
  try{rows=validateReviews(file,targets)}catch(error){
   throw Error('File '+(side?'B':'A')+' · '+error.message)
  }
  for(const row of rows){
   if(seen.has(row.id))throw Error('Both files contain the same review ID. Use separate exports without shared records.')
   seen.add(row.id)
   const {target}=row
   if(!groups.has(target))groups.set(target,{target,notes:[[],[]]})
   groups.get(target).notes[side].push(row)
  }
 }
 const counts={different:0,mixed:0,same:0,one:0}
 for(const group of groups.values()){
  const [left,right]=group.notes.map(rows=>new Set(rows.map(r=>r.status)))
  if(!left.size||!right.size)group.result='one'
  else if(left.size>1||right.size>1)group.result='mixed'
  else group.result=left.has([...right][0])?'same':'different'
  counts[group.result]++
 }
 const labels=new Set(a.reviews.map(r=>r.reviewer.trim().toLowerCase()))
 const repeated=b.reviews.some(r=>labels.has(r.reviewer.trim().toLowerCase()))
 const order=Object.keys(counts)
 return {counts,repeated,groups:[...groups.values()].sort((x,y)=>order.indexOf(x.result)-order.indexOf(y.result))}
}
