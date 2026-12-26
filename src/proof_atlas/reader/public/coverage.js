import {clauses} from './clauses.js'
import {config} from './config.js'
// Align reflowed text to the pinned source. Only retain exact, unique token
// windows within the corresponding statement or proof. Math is one unit.
const words=/[\p{L}\p{N}]+/gu
function sourceTokens(lines,first,last){
 const text=lines.slice(first-1,last).join('\n')
 const tokens=[]
 let line=first,end=0
 const pattern=/\\begin\{(equation\*?|align\*?|gather\*?)\}[\s\S]*?\\end\{\1\}|\\\[[\s\S]*?\\\]|\\\([\s\S]*?\\\)|\$[^$]+\$|\\(?:label|ref|eqref|cite|begin|end)\{[^}]*\}|\\[a-zA-Z]+|[\p{L}\p{N}]+/gu
 for(const m of text.matchAll(pattern)){
   line+=text.slice(end,m.index).split('\n').length-1
   const start=line
   end=m.index+m[0].length
   line+=m[0].split('\n').length-1
   if(m[1]||/^(?:\$|\\[\[(])/.test(m[0]))tokens.push({word:'$',start,line})
   else if(!m[0].startsWith('\\'))tokens.push({word:m[0],start,line})
 }
 return tokens
}
function printed(root){
 let out=[]
 function visit(node){
  if(node.nodeType===3){
   for(const m of node.data.matchAll(words))out.push({node,word:m[0],at:m.index,end:m.index+m[0].length})
  }else if(node.nodeType===1){
   if(node.matches('.math'))out.push({node,word:'$'})
   else if(!node.matches('a,strong,.citation'))node.childNodes.forEach(visit)
  }
 }
 visit(root)
 return out
}
function windows(tokens){
 const map=new Map()
 for(let i=0;i+5<=tokens.length;i++){
   let key=tokens.slice(i,i+5).map(x=>x.word).join(' ')
   if(key.split('$').length>4)continue
   map.set(key,map.has(key)?-1:i)
 }
 return map
}
function align(root,source,links){
 const tokens=printed(root),a=windows(source),b=windows(tokens)
 for(const [key,i] of b){
  const j=a.get(key)
  if(i<0||!(j>=0))continue
  for(let n=0;n<5;n++){
   const token=tokens[i+n],at=j+n
   token.origin=token.origin===undefined||token.origin===at?at:-1
  }
 }
 for(const t of tokens){
  const orig=source[t.origin]
  if(!orig)continue
  t.ids=links.filter(x=>x.first<=orig.line&&x.last>=orig.start).map(x=>x.id)
  t.level='linked'
 }
 return tokens
}

// Editorial segmentation for the pinned Theorem 3.4. Match names, not packet indices.
function firstTime(root,links){
 const tokens=printed(root.querySelector('em'))
 const text=tokens.map(t=>t.word).join(' ')
 const groups=[
  ['For every $ and every $','related','first_root_period'],
  ['the equation $ has exactly one solution $ in $ and none in $','related','least_stationary_time','first_branch_inverse'],
  ['hence $','clause','least_stationary_time'],
  ['and $ is jointly continuous in $ and a local real lift of $','related','continuous_rootOnTurns'],
  ['given on each phase arc by the inverse of its branch $','clause','first_branch_inverse','first_phase_pair','first_phase_count'],
  ['Moreover $ attained only at $ and $ attained only at $','clause','physical_extreme_phases','first_root_range','physical_range'],
  ['so $ with equality exactly at $','conditional','conditional_cut_comparison']
 ]
 if(text!==groups.map(g=>g[0]).join(' '))return
 let i=0
 for(const [j,[phrase,level,...names]] of groups.entries()){
  let ids=names.map(name=>links.find(x=>x.name.endsWith('.'+name))?.id)
  if(ids.includes(undefined))return
  for(const _ of phrase.split(' '))Object.assign(tokens[i++],{ids,level,clause:clauses[j].key})
 }
 return tokens
}
function crossingProof(tokens,links){
 const folded=links.find(x=>x.name==='SE2Article.folded_crossing')
 const determinant=links.find(x=>x.name==='SBracket.exact_time_via_fold')
 if(!folded||!determinant)return
 const phrases=[
  ['Thus $ is strictly monotone in the direction of $','expansion'],
  ['Its endpoint values straddle zero since $ takes the values $','existence'],
  ['It has exactly one zero as required','uniqueness']
 ]
 for(const [text,clause] of phrases){
  const n=text.split(' ').length
  const at=tokens.findIndex((t,i)=>t.word===text.split(' ')[0]&&tokens.slice(i,i+n).map(x=>x.word).join(' ')===text)
  if(at<0)throw Error('Missing crossing phrase')
  const ids=clause==='uniqueness'?[folded.id,determinant.id]:[folded.id]
  for(const t of tokens.slice(at,at+n))Object.assign(t,{ids,clause,level:'clause'})
 }
}
function annotate(tokens){
 let ranges=[]
 for(const t of tokens){
  if(!t.ids?.length)continue
  const ids=t.ids.join(','),last=ranges.at(-1)
  if(last&&last.node===t.node&&last.ids===ids&&last.level===t.level&&last.clause===t.clause&&
     !/[\p{L}\p{N}]/u.test(t.node.data.slice(last.end,t.at)))last.end=t.end
  else ranges.push({...t,ids})
 }
 for(const r of ranges.reverse()){
  let mark=r.node
  if(mark.nodeType===3){
   let text=mark.splitText(r.at)
   text.splitText(r.end-r.at)
   mark=document.createElement('span')
   text.replaceWith(mark);mark.append(text)
  }
  if(r.clause)mark.dataset.clause=r.clause
  mark.dataset.links=r.ids;mark.dataset.level=r.level
 }
}
export function annotateClaim(prose,c,terms,lines,edition=false){
 const links=c.correspondences?c.correspondences.filter(r=>r.first).map(r=>({...r,id:r.term})):c.ids.map(id=>{
  const t=terms[id]
  return {id,name:t.name,first:t.at,last:t.at+t.quote.split('\n').length-1}
 })
 const statement=prose.firstElementChild
 const special=c.id==='thm:first'&&edition&&firstTime(statement,links)
 annotate(special||align(statement,sourceTokens(lines,c.line,c.end),links))
 if(c.correspondences&&c.proofs){
  prose.querySelectorAll('.proof').forEach((block,i)=>{
   const span=c.proofs[i]
   if(span)annotate(align(block,sourceTokens(lines,...span),links))
  })
  return
 }
 const proof=prose.querySelector('.proof')
 if(proof&&c.proof&&!c.assembled){
  const first=c.proof[0],last=lines.findIndex((line,i)=>i>=first-1&&line.includes('\\end{proof}'))+1
  if(last>=first){
   const tokens=align(proof,sourceTokens(lines,first,last),links)
   if(c.id==='lem:crossing'&&edition)crossingProof(tokens,links)
   annotate(tokens)
  }
 }
}
export function level(c){
 if(!c.ids.length)return 'No Lean theorem linked'
 if(config.levels?.[c.id])return config.levels[c.id]
 if(c.status==='open')return 'Open conjecture'
 if(c.status==='conditional')return 'Conditional'
 if(c.kind==='passage')return 'Passage link'
 if(/^full stated conclusion/i.test(c.scope))return 'Full within stated scope'
 return 'Linked results · see limits'
}
export const labels={linked:'Source link',clause:'Clause match',related:'Related result',conditional:'Conditional'}
