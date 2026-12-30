import {pattern,locateRegion} from './alignment.js'
import {fetchTerm} from './term.js'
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
// Curated source locations, never an assertion of semantic equivalence.
// Index math in the checked statement only. Both the HTML and the full
// expression packet must match. Never derive line numbers from URL input.
const sourceLocations=new Map([
 ['2286934e62540551527e954a8ec274e774148c992ed05b5470c89422ccff03eb',{
  packet:'6f3c3e5f33435c6abcf0f0c416f07069afddb88f9422757136b09b4c6a745513',
  alternative:'0e902f00ec7f44624840f26b28dbe62dfcb5e95dfec0fca66f0e65bf3a9627a9',
  math:{
   0:['equation',[9,10,15],'Second derivative and factored square'],
   1:['bounds',[12,13],'Root bounds'],
   2:['sum',[13],'Sum of the roots'],
   3:['product',[14],'Product of the roots'],
   4:['zeros',[16,17],'Contrapositive for simple zeros'],
   7:['still',[18],'Constant position'],
   8:['position',[18],'Constant position']
  }
 }],
 ['8867a0e0a3e5a8506cf21600247355032166b7a6f9a44432efd9c7d8011dda7e',{
  packet:'63f0de4650a9041a93ce0b7f3b6b3b27a02f81ecf6ba2ca5eb08697b9b9e2deb',
  math:{0:['clock',[6],'Embedding into the image'],2:['interior',[7,8,9,10],'Local regularity under a nonzero endpoint condition']}
 }],
 ['e09839ac960cde8bb9d75dbde38ea357b05573acc09f8977eea756729cb2ff4f',{
  packet:'43582d0f99580da4f77b399e813a30e766a9c94d81a7dfe7da1d60938fe1f121',
  math:{1:['positive',[4],'Interior projection'],5:['endpoint',[6],'Strict endpoint inequality under the stated condition'],6:['halfspace',[5],'Nonnegative endpoint projection']}
 }]
])
const locations=new WeakMap()
export const sourceLocation=(mark,alternate=false)=>locations.get(mark)?.[alternate?1:0]
export const sourceLocationFor=(mark,id)=>locations.get(mark)?.find(item=>item.id===id)
function locateSources(statement,terms,htmlHash,sourceHash){
 if(sourceHash!=='6d3cffee6e81bcd0b40b734e9b7f52d7e0a58fdaa72af937e7982b764e09678e')return
 const entry=sourceLocations.get(htmlHash)
 if(!entry)return
 const formulas=statement.querySelectorAll('.math')
 for(const [index,[key,rows,label]] of Object.entries(entry.math)){
  const mark=formulas[index]
  const id=mark?.dataset.links?.split(',').map(Number).find(i=>terms[i]?.sha===entry.packet)
  if(id===undefined)continue
  mark.dataset.fragment=key
  const targets=[{id,rows,label}]
  if(key==='equation'&&entry.alternative){
   const other=mark.dataset.links.split(',').map(Number).find(i=>terms[i]?.sha===entry.alternative)
   if(other!==undefined)targets.push({id:other,rows:[4],label:'Unfactored square'})
  }
  locations.set(mark,targets)
 }
}
// The locator is only evaluated on demand. A saved URL names a rendered
// formula, never trusted source rows. Recheck all its candidates on reopen.
// The display joins two distinct Lean results. Both the manuscript fragment
// and the declarations are edition-bound. Keep these out of lexical counts.
function riccati(statement,c,terms,hash){
 if(c.id!=='lem:riccati'||hash!=='35921b4e11089297ea6433b97163f5b52ce2846c857eea553bd3f6dbbe11bede')return
 const find=sha=>c.ids.find(id=>terms[id]?.sha===sha)
 const slope=find('73dd6c561674f21d43371885b40fbf1ba48362feab80c0d65d6a9484779fce07')
 const deficit=find('ec9c6bddbdb7c1cb7ea13539c392bb94d1f980de6265ba1d2caa4adeb3c05f8e')
 if(slope===undefined||deficit===undefined)return
 const math=statement.querySelectorAll('.math')
 const display=math[14],H=math[17]
 if(!display||!H)return
 function link(mark,key,targets){
  mark.dataset.fragment=key
  mark.dataset.links=targets.map(t=>t.id).join(',')
  mark.dataset.level='linked'
  locations.set(mark,targets)
 }
 link(display,'riccati-13',[
  {id:deficit,rows:[3,4],label:'(13) · Squared deficit',other:'Both bounds'},
  {id:slope,rows:[3,4],label:'(13) · Bounds for z′ and u′',other:'Squared deficit'}
 ])
 const zeros={id:slope,rows:[6],label:'Simple zeros · H(p) = 0 implies H′(p) ≠ 0'}
 const start=H.previousElementSibling
 if(start?.textContent.includes('zeros'))link(start,'riccati-zeros',[zeros])
 link(H,'riccati-zeros',[zeros])
 const rest=H.nextSibling
 if(rest?.nodeType===3&&rest.data.includes('simple')){
  const tail=document.createElement('span')
  rest.replaceWith(tail);tail.append(rest)
  link(tail,'riccati-zeros',[zeros])
 }
}
const queries=new WeakMap()
export function candidateLines(mark){
 return queries.get(mark)?.choices||[]
}
export function pickCandidate(mark,index){
 const choice=candidateLines(mark)[index]
 if(!choice)return
 mark.dataset.fragment=mark.dataset.query+'-pick-'+index
 locations.set(mark,[choice])
}
function indexFormulas(prose,sourceHash,htmlHash){
 if(!htmlHash)return
 let index=0
 for(const mark of prose.querySelectorAll('.math[data-links]')){
  if(locations.has(mark)||mark.dataset.clause||mark.dataset.contextTerm)continue
  const variants=pattern(mark.querySelector('annotation')?.textContent,sourceHash)
  if(!variants)continue
  const ids=mark.dataset.links.split(',').map(Number)
  if(!ids.length||ids.length>8)continue
  mark.dataset.query='formula-'+htmlHash.slice(0,16)+'-'+index++
  queries.set(mark,{variants,ids})
 }
}
export async function resolveFormula(mark,terms,signal,currentId,packet,read){
 const query=queries.get(mark)
 if(!query||locations.has(mark))return
 const hits=[]
 // Do not infer uniqueness from an incomplete search.
 for(const id of query.ids){
  if(signal.aborted)return
  let z
  try{
   z=read?{lean:await read(id)}:id===currentId&&packet?packet:await fetchTerm(id,terms[id],signal)
  }catch{return}
  if(signal.aborted||typeof z.lean!=='string')return
  const rows=locateRegion(query.variants,z.lean,!!mark.closest('.proof'))
  if(!rows)return
  for(const span of rows)hits.push({id,rows:[span.row],span,label:'Text match · check context',automatic:true,z})
  if(hits.length>64)return
 }
 if(hits.length>1){
  query.choices=hits.map(({id,rows,span})=>({id,rows,span,label:'Selected candidate · check context',automatic:true}))
  mark.dataset.fragment=mark.dataset.query
  return
 }
 if(hits.length===1){
  const {z,...hint}=hits[0]
  if(/^\s*[· ]*by_cases\b/u.test(z.lean.split('\n')[hint.span.row-1])){
   hint.context=true
   hint.label='Case split · Lean tests this condition here.'
   mark.dataset.contextOnly='true'
  }
  mark.dataset.fragment=mark.dataset.query
  locations.set(mark,[hint])
  return z
 }
}
// Theorem 4.1 editorial concordance. A source line may straddle two
// sentences. Bind complete clauses to this rendering and these packets.
const cellPackets={
 "cell_bracket_interior": "8f6ea11fd368a463262141094e8ef1812c33d479479f055be6a20e3292971266",
 "oriented_cell_lift": "d80201a9f1d04ab954563de1040d3216dc7ecbc336adde333c7272c9f79b0a04",
 "left_exact_time": "fb60dcf64cca81c99a97a46bddd16702c4c259d9f80f4ce2312beca16deb35e4",
 "right_exact_time": "64a34f970010907473d82d71fb2a0575d05c3d557ecd3b45b1318228e7ca2901",
 "cell_roots": "bd7b25fdfbf0d9e5aabdb68cb68c101ea09ac11b985965be09007e960102cce8",
 "cell_root_pair": "e1ef164c636aed19d9055b8ddac30490f696b01973b7f28db8b912d1863384ef",
 "exact_cell_count": "6ed59478114ccbcd0f1d2c85f353cacdf1fbe8bc9a88141935f083276258df5c",
 "determinant_crossing_order": "e92a4a7a7c689af7c47461234fa5fd4fd60e8c8f36356d12f3511c034aad776e",
 "outer_corner": "c81ddc7845ef760f280405eb7e2c7d9cbe3e524a7f761786d029fe32ae94a277",
 "inner_corner": "63f9276883a7882b16fb3537eb836a94cec45228e4c503509c0d4588375f3d29",
 "cell_quartic": "5eca94b466d923801b38d2bf5c32c4af98606918def1fe013c8f09431c1bd201",
 "stationary_time_image": "6f5ddf7aa7a0a97aa01ba8d45a53d3ac11aa3260a309a43d49c5c50a0ea27bbf",
 "physical_cell_counts": "6bd91047728dcdac7021fce556ed067fe1a938ab24b92830d990cb5a9c0c743b"
}
function cellClauses(statement,c,terms,htmlHash,sourceHash){
 if(c.id!=='thm:cells'||sourceHash!=='69d016b9c5f96c98ac0fc534838f99af7d8c05095c53c8a3a1a5dfbd0b2f694d'||
    htmlHash!=='8e936ac5a9c1b3349a9ab6516f2571ecb2427bcc7d9cf1b5212885fb7b1177a4')return false
 const ids={}
 for(const [name,sha] of Object.entries(cellPackets)){
  ids[name]=c.ids.find(id=>terms[id]?.sha===sha)
  if(ids[name]==null)return true // stale evidence: do not fall back to line guesses
 }
 const groups=[
  ['Fix','cell_bracket_interior'],
  ['$','cell_bracket_interior exact_cell_count'],
  ['and $ Within the cell $ i e $ exactly on the two open brackets','cell_bracket_interior'],
  ['and on each the phase lift $ is strictly monotone from $ to $ on $ and from $ to $ on $ with $','oriented_cell_lift'],
  ['Consequently for every initial phase the geodesic has exactly one conjugate time on each closed bracket','left_exact_time right_exact_time stationary_time_image'],
  ['and none elsewhere in $','cell_roots'],
  ['The two bracket roots are distinct except when $ and $ in that case the cell contains the single conjugate time','cell_root_pair exact_cell_count physical_cell_counts'],
  ['$','cell_root_pair exact_cell_count'],
  ['Away from this coalescence the roots are simple','determinant_crossing_order outer_corner inner_corner'],
  ['except at the interior tangency phases of Lemma where their order is exactly three','determinant_crossing_order'],
  ['the coincident root has order four','cell_quartic']
 ]
 const tokens=printed(statement.querySelector('em'))
 let offset=0
 for(const [text,names] of groups){
  const linked=names.split(' ').map(name=>ids[name])
  for(const word of text.split(' ')){
   const t=tokens[offset++]
   if(t?.word!==word)return true
   Object.assign(t,{ids:linked,level:'linked'})
  }
 }
 annotate(tokens)
 // Each formula is one printed token. Quoted spans refer to the displayed
 // statement only. Shared assumptions need not be printed in every lemma.
 const math=statement.querySelectorAll('.math[data-links]')
 // Keep inherited assumptions with the clause being reviewed. The
 // concrete theorem remains available as a separate explicit witness.
 math[0].dataset.contextTerm=ids.cell_bracket_interior
 math[0].dataset.contextNote='Assumed in J · J.k_pos gives 0 < k and J.k_lt_one gives k < 1.'
 const bindings=[
  [1, "cell_bracket_interior", 1, 30, 37, "Cell index · n = m + 1, so m starts at 0"],
  [0, "exact_cell_count", 1, 33, 56, "Explicit hypotheses in the concrete count"],
  [2, "cell_bracket_interior", 4, 5, 30, "y = X/ℓ"],
  [3, "cell_bracket_interior", 4, 41, 65, "r = z/D"],
  [11, "oriented_cell_lift", 3, 23, 37, "Derivative of the oriented lift"],
  [12, "cell_roots", 3, 15, 46, "Half-open cell"],
  [13, "cell_root_pair", 4, 13, 22, "Critical modulus via K = 2E"],
  [14, "cell_root_pair", 4, 25, 47, "Phase modulo 2K"],
  [13, "physical_cell_counts", 3, 16, 25, "Critical modulus via K = 2E"],
  [14, "physical_cell_counts", 3, 28, 50, "Phase modulo 2K"],
  [13, "exact_cell_count", 4, 23, 57, "Critical modulus via K = 2E"],
  [14, "exact_cell_count", 4, 60, 82, "Phase modulo 2K"],
  [15, "exact_cell_count", 5, 28, 39, "Common root with n = m + 1"],
  [15, "cell_root_pair", 5, 13, 26, "Common root with n = m + 1"]
 ]
 for(const [index,name,row,start,end,label] of bindings){
  const mark=math[index],id=ids[name]
  if(!mark?.dataset.links.split(',').includes(String(id)))continue
  locations.set(mark,[...(locations.get(mark)??[]),{id,rows:[row],span:{row,start,end},label,editorial:true}])
 }
 return true
}
// A proof step may use several lines, or delegate an argument to a lemma.
// Only bind a unique token sequence in a pinned fragment and declaration.
const reviewedProofs=new Map([
 ['8e936ac5a9c1b3349a9ab6516f2571ecb2427bcc7d9cf1b5212885fb7b1177a4',[
  ['$ no zero there $ On $ $ and $ have opposite signs','cell_roots',[21],'Positive after the right bracket · uses J2_pos_after_bR',3],
  ['give $ no zero there $','cell_roots',[18],'Negative in the gap · uses J2_neg_gap',4],
  ['On the two open brackets $ so $','cell_bracket_interior',[34,35,36,37,38],'Both brackets · convert the ratio bounds'],
  ['exactly one root on each closed bracket','cell_roots',[5,6],'Use uniqueness on the left and right brackets'],
  ['these bracket roots exhaust the half open cell','cell_roots',[11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],'Exhaust the cell by cases'],
  ['A common root must be the shared endpoint $ which exists exactly when $','cell_root_pair',[6,13,14],'The shared endpoint implication is supplied by coincide_imp'],
  ['the center is a root exactly when $','cell_root_pair',[15,16],'Apply center_root_iff'],
  ['Conversely under both conditions $ belongs to both brackets and solves the equation','cell_root_pair',[17,18,19,20,21],'Recover the center root'],
  ['Uniqueness on each bracket identifies both roots with $','cell_root_pair',[22,23,24,25,26],'Use uniqueness twice'],
  ['Thus the cell root set is $ in this case','exact_cell_count',[10,11,12,13,14,15,16,17],'One root · cell_root_pair gives the two candidates and a criterion for equality. In the exceptional case they coincide at the center.'],
  ['and has two distinct elements in every other case','exact_cell_count',[18],'Two roots · equality would force the exceptional case. The two candidates are distinct, so the pair has size two.']
 ].map(([phrase,name,rows,label,length])=>({phrase,sha:cellPackets[name],rows,label,length}))],
 ['eb6be1eb79cfe47c0dee983a9b2b8f2ee305acd729345a2e47ea2052d40e9872',[
  {formula:11,rows:[44,45],label:'First case · n < 1/4'},
  {formula:38,rows:[54,55],context:true,label:'Different boundary · Lean includes n = 3/4 in the middle case. The article does not.'},
  {formula:58,rows:[54,110],context:true,label:'Different boundary · Lean uses the last case for n > 3/4. Equality was handled in the preceding case.'}
 ].map(step=>({...step,sha:'678954d89ba6798695b315bdb4b0fcc8b0eed3f52f4f0511d6f3c1321e88782e'}))]
])
function proofSteps(prose,c,terms,htmlHash){
 const steps=c.proofReview?.htmlHash===htmlHash&&htmlHash?c.proofReview.steps:reviewedProofs.get(htmlHash)
 if(!Array.isArray(steps))return
 const blocks=prose.querySelectorAll('.proof')
 const grouped=new Map()
 for(const [index,step] of steps.entries()){
  const {phrase,sha,rows,label,context,formula,length,block=0}=step
  const proof=blocks[block],id=c.ids.find(n=>terms[n].sha===sha)
  if(!proof||!sha||id==null||!Array.isArray(rows)||!rows.length||!rows.every(n=>Number.isSafeInteger(n)&&n>0))continue
  const hint={id,rows,label,context,editorial:true,proof:true}
  if(Number.isInteger(formula)){
   const mark=proof.querySelectorAll('.math')[formula]
   if(!mark||locations.has(mark))continue
   mark.dataset.links=String(id)
   mark.dataset.clause='step-'+index
   mark.dataset.fragment='proof-step-'+index
   if(context)mark.dataset.contextOnly='true'
   locations.set(mark,[hint])
   continue
  }
  // Existing article annotations must never be split or silently displaced.
  if(!phrase||proof.querySelector('[data-links]'))continue
  if(!grouped.has(proof))grouped.set(proof,{tokens:printed(proof),hints:new Map()})
  const {tokens,hints}=grouped.get(proof),words=phrase.split(' ')
  const indices=tokens.flatMap((t,i)=>words.every((w,k)=>tokens[i+k]?.word===w)?[i]:[])
  if(indices.length!==1)continue
  const part=tokens.slice(indices[0],indices[0]+(length??words.length))
  if(part.some(t=>t.ids))continue
  const clause='step-'+index
  hints.set(clause,hint)
  for(const t of part)Object.assign(t,{ids:[id],clause,level:'linked'})
 }
 for(const [proof,{tokens,hints}] of grouped){
  annotate(tokens)
  for(const m of proof.querySelectorAll('[data-clause]')){
   const hint=hints.get(m.dataset.clause)
   if(hint){m.dataset.fragment='proof-'+m.dataset.clause;locations.set(m,[hint])}
  }
 }
}

// A citation and a compiled dependency are independent evidence. Their
// intersection is useful context, never a proof-line correspondence.
export function proofContext(prose,claim,books,terms){
 const result=[]
 for(const link of prose.querySelectorAll('.proof a[href^="#book="]')){
  const args=new URLSearchParams(link.hash.slice(1))
  const other=books[args.get('book')]?.claims[args.get('claim')]
  if(!other||other===claim)continue
  const pairs=claim.ids.flatMap(id=>other.ids.filter(dep=>Object.hasOwn(terms[id].links?.value??{},dep)).map(dep=>({id,dep})))
  if(pairs.length===1)result.push({...pairs[0],link})
 }
 return result
}
export function annotateClaim(prose,c,terms,lines,edition=false,htmlHash,sourceHash){
 const links=c.correspondences?c.correspondences.filter(r=>r.first).map(r=>({...r,id:r.term})):c.ids.map(id=>{
  const t=terms[id]
  return {id,name:t.name,first:t.at,last:t.at+t.quote.split('\n').length-1}
 })
 const statement=prose.firstElementChild
 const special=c.id==='thm:first'&&edition&&firstTime(statement,links)
 if(!cellClauses(statement,c,terms,htmlHash,sourceHash))annotate(special||align(statement,sourceTokens(lines,c.line,c.end),links))
 locateSources(statement,terms,htmlHash,sourceHash)
 riccati(statement,c,terms,htmlHash)
 if(c.correspondences&&c.proofs){
  prose.querySelectorAll('.proof').forEach((block,i)=>{
   const span=c.proofs[i]
   if(span)annotate(align(block,sourceTokens(lines,...span),links))
  })
  proofSteps(prose,c,terms,htmlHash)
  indexFormulas(prose,sourceHash,htmlHash)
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
 proofSteps(prose,c,terms,htmlHash)
 indexFormulas(prose,sourceHash,htmlHash)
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
