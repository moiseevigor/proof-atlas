import {proofContext,resolveFormula,sourceLocation} from './coverage.js'
import {pattern,locateRegion} from './alignment.js'
import {digest} from './clauses.js'

// Inventory first. A sentence is a review unit, not necessarily one inference.
// Keep math, citations and reference anchors atomic even when KaTeX reflows.
export function proofUnits(prose,claim,books,terms,edition){
 const references=proofContext(prose,claim,books,terms)
 const units=[]
 for(const block of prose.querySelectorAll('.proof')){
  let parts=[]
  function flush(){
   const text=parts.map(x=>x.text).join('').replace(/\s+/g,' ').trim()
   if(text&&!/^(?:Proof\.?|[□∎◻.\s]+)$/i.test(text)){
    const range=document.createRange(),first=parts[0],last=parts.at(-1)
    if(first.node.nodeType===3)range.setStart(first.node,first.start)
    else range.setStartBefore(first.node)
    if(last.node.nodeType===3)range.setEnd(last.node,last.end)
    else range.setEndAfter(last.node)
    const marks=[...new Set(parts.map(p=>p.mark).filter(Boolean))]
    const refs=references.filter(r=>parts.some(p=>p.node===r.link))
    const ids=[...new Set(marks.flatMap(m=>m.dataset.links.split(',').map(Number)))]
    const formulas=parts.map(p=>p.node.querySelector?.('annotation')?.textContent).filter(Boolean)
    units.push({range,text,marks,refs,ids,block,formulas,edition,scope:claim.ids})
   }
   parts=[]
  }
  function visit(node){
   if(node.nodeType===3){
    const value=node.data,mark=node.parentElement.closest('[data-links]')
    let start=0
    for(const m of value.matchAll(/[.;!?](?=\s|$)/gu)){
     const end=m.index+1
     if(/(?:i\.e|e\.g|Eq|Fig|cf|resp|vs|etc)\.$/i.test(value.slice(0,end)))continue
     parts.push({node,start,end,text:value.slice(start,end),mark})
     flush();start=end
    }
    if(start<value.length)parts.push({node,start,end:value.length,text:value.slice(start),mark})
   }else if(node.nodeType===1){
    if(node.matches('.math,a,.citation')){
     const tex=node.querySelector('annotation')?.textContent
     parts.push({node,text:tex?'$'+tex+'$':node.textContent,mark:node.closest('[data-links]')})
    }else{
     for(const child of node.childNodes)visit(child)
     if(node.matches('p,li'))flush()
    }
   }
  }
  visit(block);flush()
 }
 return units
}
export function dependencyRow(code,name){
 const leaf=name.split('.').at(-1)
 const lines=code.split('\n'),cut=code.search(/:=\s*by\b/)
 if(cut<0)return
 const matches=[]
 for(const [i,line] of lines.entries()){
  if(i<code.slice(0,cut).split('\n').length-1)continue
  if(line.split('--')[0].match(/[\p{L}_][\p{L}\p{N}_'!?]*/gu)?.includes(leaf))matches.push(i+1)
 }
 if(matches.length===1)return matches[0]
}

// Reviewed article passage, Lean packet, row and premise fingerprints.
const decisions=new Map([
 ["243c3e8a711845c34f08127d29d8e5218ecf7d860a3e63402f733d87bb9f56b0",["part","The interior crossing result gives the interior orders. The coincident endpoint needs a separate argument."]],
 ["94967e9738b1c6226dd17ad14e284df5ae2b7e0e39919f0d504a57d6ca81cb9e",["yes","Pair the zero endpoint variation with the terminal covector. First variation gives zero time component."]],
 ["d855311f5b75529891d99fdaf786072beccab93c9d4094cdc0f3bda4324cc5bc",["part","The circle identity supplies a reduction rule for c². The residual calculation uses several more identities."]],
 ["492f1effffb8d5fd6168c903cb68048fbe8db116bad08efbd7834f99218ba2ac",["part","A kernel vector has zero time component. The remaining differential equations identify the kernel."]],
 ["6f0efb98c0315ff0916fe0479d84ce80cde084c4c7578394c0a72b39b833232c",["yes","Rewrite the endpoint in the half-angle chart using the atlas identity."]],
 ["8c4eddf0575d50a479d412abb5d7aa97e0e1c5b6a41a41d40d08226b95f7681b",["no","Positivity of Q alone does not establish transversality or immersion."]],
 ["90138152bcd3ef6ef2945269be7df0a7a7cda7c4bafb1e020e9a9550105415dd",["part","Q is positive. The determinant also requires the projection factorization."]],
 ["3f1a6adbcd33bc1835d0ea4fe6ecb3682a60964e83fa44a71e585e787e76a241",["part","The three bounds are inputs to the estimate. The sign of the final product still needs proof."]],
 ["e681b360c46b3a5e726ad12deef36f28c77643f973c40d74aac0c57aa6bbd259",["yes","Left bracket membership puts p above K. This is the lower bound used in the energy estimate."]],
 ["59335c7907cf8d43fa8d59623cbaca45502621dcbaaaf354bae096b61c85ec8c",["part","The quadratic lemma supplies the interior root. Curvature requires a separate check."]],
 ["059eb8b6ba986de2ebf0aaec10f31016181a48a928dc9e590da1d01c135e34c0",["no","This line extracts a polynomial root, not the integral bounds for reconstruction."]],
 ["daff5b184a89693d2bb403044ff0763e57ac7732455a64e2cf14c74cd03fd53b",["no","The line proves a denominator is nonzero for factorization. It does not derive analytic continuation."]],
 ["68874e3333f68f7e3bd40a79553556bd372cbd4316f40fd2cf6c52b84709a566",["no","A derivative identity does not identify which quadratic branch tends to zero."]],
 ["1a56880d47086ecdbde6444ed9399e371810af306a1e1dcfb76a006a74e59045",["yes","Positivity of the remainder and the other summand gives b > 0. This locates only the b inequality."]],
 ["3c84fa1cb46253a34960a40161622ac6c9e7ec4e7ea269af54de968d9ee7a7c8",["part","The bracket characterization relates a hit to an integer level. Criticality is an additional condition."]],
 ["c4f5117a5aecacd81b4cbf55fd6688660eb90bb28199ee717888b2631f189c79",["no","The scaling identity rewrites Q. It supplies no positivity conclusion by itself."]],
 ["1d35a575316bdb4fe12c291de8ed8c34197b60e9c3929a335cffb7882c01c85a",["yes","The upper-edge equation gives the endpoint constraint after moving the second term to the other side."]],
 ["5a3ce4724d666ce190e7dd2d7cddc1996827c88597b1f3c91a67b14f0697f544",["part","Lean obtains positivity from a coordinate bound. The article uses positivity in the opposite direction."]],
 ["71deaa3286920de711bea6e0d9192c56cd63c3616b038c2d47ffae6ef61f4087",["yes","The face constraint on r gives h < 1/2."]],
 ["cb87081bc137ab9fa6a0771e1d6aa0dcac51f164ee41ed6ea39e5ae948fd6308",["part","This branch tests h < 1/2. Neither endpoint estimate follows from the test alone."]],
 ["4f46b3b54b329d801768cf9b6e35ce0cec62c990ce1a636b381effbbe681e69b",["no","This line bounds h at a particular face. The article is evaluating an endpoint under a conditional bound."]],
 ["748c42c98da21cd05c21c88de0a2332645e0d3d8ae6915d6d4c84b37ff7f30a7",["yes","The nonzero heading excludes the zero of the tangent in the half-angle chart, giving W ≠ 0."]],
 ["23b8f0008d34ebb8197d6fe1cace777fa627ed5a42c763bbf00ff6e3b8d699a1",["part","The exclusion lemma applies once the target inequalities are verified. Eventual validity needs those bounds."]],
 ["8f76453a6d3f6afddee5db8b22ddc06ca69cd516053bdbbc3c3d9dee13986ae9",["no","A bound on the modulus does not eliminate nonzero periods."]],
 ["6c92bbc11371bb9792b365626a80fb478a43bde88bc01e9d9e5b2cc56af03822",["no","A modulus bound is not the Rolle argument for the number of roots."]],
 ["9ebb083d560d3b04fc01a90a9e150d9604fd4f461e53e9ade602cded11bc647d",["part","Large radius supplies R > 2. Solving the signed equation requires another step."]],
 ["903c8c3c4335e99c94d3e7caee9c27973487af8058eacd11e5d896f9c476fb0a",["yes","Apply the long-radius function to the equality case to get R = C."]],
 ["c16467133eb91b2c96e4222bdfe4792e5312be0a34e46bafc94e0e27acab2cbe",["yes","Strict increase below the crossing gives R < C."]],
 ["d61f2f82b7b6fc138f5c785142157d2fd817735205235a73844c452fce907eb8",["yes","Strict increase above the crossing gives C < R."]],
 ["875e66df65ecebbd2b26f8dc54f2464fb4131460d9fa29b016faf74ce18e1c81",["yes","Substitute the signed count into the finite-cardinality criterion to obtain finiteness."]],
 ["92d5fcdbc0ff7e46afed38906da62d1b560390021d7bca59265375b685c97a20",["yes","The energy bounds and the positive square root put k in the open unit interval."]],
 ["f019f45c249a28fb82273156397c0c86057db2e7fc4a25921e99a5004b4f24f2",["no","This bound uses a large drift case. It does not force the stated trigonometric values."]],
 ["f6b651be41da2a467d0c520fed6f74bd7d9e4b2f8c1254f8834a573cf96b01e0",["part","Positive time gives a positive parameter. The barrier inequality needs a separate argument."]],
 ["37eba11ad5a1a73d05a1a0de06f06ffbf4fb82c53f7781c37da81e1796d5dae6",["no","Positivity of V in an asymptotic estimate does not establish a derivative sign."]],
 ["d0d94b7b59a76d2e48df50d438e8d25f57f2e933d7935ab048fc308ccd73399d",["no","Positivity of V in an asymptotic estimate does not establish the derivative or limit of J."]],
 ["9ae7f580f2e04d7846ebca251af35674efc9e66d678dfed5e5fc2bd1922203c6",["yes","The zero second coordinate and nonzero norm exclude a zero first coordinate, so its absolute value is positive."]],
 ["18dfb8187446b09371b283a45d7e890e8a52b752ea656b8c419c69b665c5dd1f",["part","Lean opens the large-modulus case here. The contradiction comes later."]],
 ["1d134d2baf019c055f8f25fe6b5dee90b8c9c5daee363266885c05a05fafe69d",["yes","The sector inequalities force period zero. The pre-cut conclusion needs the next argument."]],
 ["4b6bc929b5fe24dee91433ec074effdb7005a9ad9b3201708cc9a2bb67baaf35",["part","The momentum formula supplies an input to the order comparison. It does not prove the integral inequality."]],
 ["48fd22cf5ea6011f096dc31ee66631fae65b77b07b53964ee747732b178d676f",["part","The exclusion covers the equilibrium classes subject to the target restrictions."]],
 ["e1fc49fc33fc5b6c5597150dd9e351e6f00af0761764b8105a2211266db4c73c",["part","This line derives n > M in one branch. The count uses a separate lemma."]],
 ["00cf5af5c0552a48b7d29ad07e771e56f4e3740724ef2672fe055214660795fb",["part","The angle interval gives the sign of the sine. This is a premise for the product bound."]],
 ["86df93e9b7981fab0c45d56450feeade279d59167f6088a1df317853463507cb",["yes","The lower bounds on the period index and elliptic integral give e > 2."]],
 ["35464b663a82a06a6575a3dd99ef9c34a8d73e3824ab291f233ec33e2cb44dc1",["yes","Use the scaled relation for q and the positive factors to obtain q > e."]],
 ["627b78bfb56384612ff7681d47e076fd241d2ff754cc94e1b6fab4a49e911607",["part","Lean derives the inequality from noncriticality. The article takes it as the case assumption."]],
 ["ab8a44e61b87b39fd04f4f9a52aa855b36028f4745db29eceee7a06b5f8f99e0",["no","One limit point cannot establish the stated description of the entire boundary fiber."]],
 ["c8bfa0f42518ab07019451ad74440679556b76a55e8fdf0fbcb5f427c24b43be",["part","The local inverse is an ingredient. Moving a subarc to the origin also requires the rigid motion argument."]],
 ["e5aac4592b08a6f04b032b443ed46a983adb43be215ee6b191f3abf922bacf51",["yes","Restrict the arc and apply reversal to obtain a reversed cuspless arc."]],
 ["1b73269cfdc0168ad9fb0ee7a016e9e6a6d2f5af116f9111888bbb711e6991aa",["part","The common-time comparison yields the same bound on k. The integral identity is proved outside this line."]],
 ["affa54cca38b3b6f7662b191cb6b51f34ee6e3dd1c26b8d791d64d0e0275392a",["no","Interior absolute continuity is not the derivative bound or the limit at the initial endpoint."]],
 ["b6aaf04528c767cd1541e551e843f3f2c91af05782e18f8ac028dca837f6fc86",["part","Lean extracts a local inverse and injectivity. This line alone is weaker than a diffeomorphism."]],
 ["febb5416685a6dd1678c990d61174cdc8b039857a450721690ef6dcac42a3ee6",["part","The escape estimate yields a bound used for compactness. Subsequence convergence requires more."]],
 ["88bddda6d610530bfcffc702dbe91171014bd0d61f62fb354452f3f34a339f0e",["part","The integral estimate contributes to a bound. It does not give the convergent subsequence."]],
 ["069c5918eed8f6cc701ea84ba5f262c5ee45b040ec77128a8fd3e5c700cc83fd",["no","The selected component is a lower estimate. This sentence calls for the upper bound on the integral."]],
 ["481da6384edb9240578997767939e334382fb084ed99508befae558d9e84bfdc",["part","The return hypothesis excludes b = 0. The article takes that condition as the starting case for solving the equation."]],
 ["18cf8d200df59f907abf7bd77f8684eae60d6cda99ef73814d1362223e8cdcc0",["part","The chart result supplies interior regularity. The scaling identity is additional."]],
 ["dea6e25d7881535ef77404cf7baf99b3ec23b9f98f634fb553fbde220bd6a88f",["yes","Substitute q₀ = μ Wᵈ. Positivity of both factors gives q₀ > 0."]],
 ["1dbb28a786e6898ad96e6e3b4de585f6b98a9bbc78ffe2609faa94a13a5f4543",["yes","Substitute d = 4 E q₀ Dₖ. The four factors are positive, so d > 0."]],
 ["6ac59ea79a8e817fdb88eab552d4a91ec6dbea498eb34bd912751d787558acfe",["yes","Equality of endpoints for the two admissible edge arcs gives equality by injectivity."]],
 ["20fbb812c9634c2dad429e76d6a08c9d72dcfd003b4bb2a7f59026ef7951b298",["part","The inverse supplies a local sheet. The ball and half-ball description requires a chart argument."]],
 ["d07c6d5487aae1e6d9a9eeef022567b9d365c3c0c873124f069eae3ed942607b",["yes","Arc uniqueness forces equal initial data for the proposed distinct arcs, giving the contradiction."]],
 ["6ec68c4234f58907297435430b2a3b6d1b03207b9723a1e4c789dbaaa8ace239",["part","Classification yields invariants. Transport to a vertex uses the subsequent angle argument."]],
 ["ac838a4b1470942fc320ddf5efefdc161d85e1a17dab641795374752a3fba8f3",["part","The realization gives a vertex family. Dependence only on the two invariants requires further reasoning."]],
 ["1a3ca14574533f0a648175641c4981d11fe534c993b0220346f6f35d355e5e00",["part","The rotation formula covers one determinant. The second determinant needs its own calculation."]],
 ["1113c951af367c60b8262ec98fd7d5c54f2c43ec8848088439d8eb1e6cf71283",["no","The weighted identity relates two slopes. It does not give both explicit values at zero."]],
 ["c2e95145454153f8be971f2813f96969217321717faf9f0896505c7bab679a02",["yes","The corner inequality at j = 1 gives strict positivity of the right-hand side."]]
])

// Search complete typed local conclusions even outside quoted article spans.
// Ambiguous occurrences and mere conditions do not establish this link.
async function localGoals(unit,terms,read){
 const hits=[]
 for(const tex of unit.formulas){
  const variants=pattern(tex,unit.edition)
  if(!variants)continue
  const found=[]
  for(const id of unit.scope){
   const code=await read(id)
   if(!code)throw Error('Missing Lean source')
   const rows=locateRegion(variants,code,true)
   if(!rows){found.length=0;break}
   for(const span of rows){
    const line=code.split('\n')[span.row-1]
    if(/^\s*·?\s*have\s+\S+\s*:\s*$/u.test(line.slice(0,span.start))&&/^\s*:=/.test(line.slice(span.end)))found.push({id,row:span.row,goal:tex})
   }
  }
  if(found.length===1)hits.push(found[0])
 }
 return hits
}
export async function inferUnit(u,hash,terms,read){
 const links=[]
 for(const {id,dep} of u.refs){
  const code=await read(id)
  if(!code)throw Error('Missing Lean source')
  const row=dependencyRow(code,terms[dep].name)
  links.push({id,dep,row,name:terms[dep].name})
 }
 for(const m of u.marks){
  await resolveFormula(m,terms,new AbortController().signal,null,null,read)
  const hint=sourceLocation(m)
  if(hint&&!links.some(l=>l.id===hint.id&&l.row===hint.rows[0]))links.push({id:hint.id,row:hint.rows[0],hint})
 }
 for(const goal of await localGoals(u,terms,read)){
  const existing=links.find(l=>l.id===goal.id&&l.row===goal.row)
  if(existing)existing.goal=goal.goal
  else links.push(goal)
 }
 for(const l of links){
  const {id,row,hint,dep}=l
  if(!row){
   l.verdict='context'
   l.note='Shared citation without a unique proof line.'
   continue
  }
  const lines=(await read(id)).split('\n')
  l.rows=hint?.rows??[row]
  l.line=l.rows.map((n,i)=>(i&&n!==l.rows[i-1]+1?'…\n':'')+lines[n-1]).join('\n')
  if(hint?.editorial){
   l.verdict=hint.context?'context':'editorial'
   l.note=hint.label
   continue
  }
  l.strict=u.ids.length===1&&u.ids[0]===id&&!hint?.context
  l.key=await digest(JSON.stringify([hash,u.text,terms[id].sha,row,dep!=null?terms[dep].sha:null]))
  const [v,note]=decisions.get(l.key)??['unreviewed','The source overlaps. The inference needs review.']
  l.verdict=v
  l.note=note
 }
 return links
}
