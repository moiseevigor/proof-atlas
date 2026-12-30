// A lexical locator. It suggests where to read, never a proof of correspondence.
const symbols={alpha:'α',beta:'β',gamma:'γ',delta:'δ',epsilon:'ε',theta:'θ',lambda:'λ',mu:'μ',nu:'ν',pi:'π',rho:'ρ',sigma:'σ',tau:'τ',psi:'ψ',phi:'φ',omega:'ω',xi:'ξ',eta:'η',Phi:'Φ',Omega:'Ω',Delta:'Δ',ell:'ℓ',le:'≤',leq:'≤',ge:'≥',geq:'≥',ne:'≠',neq:'≠',cdot:'*',times:'*',in:'∈',sin:'sin',cos:'cos',tan:'tan',min:'min',max:'max'}
const token=/[\p{L}_][\p{L}\p{M}\p{N}_'!?]*|\d+|:=|=>|->|<=|>=|[^\s]/gu
const relations=new Set(['<','>','≤','≥','=','≠','∈'])
const flipped={'<':'>','>':'<','≤':'≥','≥':'≤'}
// Edition-scoped translations of notation. A rule generates search tokens,
// never a line number. Keep identifiers, endpoints and inequalities distinct.
function notationTokens(tex,sha){
 if(sha==='69d016b9c5f96c98ac0fc534838f99af7d8c05095c53c8a3a1a5dfbd0b2f694d'){
  const bound=tex.replace(/\s+/g,'').match(/^\|(u'|T_[12])\|(?:=|\\ge)(1|\|T_[12]\|)$/)
  if(bound){
   const term=x=>x==='1'?'1':x==="u'"?'|deriv (lift J) p|':'|(A).'+x.replace(/[|_]/g,'')+' p|'
   const l=term(bound[1]),r=term(bound[2])
   return [(tex.includes('=')?l+' = '+r:r+' ≤ '+l).match(token)]
  }
 }
 if(sha==='6d3cffee6e81bcd0b40b734e9b7f52d7e0a58fdaa72af937e7982b764e09678e'){
  const speed=tex.replace(/\s+/g,'').match(/^\\lambda_3\(([0Tt])\)(=|>|\\ne)0$/)
  if(speed){
   const drive='drive (Z '+speed[1]+')'
   return [(speed[2]==='>'?'0 < '+drive:drive+(speed[2]==='='?' = ':' ≠ ')+'0').match(token)]
  }
 }
}
// Produce equivalent spellings without removing application arguments,
// changing strictness, or merging identifiers.
export function pattern(tex,sha){
 const base=basicPattern(tex,sha)
 if(!base)return
 const variants=new Map()
 const add=words=>variants.set(JSON.stringify(words),words)
 for(const words of base){
  add(words)
  const op=words.indexOf('∈')
  if(op===1&&/^I[co]{2}$/.test(words.at(-3))){
   const [a,b]=words.slice(-2)
   for(const x of [a,'('+a+':ℝ)'])for(const y of [b,'('+b+':ℝ)']){
    add([...words.slice(0,-2),...x.match(token),...y.match(token)])
   }
  }
  if(words.length===3&&['=','≠','<','>','≤','≥'].includes(words[1])){
   const [a,o,b]=words
   if(o==='='||o==='≠')add([b,o,a])
   if(a==='n'||b==='n')add(words.flatMap(x=>x==='n'?['(','n',':','ℝ',')']:[x]))
   if(a==='0'&&o==='≤'&&b==='n')add(['n',':','ℕ'])
  }
 }
 const t=tex.replace(/\s+/g,'')
 if(sha==='6d3cffee6e81bcd0b40b734e9b7f52d7e0a58fdaa72af937e7982b764e09678e'){
  const terms={
   'W=0':['AtlasSpeedLaw.gram (Z 0) = 0','gram (Z 0) = 0'],
   'W\\ne0':['AtlasSpeedLaw.gram (Z 0) ≠ 0','det3 (Z 0).2.2.2 (Z 0).2.1 (Z 0).2.2.1 ≠ 0'],
   'c<1':['⟪(Z 0).2.2.2,(Z 0).2.2.2⟫ < 1'],
   'n(T)=-n(0)':['(Z T).2.1 = -(Z 0).2.1'],

  }
  for(const s of Object.hasOwn(terms,t)?terms[t]:[])add(s.match(token))
 }
 if(sha==='69d016b9c5f96c98ac0fc534838f99af7d8c05095c53c8a3a1a5dfbd0b2f694d'||sha==='e9065a352b303960117241373817571653b7a00011860aa3004d1e1c8b164405'){
  const terms={'0<y<1':'A.X p/A.ell p∈Ioo (0:ℝ) 1','0<r<1':'A.z p/A.Dz p∈Ioo (0:ℝ) 1',
   'p>K':'J.K<p','V=0':'T.1.2=0'}
  if(Object.hasOwn(terms,t))add(terms[t].match(token))
 }
 return [...variants.values()]
}
function basicPattern(tex,sha){
 if(!tex||tex.length>160)return
 const scoped=notationTokens(tex,sha)
 if(scoped)return scoped
 const notation=tex.trim().replace(/(?<![a-zA-Z\\])([a-zA-Z])_(?:\{(\d+)\}|(\d))(?!\d)/g,(_,v,a,b)=>v+(a||b)).replace(/\\(?:,|;|!|quad\b|left\b|right\b)/g,' ')
  .replace(/\\([a-zA-Z]+)/g,(m,k)=>Object.hasOwn(symbols,k)?' '+symbols[k]+' ':m)
  .replace(/\^\{(\d+)\}/g,'^$1').replace(/[,.;]$/,'')
 if(/[\\{}_$]/u.test(notation))return
 const words=notation.match(token)||[]
 if(words.length<3||words.length>32||!words.some(w=>/^\p{L}/u.test(w)))return
 const ops=words.filter(w=>relations.has(w))
 if(ops.length===2&&words.length===5&&/^\p{L}$/u.test(words[2])&&
    /^[\p{L}\d]+$/u.test(words[0])&&/^[\p{L}\d]+$/u.test(words[4])&&ops.every(op=>op==='<'||op==='≤')){
  const [a,l,x,r,b]=words
  const interval='I'+(l==='<'?'o':'c')+(r==='<'?'o':'c')
  return [[x,'∈',interval,a,b],[x,'∈','Set','.',interval,a,b],[a,l,x,'∧',x,r,b]]
 }
 if(ops.length!==1||words.some(w=>!/^(?:\p{L}(?:['′]|\d+)?|\d+|sin|cos|tan|min|max|[><≤≥=≠∈+*/^()-])$/u.test(w)))return
 const i=words.indexOf(ops[0])
 if(i===0||i===words.length-1)return
 const variants=[words]
 if(flipped[ops[0]])variants.push([...words.slice(i+1),flipped[ops[0]],...words.slice(0,i)])
 return variants
}
const left=new Set(['{','(',':',',','∧','∨','↔','→','⊢','⟨','∀','∃'])
const right=new Set([')',',','∧','∨','↔','→',':=','⟩','}',';'])
export function locate(variants,lean){
 if(!variants||!lean||lean.length>100000)return null
 const natural=variants.some(x=>x.join(' ')==='1 ≤ n')
 const hits=[]
 let comment=0
 for(const [index,line] of lean.split('\n').entries()){
  // Ignore nested comments and quoted material. Never join separate code fragments.
  let code=''
  for(let i=0;i<line.length;i++){
   if(!comment&&line.startsWith('--',i))break
   if(line.startsWith('/-',i)){comment++;i++;code+='  ';continue}
   if(comment&&line.startsWith('-/',i)){comment--;i++;code+='  ';continue}
   if(comment){code+=' ';continue}
   if(line[i]==='"'||line[i]==='«')return null
   code+=line[i]
  }
  // A local eventual bound cannot stand for an unrestricted assertion.
  if(code.includes('∀ᶠ')||code.includes('∃ᶠ'))continue
  const natBinder=natural&&/[(\{]n\s*:\s*ℕ[)\}]/u.test(code)&&!code.includes(':=')
  const parts=[...code.matchAll(token)]
  const xs=parts.map(part=>part[0])
  for(const words of natBinder?[...variants,['0','<','n']]:variants){
   for(let j=0;j<=xs.length-words.length;j++){
    if(xs[j]!==words[0]||!words.every((w,k)=>w===xs[j+k]))continue
    const end=j+words.length
    if(j&&!left.has(xs[j-1])||end<xs.length&&!right.has(xs[end]))continue
    if(xs.slice(j,end).join(' ')==='n : ℕ'&&(!['(','{'].includes(xs[j-1])||![')','}'].includes(xs[end])))continue
    // Reject a binder or predicate inside a negated parenthesized group.
    let depth=0,negated=false
    for(let i=j-1;i>=0;i--){
     if(xs[i]===')')depth++
     if(xs[i]==='('){
      if(depth)depth--
      else if(xs[i-1]==='¬'){negated=true;break}
     }
    }
    if(negated)continue
    let before=j-1
    while(xs[before]==='(')before--
    if(['¬','-'].includes(xs[before]))continue
    const start=parts[j].index,stop=parts[end-1].index+words.at(-1).length
    if(code.slice(start,stop)!==line.slice(start,stop))continue
    hits.push({row:index+1,start,end:stop})
   }
  }
 }
 return comment?null:hits
}

// A repeated predicate in a local proof is not a theorem hypothesis.
export function locateRegion(variants,lean,proof){
 const hits=locate(variants,lean)
 if(!hits)return null
 const cut=lean.search(/:=\s*by\b/)
 if(cut<0)return proof?[]:hits
 const head=lean.slice(0,cut).split('\n')
 return hits.filter(h=>(h.row>head.length||h.row===head.length&&h.start>=head.at(-1).length)===proof)
}
