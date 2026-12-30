// An editorial reading order across the two manuscripts, independent of Lean edges.
import {digest,manuscript} from './clauses.js'

const locus='e9065a352b303960117241373817571653b7a00011860aa3004d1e1c8b164405'
const path=[
 [0,3,'thm:first','e8770999ba354bbec7d941d566799a42f4ab527d190b5c8aecba993a726f74b8',
  'Locate the critical source',
  'One crossing gives a root in the closed bracket. Positivity before the bracket makes it the first. Now vary phase and modulus, retaining only p₀ < p < p₁. Paper II calls this set of critical sources the open first sheet Σ. Its image under the endpoint map is a different object.'],
 [1,0,'lem:sheet-smooth','ff67899cc5e2c237aaf48c0db1e2811387659884c96bd6f7f3a6901c1430e4fb',
  'Find the tangent plane',
  'On Σ the phase derivative of J₂ is nonzero, so the equation J₂ = 0 cuts out a smooth surface. Its tangent vectors annihilate dJ₂. To test for a fold we need to know whether the direction lost by the endpoint map lies in that plane.'],
 [1,1,'lem:first-variation','d3a4411d09a0230227bf8ec33250e26ad6321f7ca09d0cd1c861ec3c756b3def',
  'Remove the time component',
  'Pair a variation with terminal momentum. The two angular columns contribute zero and the time column contributes its coefficient. A variation in the kernel has zero endpoint motion, so its time coefficient must vanish.'],
 [1,2,'prop:kernel','85c56e87933a281d2ec70fa2585705255e26e5c952246c69e2707fcfc7317bab',
  'Identify the lost direction',
  'The angular columns are dependent at a critical source. On Σ the heading row is nonzero because θ<sub>ψ</sub> ≠ 0. Rotating that row gives the kernel direction v = (θ<sub>k</sub>, −θ<sub>ψ</sub>, 0). Differentiating along the geodesic in time would test a different direction.'],
 [1,3,'thm:fold-identity','15821166922474b3d2f8926ed355d0a5a7f09000bff65f1c50379d7ed68ff5dd',
  'Test whether the kernel crosses the sheet',
  'Differentiate J₂ along v at fixed physical time. The sign of this derivative is the sign of −SQ. The midpoint sine S is nonzero on Σ, so it remains to exclude Q = 0. This reduction alone does not give the sign of Q.'],
 [1,4,'thm:fold','2cf7842f500546394af32541abe122516ea2b9285535be511c173ca513b011aa',
  'Finish the sign test',
  'The certificate and bracket inequalities give Q > 0. Thus dJ₂(v) ≠ 0 and the kernel crosses the surface. The paper applies the fold criterion. The linked Lean results establish transversality on Σ. A proof of the local Whitney normal form remains open in this formalization. The edge needs a separate continuation argument.']
]

export async function foldGuide(book,claim,fragment,lines,books){
 const index=path.findIndex(([i,j])=>i===book&&j===claim)
 if(index<0||!globalThis.crypto?.subtle||books[0]?.sha!==manuscript||books[1]?.sha!==locus||
    path.some(([i,j,id])=>books[i].claims[j]?.id!==id))return ''
 if(await digest(fragment)!==path[index][3]||await digest(lines.join('\n'))!==books[book].sha)return ''
 const rows=path.map(([i,j,,,title,reason],n)=>{
  const label=(i?'II':'I')+' · '+books[i].claims[j].number+' · '+title
  const heading=n===index?'<b aria-current="step">'+label+' · Here</b>':
   '<button data-fold="'+i+','+j+'">'+label+' →</button>'
  return '<li>'+heading+'<p>'+reason+'</p></li>'
 }).join('')
 return '<details class="foldPath"><summary>From first time to fold · '+(index+1)+' of '+path.length+'</summary>'+
  '<small>Editorial reading path · Papers I and II</small>'+
  '<p>Why can a geodesic touch the critical sheet in the time direction while the endpoint map still has a fold? Follow the kernel instead.</p>'+
  '<ol>'+rows+'</ol>'+(index===5?'<button data-sign>Trace the sign test in Lean →</button>':'')+'<details><summary>Would a smooth critical sheet and corank one suffice?</summary>'+
  '<p>Compare the maps (x, y, z) ↦ (x, y, z²) and (x, y, z) ↦ (x, y, z³ + xz) at the origin. Both have rank two and kernel along z. Their determinants are 2z and 3z² + x. Both zero sets are smooth. Along the kernel the derivatives are 2 and 0, respectively. Only the first passes the transverse fold test.</p></details></details>'
}
