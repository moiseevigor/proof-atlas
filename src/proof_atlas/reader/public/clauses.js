import {escape as e,follow} from './term.js'
import {binderUses} from './locate.js'

const fragment='e8770999ba354bbec7d941d566799a42f4ab527d190b5c8aecba993a726f74b8'
const crossing='da99489913bf6317ca113c4a8cd32acd00c13f689b9539b181ecf72aa415416b'
export const manuscript='69d016b9c5f96c98ac0fc534838f99af7d8c05095c53c8a3a1a5dfbd0b2f694d'
export const digest=async text=>Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',new TextEncoder().encode(text))),n=>n.toString(16).padStart(2,'0')).join('')
export async function matchesEdition(html,lines,book,claim='thm:first'){
 if(!['thm:first','lem:crossing'].includes(claim))return false
 const expected=claim==='lem:crossing'?crossing:fragment
 return !!globalThis.crypto?.subtle&&book.sha===manuscript&&await digest(html)===expected&&await digest(lines.join('\n'))===manuscript
}

export const clauses=[
 ['phase','Parameters and phase','Periodicity explains why adding a full turn leaves the root unchanged. The quantified domain also requires the modulus and phase conventions.'],
 ['root','Exactly one root, none earlier','The indexed links concern stationary time and inverse branches. The guide traces the two scalar claims separately and shows a new Lean lemma combining them on real phase lifts.'],
 ['time','From a root to a time','The physical time is the scaled root multiplied by 2k. Least means that it is attained and that every other positive stationary time is at least this large.'],
 ['continuity','Joint continuity','The declaration uses a circle of circumference one. Relating the paper’s local lift to this coordinate requires the change of phase by 2K(k).'],
 ['branches','The two inverse branches','The inverse formula gives the signed phases. The pair and its cardinality are consequences. A phase count alone does not give the inverse formula.'],
 ['extrema','Extremes and their phases','The range gives the endpoint values. Identifying which phases realize them also requires the equality conditions.'],
 ['cut','Comparison with the cut time','The comparison uses a published identity. Inspect its role in the proof below.']
].map(([key,title,scope])=>({key,title,scope}))

export function clauseText(root,key){
 const nodes=root.querySelectorAll('[data-clause="'+key+'"]')
 if(!nodes.length)return ''
 const range=document.createRange()
 range.setStartBefore(nodes[0])
 range.setEndAfter(nodes[nodes.length-1])
 const excerpt=range.cloneContents()
 for(const math of excerpt.querySelectorAll('.math')){
  math.replaceWith('$'+math.querySelector('annotation').textContent+'$')
 }
 return excerpt.textContent.replace(/\s+/g,' ').trim()
}

export function cutStep(z,t){
 if(t.sha!=='4cb4cdb4c1b46c7183a358289c2233f3ae3a2eb2b31833c92fb956b6c29f34ca')return ''
 const type='type'+'/body'.repeat(5),value='value'+'/body'.repeat(5)
 const at=path=>follow(z,path).node
 const payload=path=>z.payloads[at(path)]
 const uses=binderUses(z,value)
 const use=uses.at(1)
 const result=type+'/body/body/arg/body/arg'
 const bound=result+'/fn/arg'
 const branch=result+'/arg'
 if(uses.total!==1||payload(type).binderName!=='published_cut_formula'||
    payload(value).binderName!=='published_cut_formula'||at(type+'/domain')!==at(value+'/domain')||
    payload(type+'/domain/fn/fn/fn').name!=='Eq'||payload(bound+'/fn/fn/fn/fn').name!=='LE.le'||
    payload(branch+'/fn/fn').name!=='Iff'||t.path!==use.slice(0,-4)+'/fn'.repeat(4))
  throw Error('Cut comparison evidence changed')
 const open=(path,text)=>'<button data-route="'+e(path)+'">'+text+' →</button>'
 return '<section class="cutSteps"><h4>What does this proof establish?</h4>'+
  '<p><b>1. Input.</b> The paper cites Sachkov (2010), Theorem 3.3, for the identity t<sub>cut</sub> = 2kp₀. Lean starts this comparison with that equality.</p>'+
  '<button data-cut-cite>Find the citation in the proof →</button>'+open(type,'See the assumption')+
  '<p><b>2. Use.</b> The proof passes this equality to the comparison lemma as its last argument.</p>'+
  open(use,'Follow the single reference')+
  '<p><b>3. Conclusion.</b> Since k is positive and the scaled root is at least p₀, multiplying by 2k preserves the bound. Equality occurs precisely at phase −p₀ modulo 2K.</p>'+
  open(bound,'See the inequality')+open(branch,'See the equality condition')+'</section>'
}
