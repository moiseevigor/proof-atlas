import {attachPositions,positionButtons} from './positions.js'
import {fetchTerm,follow,escape as e} from './term.js'
import {occurrences} from './locate.js'

export const pins={
 739:'b3ba50a12aa1d0e2e0bac4a76819f1bf4d32df2f2296ab62d5cb371eb5211281',
 1125:'69c187012887e53147d3777eac3bd92548582437a014262b54aa995ee27aa406',
 717:'808a0e58ce398d9792e98342a41d22282c8df8c98d448b295f2fd3492d34b6e2',
 716:'466121297dc622c2ded38de698716a8b4db77d5cb96703537c6c06480d476716',
 718:'8ac2beb380a2502423f68b8f440014d91e0da0f5ab2afe4a5ddb74e7dad4d11e',
 673:'84da5fd260dd505efb5d29cd22ee0ba0452fca94ffa525c9f381850b70ae7479'
}
export const steps=[
 ['Why is the kernel transverse?',
  'At fixed time write (a, b) for the heading gradient and (c, d) for the reduced Jacobian gradient. Their rows are independent because −S(bc − ad) > 0 forces bc − ad ≠ 0. Only the zero variation can annihilate both rows.',
  [['Use the strict sign',739,'JacobiConcrete.PhysicalFold.signed_first_sheet']]],
 ['Which positivity result enters the sign?',
  'The fold identity expresses bc − ad as −S times Q times a positive factor. Multiplying by −S gives a square. The proof takes the first half of a conjunction to get Q > 0 at the interior point.',
  [['Rewrite the derivative',1125,'JacobiConcrete.PhysicalFold.physical_fold_identity'],
   ['Select the first half',1125,'And.left'],
   ['Supply both bounds',1125,'JacobiConcrete.open_and_edge_Q_positive']]],
 ['Same lemma, different hypotheses',
  'The first call uses p₀ < p < p₁. The second uses p = p₁ and the extra condition 2E < K. The archived reference points to the first call. The dependency index points to the second. Only the first supplies the interior bound used above.',
  [['Interior · line 142',717,'JacobiConcrete.first_sheet_Q_pos',1,2],
   ['Edge · line 145',717,'JacobiConcrete.first_sheet_Q_pos',2,2]]],
 ['How does the certificate reach Q?',
  'The geometric estimates supply the bounds on the auxiliary variables. The algebraic lemma uses the certificate in those variables and rescales to Q. The certificate proof rewrites a positive expression with the polynomial identity.',
  [['Apply the bounds',716,'SE2Fold.Q_pos_of_sheet_bounds'],
   ['Use certificate positivity',718,'SE2Fold.certificate_positive'],
   ['Rewrite by the identity',673,'SE2Fold.certificate_identity']]]
]

export function checkBranch(z,id,term){
 if(id===717){
  const pair='value/body/body/body/body'
  const head=follow(z,pair+'/fn/fn/fn/fn').node
  const calls=occurrences(z,'JacobiConcrete.first_sheet_Q_pos')
  if(z.payloads[head].name!=='And.intro'||calls.total!==2||
     !calls.at(1).startsWith(pair+'/fn/arg/')||!calls.at(2).startsWith(pair+'/arg/')||
     calls.at(1)!==term.path||calls.at(2)!=='value'+term.links.value[716])throw Error('Different conjunction')
 }
 if(id===1125){
  const source=occurrences(z,'JacobiConcrete.open_and_edge_Q_positive').at(1)
  const binder=source.slice(0,source.lastIndexOf('/value/'))
  const projection=binder+'/value'+'/fn'.repeat(5)
  if(source!==binder+'/value/fn/fn/arg/fn/fn'||
     z.payloads[follow(z,binder).node].declName!=='Qpos'||
     z.payloads[follow(z,projection).node].name!=='And.left')throw Error('Different projection')
  return projection
 }
}

export function foldBranchLabel(term,z,path){
 if(term.sha!==pins[717])return ''
 checkBranch(z,717,term)
 if(path===term.path)return ' · Interior, line 142'
 if(path==='value'+term.links.value[716])return ' · Edge, line 145'
 return ''
}

export function foldSource(book,lines){
 const excerpt=lines.slice(451,455).join('\n')+'\n…\n'+lines.slice(481,492).join('\n')
 return {manuscript:book.sha,claim:'thm:fold',excerpt}
}

export function foldSign(modal,terms,book,lines,requested,showArticle){
 const source=foldSource(book,lines)
 const {excerpt}=source
 modal('The sign test · Paper II, 5.1','<section id="foldSign"><small>Editorial reading · Open sheet</small>'+
  '<p>Inspect a reference to check its position in the archived proof. These checks cover transversality. The local fold normal form remains a separate step.</p>'+
  steps.map(([title,text,links],i)=>'<h3>'+(i+1)+'. '+e(title)+'</h3><p>'+e(text)+'</p>'+positionButtons(links,i)).join('')+
  '<details><summary>Paper II · lines 452–455 and 482–492</summary><pre>'+e(excerpt)+'</pre></details></section>')
 const root=document.getElementById('foldSign')
 root.onclick=event=>event.stopPropagation()
 const show=()=>{
  document.getElementById('dialog').close()
  showArticle()
  const statement=document.querySelector('#reader .prose')
  statement.tabIndex=-1
  statement.focus({preventScroll:true})
  statement.scrollIntoView({block:'start'})
 }
 attachPositions(root,steps,()=> 'fold-sign',show,requested,async(i,j)=>{
  const [,id,name,rank,count]=steps[i][2][j]
  const term=terms[id]
  if(term.sha!==pins[id])throw Error('Edition changed')
  const z=await fetchTerm(id,term)
  const projection=checkBranch(z,id,term)
  return {z,name,rank,count,sha:term.sha,exact:name==='And.left'?projection:undefined}
 },source)
}
