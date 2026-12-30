import {escape as e,follow,geometry} from './term.js'

// Eq.mp takes the equality of propositions before it consumes the local proof.
export function rewriteLesson(z,archive){
 const base='value/body/body'
 const path='root.value.body.body'
 const outer=archive.entries.find(x=>x.path===path)
 const proof=archive.entries.find(x=>x.path===path+'.fn.arg')
 const arg=outer.arguments[2]
 const stage=outer.applicationJudgment.stages[2]
 const head=route=>{
  let {node}=follow(z,route)
  while(z.kind[node]===5)node=z.children[node][0]
  return z.payloads[node].name
 }
 if(head(base)!=='Eq.mp'||head(base+'/fn/arg')!=='congrArg'||
    proof.node!==follow(z,base+'/fn/arg').node||arg.path!==proof.path||
    stage.path!==path+'.fn'||stage.slot!==3||stage.kernelDomainConversion!=='PASS'||
    proof.typeRoot!==136||stage.actualRoot!==136||arg.typeRoot!==107||
    arg.expectedRoot!==107||stage.domainRoot!==107||stage.argumentText!==proof.typeText)
  throw Error('Unexpected rewrite evidence')
 const order=archive.entries.find(x=>x.path==='root.value.body.value').applicationJudgment.stages.at(-1)
 if(order.actualRoot!==68||order.domainRoot!==69||order.kernelDomainConversion!=='PASS'||
    head('value/body/value/arg')!=='JacobiCore.K_pos'||head('value/body/value')!=='JacobiCore.eps_strictMono')
  throw Error('Unexpected order evidence')
 const steps=[
  ['1. Lift the equality','From ε(0) = 0, congrArg gives P(ε(0)) = P(0). The claim concerns two propositions, each with the same right side ε(K).','/fn/arg','congrArg'],
  ['2. Substitute the inputs','Apply the function P to each input. The equality now reads (ε(0) < ε(K)) = (0 < ε(K)). This is the equality Eq.mp expects as its third argument.','/fn','Eq.mp with the equality'],
  ['3. Supply the proof','The last argument is “this”, the proof that ε(0) < ε(K). Transporting it across the equality proves 0 < ε(K), which is the goal because E = ε(K).','/arg','the local proof']
 ]
 return '<section id="rewrite"><h2>Why does the rewrite work?</h2>'+
  '<p class="question">What changes when zero replaces ε(0)?</p>'+
  '<p>Keep the right side fixed. Write P(x) for the proposition x &lt; ε(K). The three steps below explain the archived proof.</p>'+
  steps.map(([title,text,suffix,label])=>'<h3>'+title+'</h3><p>'+e(text)+'</p><button data-rewrite="'+base+suffix+'">Inspect '+label+' →</button>').join('')+
  '<details><summary>Why do the type records say 136 and 107?</summary>'+
  '<p>At the same position, the kernel recorded the type of the supplied equality before substitution.</p><code>'+e(proof.path)+'</code>'+
  '<small>Type root 136 · supplied</small><code>'+e(stage.argumentText)+'</code>'+
  '<small>Type root 107 · required</small><code>'+e(stage.domainText)+'</code>'+
  '<p>The argument summary also stores 107. Both applications of the function reduce by substitution, called beta reduction. The resulting expression matches root 107 exactly. This explains the different numbers without treating them as proof errors.</p>'+
  '<p>The archived kernel check accepted the conversion. A separate Lean replay of the stored expressions reproduced these two substitutions. Substitution alone does not explain every conversion. Even the earlier comparison 0 &lt; K uses two representations of the order on real numbers.</p></details>'+
  '<details id="order"><summary>Would reversing the inequality still work?</summary>'+
  '<p>Strict increase needs 0 &lt; K to conclude ε(0) &lt; ε(K). Both of these Lean types print as <b>0 &lt; J.K</b>. Look at how each one selects the meaning of &lt;.</p>'+
  '<small>Supplied by K_pos · root 68</small><code>Real.instLT</code>'+
  '<small>Required by strict increase · root 69</small><code>Preorder.toLT Real.instPreorder</code>'+
  '<p>The first takes the real order directly. The second takes it from the real preorder. Lean checked that these give the same order by reflexivity. Neither changes which quantity is smaller.</p>'+
  '<p><b>Reverse the operands.</b> K &lt; 0 is a well-formed proposition. The kernel rejected using the same proof of 0 &lt; K there. If K were negative, strict increase would give ε(K) &lt; ε(0) instead.</p>'+
  '<button data-rewrite="value/body/value/arg">Inspect the proof of 0 &lt; K →</button>'+
  '<button data-rewrite="value/body/value">Inspect strict increase →</button>'+
  '<p>These are results of a local Lean 4.33.1 replay. The browser checks the archived addresses. The explanations are editorial.</p></details>'+
  '<p><a href="#argument">Return to the positivity argument ↑</a></p></section>'
}

export function enableExplorer(root,z){
 for(const button of root.querySelectorAll('[data-inspect],[data-rewrite]')){
  button.onclick=()=>{
   const pane=document.createElement('div')
   const path=button.dataset.inspect||button.dataset.rewrite
   const inspect=route=>{
    pane.innerHTML='<button data-close>← Return to '+(button.dataset.inspect?'pair':'step')+'</button><code>'+e('root.'+route.replaceAll('/','.'))+'</code>'+geometry(z,{path},route)
    pane.querySelector('[data-close]').onclick=()=>{pane.remove();button.hidden=false;button.focus()}
   }
   pane.onclick=event=>{
    const route=event.target.closest('[data-route]')?.dataset.route
    if(route){
     inspect(route)
     pane.querySelector('.active')?.focus()
    }
   }
   button.after(pane)
   button.hidden=true
   inspect(path)
   pane.querySelector('[data-close]').focus()
  }
 }
}
