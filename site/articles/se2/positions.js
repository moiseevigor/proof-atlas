import {clauseText,manuscript} from './clauses.js'
import {positionReview} from './position-reviews.js'
import {escape as e,follow,geometry,fetchPacket} from './term.js'
import {occurrences} from './locate.js'

export function positionButtons(links,i){
 return '<div class="positions">'+links.map(([label],j)=>'<button aria-expanded="false" data-position="'+i+','+j+'">'+e(label)+' ↗</button>').join('')+'</div>'
}

export function checkedPath({z,name,exact,rank=1,count=1}){
 const hits=exact?null:occurrences(z,name)
 const path=exact||hits.at(rank)
 const {node}=follow(z,path)
 if((hits&&hits.total!==count)||!path.startsWith('value/')||z.kind[node]!==4||z.payloads[node].name!==name)
  throw Error('Changed reference')
 return path
}

export function guideTarget(guide,steps,i,j,clause,{z,name,scope='Packet',sha},path,source){
 const [title,explanation,links]=steps[i]
 return {guide,position:i+','+j,clause,
  ...(source||{manuscript,claim:'thm:first',excerpt:clauseText(document.getElementById('reader'),clause)}),
  title,explanation,label:links[j][0],declaration:z.name,reference:name,path,scope,sha}
}

export function attachPositions(root,steps,clauseFor,showClause,requested,lookup,source){
 for(const button of root.querySelectorAll('[data-position]'))button.onclick=async()=>{
  const existing=root.querySelector('.position')
  const toggle=button.getAttribute('aria-expanded')==='true'
  existing?.remove()
  for(const other of root.querySelectorAll('[data-position]'))other.setAttribute('aria-expanded','false')
  if(toggle)return
  button.setAttribute('aria-expanded','true')
  const [i,j]=button.dataset.position.split(',').map(Number)
  const box=document.createElement('section')
  box.className='position'
  box.textContent='Checking proof packet…'
  button.parentElement.after(box)
  try{
   const {z,name,exact,rank=1,count=1,sha,context,scope='Packet'}=await lookup(i,j)
   if(!box.isConnected)return
   const path=checkedPath({z,name,exact,rank,count})
   box.innerHTML='<small>Lean 4.33.1 · Matched proof reference</small><code>'+e(z.name)+'</code>'+
    '<div class="inspection"></div><details><summary>'+e(scope)+' SHA-256</summary><code>'+e(sha)+'</code></details>'+
    '<button>Return to explanation ↑</button> <button class="passage">Show article clause →</button>'
   const tree=box.querySelector('.inspection')
   const clause=clauseFor(i)
   const target=guideTarget(root.id,steps,i,j,clause,{z,name,scope,sha},path,source)
   if(requested?.fromSearch&&requested.target.position===button.dataset.position&&
      Object.entries(requested.target).some(([k,v])=>target[k]!==v))throw Error('Changed search target')
   const review=positionReview(box,target,requested?.id&&requested.target.position===button.dataset.position?requested:null,undefined,requested?.onSave)
   const show=route=>{
    tree.innerHTML=geometry(z,{path},route)
    review(route)
   }
   if(context){
    const controls=document.createElement('div')
    controls.className='switch proofContext'
    for(const [label,constant,route] of context(path)){
     const {node}=follow(z,route)
     if(z.kind[node]!==4||z.payloads[node].name!==constant)throw Error('Changed context')
     const jump=document.createElement('button')
     jump.textContent=label+' · '+constant
     jump.onclick=()=>show(route)
     controls.append(jump)
    }
    if(controls.children.length)tree.before(controls)
   }
   tree.onclick=ev=>{
    ev.stopPropagation()
    const hit=ev.target.closest('[data-route]')
    if(hit)show(hit.dataset.route)
   }
   box.querySelector('.passage').onclick=()=>showClause(clause)
   box.querySelector(':scope > button').onclick=()=>{button.click();button.focus();button.scrollIntoView({block:'center'})}
   show(path)
   button.scrollIntoView({block:'start'})
   if(requested?.fromFinder||requested?.fromSearch){
    const heading=root.querySelectorAll(':scope > h3')[i]
    heading.tabIndex=-1
    heading.focus({preventScroll:true})
    heading.scrollIntoView({block:'start'})
   }else if(requested?.target.position===button.dataset.position)box.querySelector('.positionReview summary').focus()
  }catch{
   box.textContent='Matching Lean position unavailable. The explanation remains editorial.'
  }
 }
 if(requested){
  const button=[...root.querySelectorAll('[data-position]')].find(b=>b.dataset.position===requested.target.position)
  if(button)button.click()
  else root.insertAdjacentHTML('afterbegin','<p>Saved position unavailable in this guide.</p>')
 }
}

export function attachPacketPositions(root,steps,packets,showClause,requested,inspect){
 attachPositions(root,steps,()=>root.id,showClause,requested,async(i,j)=>{
  const [id,sha,source]=packets[i]
  const data=await fetchPacket(id,sha)
  const bundle=id==='extrema'
  const z=bundle?data[source]:data
  if(z.name!==source)throw Error('Wrong declaration')
  const [,name,rank,count]=steps[i][2][j]
  return {z,name,rank,count,sha,context:inspect?.(i,j),scope:bundle?'Bundle':'Packet'}
 })
}

// Auxiliary paths are inspectable independently of the guide review ledger.
export function inspectionButton(host,row,z,path,label,intro){
 const button=document.createElement('button')
 button.textContent=label
 button.setAttribute('aria-expanded','false')
 row.append(button)
 button.onclick=()=>{
  const toggle=button.getAttribute('aria-expanded')==='true'
  host.querySelector('.routeProof')?.remove()
  host.querySelector('[aria-expanded=true]')?.setAttribute('aria-expanded','false')
  if(toggle)return
  button.setAttribute('aria-expanded','true')
  const box=document.createElement('section')
  box.className='routeProof why'
  box.innerHTML=intro+
   '<div class="inspection"></div><button>Return to explanation ↑</button>'
  const tree=box.querySelector('.inspection')
  const render=route=>{tree.innerHTML=geometry(z,{path},route)}
  tree.onclick=event=>{
   const target=event.target.closest('[data-route]')
   if(!target)return
   render(target.dataset.route)
   tree.querySelector('.active').focus()
  }
  box.lastElementChild.onclick=()=>{
   button.click()
   button.focus()
   button.scrollIntoView({block:'center'})
  }
  render(path)
  row.after(box)
  row.scrollIntoView({block:'start'})
 }
}
