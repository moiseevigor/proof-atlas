import {follow,geometry} from './term.js'
import {matchesPosition} from './position-reviews.js'
import {digest} from './clauses.js'

const $=id=>document.getElementById(id)
const labels={
 every_move_loses:[
  ['Different destination','The new coordinates must differ from the original point. Without this premise the unchanged grid would qualify as a move.'],
  ['Premise · #2','Inside tilted i, count y, x, i from zero. The variable is the index of the replaced point.'],
  ['Conclusion · #2','The inequality premise now occupies slot zero. Count the premise, y, x. This occurrence supplies the first coordinate of the destination.'],
  ['Conclusion · #3','The original index i is now three binders away. It still selects the point being moved.'],
  ['Call to move','The theorem tests the arrangement returned by move. Open the move definition to see which points stay fixed.']
 ],
 move:[
  ['Current index','The function computes the point at each index j.'],
  ['Chosen index','The equality j = i compares that index with the single selected index.'],
  ['When equal','Only the selected index receives the replacement point p.'],
  ['Otherwise','Every other index uses the original tilted arrangement.'],
  ['Unchanged index','The old arrangement is evaluated at the very same j.']
 ],
 starting_score:[
  ['Meets 4','The first conjunct gives the threshold met by every triangle.'],
  ['Fails 5','The second conjunct denies validity at 5. Together these establish a minimum twice-area of exactly 4.']
 ],
 better_grid:[
  ['Four corners','This witness is a different arrangement. It need not be reachable by one move.'],
  ['Meets 9','The threshold of 9 exceeds 4. A single better example refutes global optimality.']
 ]
}

export const indexHash='48ce2cb58add0d709204a3ada530b4de622ecbcb8367a9e3ecd8eacfa6d97d72'
const packetHash='a69d480f0ebe25f1bd661e811a621eea445fb0a8062bb937865047dc67d61b23'

export async function moveIndex(grid,excerpt){
 const raw=await (await fetch('heilbronn-move-terms.json')).text()
 if(await digest(raw)!==packetHash)throw Error('edition')
 const data=JSON.parse(raw)
 if(data.proof!==grid.proof)throw Error('source')
 const {packets,positions}=data
 const targets=new Map()
 for(const [name,items] of Object.entries(labels)){
  const z=packets[name]
  if(z.name!=='Atlas.GridMove.'+name||positions[name].length!==items.length)throw Error('declaration')
  for(const [index,record] of positions[name].entries()){
   const {node,scope}=follow(z,record.path)
   const binder=z.kind[node]===0?scope[z.payloads[node].index].path:null
   if(node!==record.node||binder!==record.binder)throw Error('scope')
   const payload=z.payloads[node]
   const reference=binder?z.payloads[scope[payload.index].node].binderName:payload.name??payload.value
   const [title,explanation]=items[index]
   for(const [point,origin] of grid.tilted.entries())for(let x=0;x<4;x++)for(let y=0;y<4;y++){
    if(grid.tilted.some(([a,b])=>a===x&&b===y))continue
    const position=[name,index,point,x,y].join('/')
    const label=name+' · '+title+' · ('+origin.join(', ')+') → ('+x+', '+y+')'
    targets.set(position,{guide:'move',edition:'GridMove',position,point,x,y,name,index,
     declaration:z.name,path:record.path,node,binder,reference,sha:packetHash,
     proof:grid.proof,excerpt,explanation,label})
   }
  }
 }
 if(targets.size!==672||await digest(JSON.stringify([...targets.values()]))!==indexHash)
  throw Error('different move guide')
 return {targets,packets,positions}
}

export async function inspectMoves(grid,source,review){
 const {targets,packets,positions}=await moveIndex(grid,$('movePremise').textContent)
 const select=$('moveDeclaration'),tree=$('moveTree'),routes=$('moveRoutes')
 const host=$('moveReview')
 let move,refresh=()=>{}
 select.replaceChildren(...Object.keys(labels).map(name=>new Option(name,name)))
 function choose(name,index=0){
  source(name)
  select.value=name
  const z=packets[name]
  routes.replaceChildren()
  function open(i){
   const record=positions[name][i]
   for(const [k,b] of [...routes.children].entries())b.setAttribute('aria-pressed',String(i===k))
   $('moveReading').textContent='Node '+record.node+' · '+labels[name][i][1]
   function visit(path){
    tree.innerHTML=geometry(z,record,path)
    refresh=()=>review(host,path===record.path?targets.get([name,i,...move].join('/')):null)
    refresh()
   }
   visit(record.path)
   tree.onclick=event=>{
    const button=event.target.closest('button[data-route]')
    if(button){
     visit(button.dataset.route)
     tree.querySelector('.active').focus()
    }
   }
  }
  for(const [i,[title]] of labels[name].entries()){
   const button=document.createElement('button')
   button.textContent=title
   button.onclick=()=>open(i)
   routes.append(button)
  }
  open(index)
 }
 select.onchange=()=>choose(select.value)
 for(const button of $('moveQuiz').children)button.onclick=()=>{
  for(const peer of $('moveQuiz').children)peer.setAttribute('aria-pressed',String(button===peer))
  $('moveReply').textContent=(button.value==='different'?'Correct. ':'Count from the nearest binder. ')+
   'The same #2 refers to i in the premise and x in the conclusion. Follow the arrow beside each variable to its binder.'
  $('moveInspector').hidden=false
  choose('every_move_loses',1)
 }
 $('moveReturn').onclick=()=>{
  $('moveProof').open=false
  $('moveFrom').focus({preventScroll:true})
  $('moveFigures').scrollIntoView({block:'center'})
 }
 function update(i,[x,y]){
  move=[i,x,y]
  refresh()
  $('moveExample').textContent='Your move · i = '+i+', x = '+x+', y = '+y+'. The # numbers count binders, starting at zero.'
 }
 function reopen(saved,restore,link){
  const target=targets.get(saved.position)
  if(!target||(link?target.sha!==saved.sha||saved.guideHash!==indexHash:!matchesPosition(target,saved)))return
  restore(target.point,target.x,target.y)
  $('moveInspector').hidden=false
  choose(target.name,target.index)
  return target
 }
 return {update,reopen}
}
