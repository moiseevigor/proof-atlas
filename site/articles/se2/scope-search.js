import {escape as e,follow,ports} from './term.js'

const labels={path:'Use',binder:'Binder',entry:'First address in scope'}
const button=(text,path)=>'<button type="button" data-go="'+e(path)+'">'+e(text)+'</button>'

export function searchForm(prompts){
 return '<div id="searchScope"><p>Find each use by its mathematical role. In an application, arg is the last supplied argument. Follow fn to see the earlier arguments. For Eq.mp, the four arguments are the source proposition, target proposition, equality and proof of the source.</p>'+
  '<div class="scopeActions">'+prompts.map((prompt,i)=>'<button type="button" data-task="'+i+'"><b>Use '+(i+1)+'</b> · '+e(prompt)+'</button>').join('')+'</div>'+
  '<div id="scopeTree"></div><div class="scopeActions">'+Object.entries(labels).map(([field,label])=>
   '<button type="button" data-mark="'+field+'">Set '+label.toLowerCase()+'</button>').join('')+'</div>'+
  '<div id="scopeMessage" role="status"></div><div id="marks"></div></div>'
}

export function searchTree(root,z){
 const answers=[0,1].map(()=>({path:'',binder:'',entry:'',route:[]}))
 const cursor=['type','type']
 let active=0
 const tree=root.querySelector('#scopeTree')
 const message=root.querySelector('#scopeMessage')
 function describe(node){
  const payload=z.payloads[node],kind=z.kind[node]
  if(kind===5){
   let count=0
   while(z.kind[node]===5){count++;node=z.children[node][0]}
   return (z.payloads[node].name||'Application')+' · '+count+(count===1?' argument':' arguments')
  }
  if(kind===0)return 'Variable #'+payload.index
  return payload.name||({6:'Introduce',7:'For all',8:'Let'}[kind]||z.kinds[kind])+' '+(payload.binderName||payload.declName||'')
 }
 function visit(path){
  cursor[active]=path
  const {node}=follow(z,path)
  const fields=ports[z.kind[node]]
  const prefix=path.split('/')
  tree.innerHTML='<div class="scopeActions">'+button('Statement','type')+button('Proof','value')+
   (prefix.length>1?button('↑ Parent',prefix.slice(0,-1).join('/')):'')+'</div>'+
   '<div aria-live="polite"><p><b>'+e(describe(node))+'</b> · node '+node+'</p><code>root.'+e(prefix.join('.'))+'</code></div>'+
   fields.map((field,j)=>button(j+' · '+field+' → '+describe(z.children[node][j]),path+'/'+field)).join('')
 }
 function refresh(){
  for(const b of root.querySelectorAll('[data-task]'))b.setAttribute('aria-pressed',String(+b.dataset.task===active))
  const row=answers[active]
  root.querySelector('#marks').innerHTML=Object.entries(labels).map(([field,label])=>
   '<div><b>'+label+'</b> '+(row[field]?button(row[field],row[field].slice(5).replaceAll('.','/'))+
    '<button type="button" data-clear="'+field+'">Clear</button>':' · Unsure')+'</div>').join('')
  for(const b of root.querySelectorAll('[data-task]')){
   const n=Object.keys(labels).filter(k=>answers[b.dataset.task][k]).length
   b.querySelector('b').textContent='Use '+(+b.dataset.task+1)+' · '+n+'/3'
  }
 }
 root.onclick=event=>{
  const b=event.target.closest('button')
  if(!b)return
  const {task,go,mark,clear}=b.dataset
  message.textContent=''
  if(go){
   visit(go)
   tree.querySelector('code').tabIndex=-1
   tree.querySelector('code').focus({preventScroll:true})
   return
  }
  if(task!==undefined){
   active=+task
   visit(cursor[active])
  }
  if(mark||clear){
   const path=cursor[active],field=mark||clear
   const row=answers[active]
   row[field]=mark?'root.'+path.replaceAll('/','.'):''
   if(field==='path'){
    let node=z[path.split('/')[0]]
    row.route=mark?path.split('/').slice(1).map(part=>{
     const slot=ports[z.kind[node]].indexOf(part)
     node=z.children[node][slot]
     return slot
    }):[]
   }
   message.textContent=labels[field]+(mark?' saved':' cleared')+' for use '+(active+1)
  }
  refresh()
 }
 visit('type')
 refresh()
 return answers
}
