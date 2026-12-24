const byId=id=>document.getElementById(id)
const {packet,report}=JSON.parse(byId('data').textContent)
const {positions,...provenance}=report
const rows=byId('rows'),diagram=byId('diagram'),info=byId('details')
let selected
function add(parent,tag,text){
  const element=document.createElement(tag)
  element.textContent=text
  parent.append(element)
  return element
}
byId('title').textContent=report.name
byId('mode').textContent=report.mode==='source'?'Recompiled source':'Imported library object'
byId('source').textContent=packet.lean
byId('provenance').textContent=JSON.stringify(provenance,null,2)
const shared=positions.find(a=>a.binder&&positions.some(b=>a.node===b.node&&a.binder!==b.binder))
if(shared){
  const other=positions.find(b=>b.node===shared.node&&b.binder!==shared.binder)
  byId('reading').textContent='Rows '+(positions.indexOf(shared)+1)+' and '+(positions.indexOf(other)+1)+
    ' share node '+shared.node+' but reach different binders. '+(shared.type===other.type?
      'Their types print alike. A matching type does not identify a variable.':
      'Their displayed types differ. Follow the enclosing bodies to see which local declaration supplies each type.')
}
function draw(path){
  diagram.innerHTML=geometry(packet,{},path)
  byId('location').textContent=path===selected.route?'Selected occurrence · '+path:'Exploring the graph · '+path
  byId('back').hidden=path===selected.route
}
function jump(label,path){
  const button=add(info,'button',label)
  button.onclick=()=>{draw(path);diagram.querySelector('.active')?.focus()}
}
function select(item,index){
  selected=item
  for(const [j,button] of [...rows.children].entries())button.setAttribute('aria-pressed',String(j===index))
  byId('number').textContent='Position '+(index+1)+' · Node '+item.node
  byId('expression').textContent=item.expression
  info.replaceChildren()
  add(info,'small','Inferred type')
  add(info,'pre',item.type)
  if(item.expected){
    add(info,'small','Expected argument type')
    add(info,'pre',item.expected)
    add(info,'p',item.type===item.expected?'Lean checked that the types agree.':'The displayed forms differ. Lean checked that they are definitionally equal.')
    jump('Application',item.route.slice(0,-4))
  }
  if(item.binder){
    const binder=follow(packet,item.binder).node
    const name=packet.payloads[binder].binderName||packet.payloads[binder].declName||'_'
    jump('Binder · '+name,item.binder)
    jump('Declared type',item.binder+(packet.kind[binder]===8?'/type':'/domain'))
  }
  draw(item.route)
}
for(const [i,item] of positions.entries()){
  const button=add(rows,'button','')
  add(button,'small',(i+1)+' · '+(item.route.startsWith('type')?'Statement':'Proof')+' · Node '+item.node)
  add(button,'code',item.expression+' : '+item.type)
  button.onclick=()=>{select(item,i);byId('expression').focus()}
}
diagram.onclick=event=>{
  const button=event.target.closest('button[data-route]')
  if(button){draw(button.dataset.route);diagram.querySelector('.active')?.focus()}
}
byId('back').onclick=()=>{draw(selected.route);byId('expression').focus()}
select(positions[0],0)
