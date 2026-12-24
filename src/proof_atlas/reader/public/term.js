export const escape=x=>String(x).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
const e=escape
const kinds=['Bound variable','Free variable','Metavariable','Universe','Constant','Apply','Introduce','For all','Let','Literal','Metadata','Project']
export const ports=[[],[],[],[],[],['fn','arg'],['domain','body'],['domain','body'],['type','value','body'],[],['expr'],['expr']]
const field={fn:'function',arg:'argument',body:'body',expr:'expression',domain:'domain',type:'type',value:'value'}
const button=(title,path,style='')=>'<button class="'+style+'" data-route="'+e(path)+'">'+title+'</button>'
export async function fetchPacket(id,sha,signal){
 let r=await fetch('terms/'+id+'.gz',{signal})
 if(!r.ok)throw Error('Missing packet')
 let b=await new Response(r.body.pipeThrough(new DecompressionStream('gzip'))).arrayBuffer()
 let hash=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',b)),x=>x.toString(16).padStart(2,'0')).join('')
 if(hash!==sha)throw Error('Packet hash mismatch')
 return JSON.parse(new TextDecoder().decode(b))
}
export async function fetchTerm(id,t,signal){
 const z=await fetchPacket(id,t.sha,signal)
 const {node}=follow(z,t.path)
 if(z.name!==t.name||z.kind[node]!==4||z.payloads[node].name!==t.dep)throw Error('The saved dependency no longer matches')
 return z
}
export function follow(z,path){
 let [root,...steps]=path.split('/'),node=z[root],scope=[],chain=[root]
 if(!['value','type'].includes(root))throw Error('Invalid root')
 for(let f of steps){
  let i=ports[z.kind[node]].indexOf(f)
  if(i<0)throw Error('This route is unavailable')
  if(f==='body')scope.unshift({node,path:chain.join('/')})
  node=z.children[node][i];chain.push(f)
 }
 return {node,scope}
}
export function geometry(z,t,path){
 let {node,scope}=follow(z,path)
 let parts=path.split('/')
 function name(i){
   let p=z.payloads[i]
   return p.name||p.binderName||p.declName||p.typeName||p.value||(p.index!==undefined?'#'+p.index:'')
 }
 function branch(i,route,depth){
   let kind=z.kind[i],count=BigInt(z.expanded[i]),p=z.payloads[i],routeParts=route.split('/')
   let html='<div class="branch">'+button('<small>'+field[routeParts.at(-1)]+'</small> '+kinds[kind]+' <b>'+e(name(i))+'</b>'+(!depth&&count>1n?' · '+(count-1n).toLocaleString()+' folded':''),route,route===path?'active':'')
   if(kind===0){
    let target=follow(z,route).scope[p.index]
    if(!target)throw Error('Unbound variable')
    html+=button('↖ '+e(name(target.node)),target.path,'binder')
   }
   if(depth)z.children[i].forEach((child,k)=>html+=branch(child,route+'/'+ports[kind][k],depth-1))
   return html+'</div>'
 }
 let total=BigInt(z.expanded[node]),base=parts.slice(0,-1).join('/')
 let out='<div class="switch">'+button('Type','type')+button('Body','value')+(t.path?button('Cited occurrence',t.path):'')+'</div>'
 out+='<p>'+total.toLocaleString()+' expanded occurrence'+(total===1n?'':'s')+' · '+scope.length+' enclosing binder'+(scope.length===1?'':'s')+'</p>'
 if(base)out+=button('↑ Parent · '+kinds[z.kind[follow(z,base).node]],base)
 out+=branch(node,path,3)
 out+='<details><summary>Exact route and payload</summary><code>'+e(path)+'</code><pre>'+e(JSON.stringify(z.payloads[node],null,2))+'</pre></details>'
 if(scope.length)out+='<details><summary>Lexical scope</summary>'+scope.map((b,i)=>button('#'+i+' · '+e(name(b.node)),b.path)).join('')+'</details>'
 return out
}
export function signature(lean){
 let body=lean.replace(/^.*?\b(?:theorem|lemma)\s+\S+\s*/,'').split(/\s*:=\s*by\b/)[0],depth=0
 for(let i=0;i<body.length;i++){
   let c=body[i]
   if('([{⦃'.includes(c))depth++
   if(')]}⦄'.includes(c))depth--
   if(!depth&&c===':'&&body[i+1]!=='='){
     let assumptions=body.slice(0,i).trim(),goal=body.slice(i+1).split(/\s+:=\s+/)[0].trim()
     return '<div class="formula">'+(assumptions?'<small>Given</small><p>'+e(assumptions)+'</p>':'')+'<small>Show</small><p>'+e(goal)+'</p></div>'
   }
 }
 return '<pre>'+e(body)+'</pre>'
}
