// The outside facts of references.json, for the pyramid and the branch column. Fetched the first time "References" is on.
export async function factsOf(books,terms,rel){
 const {works,facts}=await fetch('references.json').then(r=>r.ok?r.json():Promise.reject(Error('references.json is missing')))
 const by=new Map(facts.map(f=>[f.id,f]))
 const work=f=>works[f.work]
 const name=f=>f.title??work(f).authors.split(', ').map(a=>a.split(' ').at(-1)).join(', ')+' '+work(f).year+(f.place?', '+f.place:', no place given')
 // Every use as a statement: a library theorem reaches a statement through the Lean results linked to it.
 const places=f=>{
  const out=new Map(),add=(book,claim,u)=>{const k=book+','+claim;if(!out.has(k))out.set(k,{book,claim,how:[]});out.get(k).how.push(u)}
  for(const u of f.uses)if('term'in u)for(const [b,j] of rel.homes[u.term])add(b,j,u);else add(u.book,u.claim,u)
  return [...out.values()]
 }
 const at=new Map()
 for(const f of facts)for(const p of places(f)){const k=p.book+','+p.claim;at.set(k,[...at.get(k)??[],f.id])}
 return {get:id=>by.get(id),work,name,places,
  of:(book,claim)=>at.get(book+','+claim)??[],
  // What the pyramid of one paper draws: a cited fact under its statements, a library theorem under the Lean results that use it.
  draw:book=>facts.map(f=>({id:f.id,kind:f.kind,label:name(f),at:f.kind==='source'?f.uses.filter(u=>u.book===book).map(u=>'s'+u.claim):f.uses.filter(u=>rel.homes[u.term].some(([b])=>b===book)).map(u=>'t'+u.term)})).filter(f=>f.at.length),
  search:q=>{const words=q.toLowerCase().split(/\s+/).filter(Boolean);return facts.filter(f=>{const text=(name(f)+' '+(work(f)?.title??'')+' '+(f.says??'')).toLowerCase();return words.every(x=>text.includes(x))}).map(f=>f.id)}}
}
