// Illustrations of individual relations. Never execute manuscript code.
const examples={
 '69d016b9c5f96c98ac0fc534838f99af7d8c05095c53c8a3a1a5dfbd0b2f694d':['thm:cells','Exceptional modulus','k',.01,.99,.909,.001,'K(k) − 2E(k)','The two brackets share an endpoint when this difference vanishes. Coincidence also requires ψ ≡ K modulo 2K.',k=>{
  let sum=0
  for(let i=0;i<256;i++){
   const d=Math.sqrt(1-(k*Math.sin((i+.5)*Math.PI/512))**2)
   sum+=1/d-2*d
  }
  return sum*Math.PI/512
 }],
 'e9065a352b303960117241373817571653b7a00011860aa3004d1e1c8b164405':['thm:fold-identity','Sign of the fold derivative','Q',-2,2,.75,.01,'−S Q','Normalized sign model. The positive factor is omitted. S is set to +1 or −1 to compare representatives.',(q,s)=>-s*q,'S'],
 'a0024f75503afecda69ac4287fd079f62bf2a2289237240174026bff6269c4e3':['prop:period-action-example','Nine rotating sources','Period',0,2,1,1,'Number of sources','Reported counts at (U, V, W) = (6, 3, ¾) for zero winding. The three groups contain nine sources in all.',n=>[3,4,2][n]],
 '6d3cffee6e81bcd0b40b734e9b7f52d7e0a58fdaa72af937e7982b764e09678e':['B:prop:K1','Corner inequality','δ',0,Math.PI,1,.01,'𝒦ⱼ','Explore the angular terms with illustrative coefficients c₁ = b = d = 1. These are independent inputs, not a reconstruction of μ and n.',(x,j)=>4*Math.sin(j*x)**2/j**2+1-2*Math.sin(2*j*x)/j,'j']
}
export function illustrate(root,model){
 const example=examples[model.sha]
 const target=model.entries.find(x=>x.id===example?.[0])
 if(!example||!target){root.textContent='No interactive illustration for this edition.';return}
 const [,title,label,min,max,value,step,quantity,description,f,parameter]=example
 root.innerHTML='<h3></h3><p></p><svg viewBox="0 0 300 190" role="img"></svg><label></label><output aria-live="polite"></output>'
 const get=q=>root.querySelector(q)
 get('h3').textContent=title
 get('p').textContent=description
 const control=document.createElement('input')
 Object.assign(control,{type:'range',min,max,step,value})
 get('label').append(label,control)
 let j=1
 if(parameter){
  const toggle=document.createElement('button')
  root.insertBefore(toggle,get('label'))
  toggle.textContent=parameter+' = 1 ↔'
  toggle.onclick=()=>{
   j=j===1?(parameter==='S'?-1:2):1
   toggle.textContent=parameter+' = '+j+' ↔'
   draw()
  }
 }
 function draw(){
  const n=step===1?2:160
  const samples=Array.from({length:n+1},(_,i)=>f(min+(max-min)*i/n,j))
  const low=Math.min(0,...samples),high=Math.max(0,...samples)
  const x=v=>32+236*(v-min)/(max-min),y=v=>155-130*(v-low)/(high-low)
  const at=+control.value,val=f(at,j)
  const svg=get('svg')
  const fmt=v=>+v.toFixed(3)
  const chart=n===2?samples.map((v,i)=>'<rect x="'+(x(i)-16)+'" y="'+y(v)+'" width="32" height="'+(155-y(v))+'" fill="'+(at===i?'#136c65':'#96bbd5')+'"/>').join('')
   :'<polyline points="'+samples.map((v,i)=>(32+236*i/n)+','+y(v)).join(' ')+'" fill="none" stroke="#146a73" stroke-width="2.5"/>'
  svg.innerHTML='<path d="M32 20V155M20 '+y(0)+'H284" stroke="#9aaabe"/>'+chart+'<circle cx="'+x(at)+'" cy="'+y(val)+'" r="5" fill="#bb510c"/><g text-anchor="middle" fill="#465975" font-size="12"><text x="32" y="176">'+fmt(min)+'</text><text x="268" y="176">'+fmt(max)+'</text><text x="14" y="'+(y(0)+4)+'">0</text></g>'
  svg.setAttribute('aria-label',quantity+' versus '+label)
  get('output').textContent=label+' = '+fmt(at)+' · '+quantity+' = '+fmt(val)
 }
 control.oninput=draw
 draw()
 return target
}
