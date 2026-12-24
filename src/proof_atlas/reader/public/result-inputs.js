// The counts come from Lean. Labels and conclusions below are reading aids.
export const sizes={"StrictMonoOn":[6,5],"StrictAntiOn":[6,5],"StrictMono":[5,3],"StrictAnti":[5,3],"Monotone":[5,3],"Not":[1,1],"Ne":[3,1],"Function.Injective":[3,3],"Set.InjOn":[4,5],"ContinuousAt":[6,2],"ContinuousOn":[6,2]}
const points=['point a','point b']
const members=['point a','a ∈ s','point b','b ∈ s']
const readings={
 StrictMonoOn:[[...members,'a < b'],'f a < f b'],
 StrictAntiOn:[[...members,'a < b'],'f b < f a'],
 StrictMono:[[...points,'a < b'],'f a < f b'],
 StrictAnti:[[...points,'a < b'],'f b < f a'],
 Monotone:[[...points,'a ≤ b'],'f a ≤ f b'],
 Not:[['proof of P'],'False'],
 Ne:[['a = b'],'False'],
 'Function.Injective':[[...points,'f a = f b'],'a = b'],
 'Set.InjOn':[[...members,'f a = f b'],'a = b'],
 ContinuousAt:[['set V','V is a neighborhood of f x'],'the preimage of V is a neighborhood of x'],
 ContinuousOn:[['point x','x ∈ s'],'f is continuous at x within s']
}

export function resultInputs(z,node){
 let count=0
 while(z.kind[node]===5){
  count++
  node=z.children[node][0]
 }
 if(z.kind[node]!==4)return
 const name=z.payloads[node].name
 if(!Object.hasOwn(sizes,name)||sizes[name][0]!==count)return
 const [labels,conclusion]=readings[name]
 if(labels.length!==sizes[name][1])return
 return {name,labels,conclusion}
}
