import {checkedPdf} from './editions.js'
import * as pdf from './pdf.min.mjs'
pdf.GlobalWorkerOptions.workerSrc='./pdf.worker.min.mjs'
const $=id=>document.getElementById(id),box=$('paper')
let doc,file,version=0,zoom=1,spot,page=1,observer,scrollTimer,books,all,onPick,active,rendered=new Map()
function here(){
 const pos=box.scrollTop+box.clientHeight*.25
 return Math.max(1,Array.from(box.children).filter(el=>el.offsetTop<=pos).length)
}
function updateBar(){
 $('page').value=page
 $('pdf').href=file+'#page='+page
 const items=all.filter(x=>x.spot[0]===page)
 $('paperFoot').replaceChildren()
 if(items.length>1){
   const menu=document.createElement('select')
   menu.setAttribute('aria-label','Open a passage on this page')
   menu.add(new Option('On this page · '+items.length+' passages',''))
   items.forEach((x,i)=>menu.add(new Option(x.number+'  '+x.title,i)))
   menu.onchange=()=>{if(menu.value!=='')onPick(items[+menu.value])}
   $('paperFoot').append(menu)
 }else if(items.length){
   const x=items[0],button=document.createElement('button')
   button.textContent=x.number+'  '+x.title
   button.onclick=()=>onPick(x)
   $('paperFoot').append(button)
 }else $('paperFoot').textContent='Page '+page
}
function jump(n,y=.06){
 if(!doc)return
 let el=box.children[Math.max(0,Math.min(doc.numPages-1,n-1))]
 if(!el)return
 box.scrollTop=el.offsetTop+el.clientHeight*y-48
 page=Math.min(doc.numPages,Math.max(1,n));updateBar()
}
function mark(){
 box.querySelectorAll('.mark').forEach(e=>e.remove())
 let el=box.children[spot[0]-1]
 if(!el)return
 let mark=document.createElement('div')
 mark.className='mark';mark.style.top=(spot[1]*100-1.42)+'%';mark.title='Approximate typeset location · SyncTeX line '+spot[2]
 el.append(mark)
}
async function paint(el,token){
 if(rendered.has(el))return
 rendered.set(el,true)
 let p=await doc.getPage(+el.dataset.p)
 if(version!==token||!rendered.has(el))return
 let viewport=p.getViewport({scale:el.clientWidth/p.getViewport({scale:1}).width})
 let canvas=document.createElement('canvas'),r=Math.min(2.5,Math.max(1.7,devicePixelRatio))
 canvas.width=viewport.width*r;canvas.height=viewport.height*r
 let layer=document.createElement('div')
 layer.className='textLayer';layer.style.setProperty('--scale-factor',viewport.scale)
 el.append(canvas,layer)
 await p.render({canvasContext:canvas.getContext('2d'),viewport,transform:[r,0,0,r,0,0]}).promise
 if(layer.isConnected)await new pdf.TextLayer({textContentSource:p.streamTextContent(),container:layer,viewport}).render()
}
function layout(n,y){
 if(!doc||!box.clientWidth)return
 observer?.disconnect();rendered.clear();box.replaceChildren()
 let token=++version
 observer=new IntersectionObserver(entries=>{
   for(let e of entries){
    if(e.isIntersecting)paint(e.target,token)
    else if(rendered.delete(e.target))e.target.querySelectorAll('canvas,.textLayer').forEach(x=>x.remove())
   }
 },{root:box,rootMargin:'75% 0px'})
 for(let i=1;i<=doc.numPages;i++){
  let el=document.createElement('div');el.className='page';el.dataset.p=i
  el.style.width=Math.floor(Math.min(990,box.clientWidth-16)*zoom)+'px'
  box.append(el);observer.observe(el)
 }
 mark();jump(n,y)
}
box.onscroll=()=>{
 clearTimeout(scrollTimer)
 const token=version
 scrollTimer=setTimeout(()=>{
  // A hidden article gives every page an offset of zero.
  if(!doc||version!==token||!box.clientHeight||!box.clientWidth)return
  page=here()
  updateBar()
 },100)
}
$('prev').onclick=()=>jump(page-1)
$('next').onclick=()=>jump(page+1)
$('page').onchange=e=>jump(Math.round(+e.target.value)||1)
$('locate').onclick=()=>jump(...spot)
$('smaller').onclick=()=>{zoom=Math.max(.65,zoom-.15);layout(page,.06)}
$('larger').onclick=()=>{zoom=Math.min(3,zoom+.15);layout(page,.06)}
let oldWidth=0
new ResizeObserver(()=>{
 if(!box.clientWidth||box.clientWidth===oldWidth)return
 oldWidth=box.clientWidth
 if(!doc)return
 const current=box.children[page-1]
 if(current)layout(page,(box.scrollTop+48-current.offsetTop)/current.clientHeight)
 else layout(spot[0],spot[1])
}).observe(box)
let pending
export async function read(book,position,pick,firstPage=false){
 onPick=pick;all=book.claims.concat(book.passages)
 let next=book.file.replace('.tex','.pdf')
 spot=position
 if(next!==file){
  file=next;doc=null;version++;observer?.disconnect();box.textContent='Typesetting…'
  $('paperFoot').replaceChildren()
  $('total').textContent=''
  pending=checkedPdf(book,file).then(data=>pdf.getDocument({data,isEvalSupported:false}).promise)
 }
 if(!doc){
  const request=pending
  let loaded
  try{loaded=await request}
  catch(error){
   if(request===pending)file=null
   throw error
  }
  if(request!==pending||doc)return
  doc=loaded;$('total').textContent='/ '+doc.numPages;$('page').max=doc.numPages
  layout(spot[0],spot[1])
 }else if(doc){mark();jump(...spot)}
 if(firstPage)jump(1,0)
}
