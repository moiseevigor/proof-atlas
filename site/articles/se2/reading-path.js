// The return path belongs to this tab's history. Shared links identify only the current result.
export function readingPath(){
 return history.state?.readingPath||[]
}
export function rememberCitation(reader,book,claim,edition,link,hash){
 const scroller=reader.closest('#stream')||reader
 const anchors=[...reader.querySelectorAll('a[data-pick]')]
 const origin={book,claim,edition,hash,top:scroller.scrollTop,width:scroller.clientWidth}
 if(link){
  origin.pinnedFirst=!!reader.querySelector('[data-clause="root"]')
  const guide=link.closest('.winding')
  if(guide){
   origin.windingWindow={row:+guide.querySelector('select').value,limit:+guide.querySelector('input').value}
   origin.winding=link.dataset.winding
  }
  if(link.closest('.clockGap')){
   origin.sliceHeight=link.closest('.clockGap').querySelector('input').value
   origin.clock=link.dataset.clock
  }
  if(link.hasAttribute('data-count-call'))origin.countCall=true
  if(link.hasAttribute('data-pair'))origin.pair=true
  if(link.dataset.rankStep){
   origin.rankStep=link.dataset.rankStep
   origin.rankExample=link.closest('details').querySelector('select').value
  }
  if(link.dataset.kernel){
   origin.kernel=link.dataset.kernel
   origin.pairings=link.closest('details').querySelector('select').value
  }
  if(link.dataset.rotation){
   const rotation=link.closest('.rotationGuide')
   origin.rotation=link.dataset.rotation
   origin.turns={heading:rotation.querySelector('input').value,reasoning:rotation.querySelector('.reasoning').open}
  }
  if(link.dataset.slope){
   origin.slope=link.dataset.slope
   origin.signExample=link.closest('details').querySelector('select').value
  }
  if(link.dataset.fold)origin.fold=link.dataset.fold
  origin.ordinal=anchors.indexOf(link)
  origin.reference=link.dataset.reference
  origin.offset=link.getBoundingClientRect().top-scroller.getBoundingClientRect().top
 }
 const path=readingPath()
 history.replaceState({readingPath:path,origin},'')
 return [...path,origin]
}
export function restoreCitation(reader,book,claim,edition){
 const scroller=reader.closest('#stream')||reader
 const origin=history.state?.origin
 if(!origin||origin.book!==book||origin.claim!==claim||origin.edition!==edition)return false
 const slope=origin.slope&&[...reader.querySelectorAll('[data-slope]')].find(x=>x.dataset.slope===origin.slope)
 if(slope){
  slope.closest('details').open=true
  const select=slope.closest('details').querySelector('select')
  select.value=origin.signExample
  select.onchange()
 }
 const fold=origin.fold&&[...reader.querySelectorAll('[data-fold]')].find(x=>x.dataset.fold===origin.fold)
 if(fold)fold.closest('details').open=true
 const evidence=origin.winding&&[...reader.querySelectorAll('[data-winding]')].find(x=>x.dataset.winding===origin.winding)
 if(evidence){
  evidence.closest('.winding').open=true
  evidence.closest('details').open=true
 }
 const clock=origin.clock&&[...reader.querySelectorAll('[data-clock]')].find(x=>x.dataset.clock===origin.clock)
 if(clock)clock.closest('details').open=true
 const rotation=origin.rotation&&[...reader.querySelectorAll('[data-rotation]')].find(x=>x.dataset.rotation===origin.rotation)
 if(rotation){
  const guide=rotation.closest('.rotationGuide')
  guide.open=true
  rotation.closest('details').open=true
  guide.querySelector('.reasoning').open=origin.turns.reasoning
  const slider=guide.querySelector('input')
  slider.value=origin.turns.heading
  slider.dispatchEvent(new Event('input'))
 }
 const rank=origin.rankStep&&[...reader.querySelectorAll('[data-rank-step]')].find(x=>x.dataset.rankStep===origin.rankStep)
 if(rank){
  rank.closest('details').open=true
  const select=rank.closest('details').querySelector('select')
  select.value=origin.rankExample
  select.onchange()
 }
 const kernel=origin.kernel&&[...reader.querySelectorAll('[data-kernel]')].find(x=>x.dataset.kernel===origin.kernel)
 if(kernel){
  const guide=kernel.closest('details')
  guide.open=true
  const select=guide.querySelector('select')
  select.value=origin.pairings
  select.onchange()
 }
 const pair=origin.countCall?reader.querySelector('[data-count-call]'):origin.pair&&reader.querySelector('[data-pair]')
 if(pair){
  pair.closest('.incidence').open=true
  pair.closest('details').open=true
 }
 const anchor=origin.slope?slope:origin.countCall||origin.pair?pair:origin.rankStep?rank:origin.kernel?kernel:origin.rotation?rotation:origin.clock?clock:origin.winding?evidence:origin.fold?fold:origin.ordinal===-1?reader.querySelector('[data-strategy]'):reader.querySelectorAll('a[data-pick]')[origin.ordinal]
 if(anchor&&anchor.dataset.reference===origin.reference){
  anchor.focus({preventScroll:true})
  const offset=origin.width===scroller.clientWidth?origin.offset:scroller.clientHeight/2
  scroller.scrollTop+=anchor.getBoundingClientRect().top-scroller.getBoundingClientRect().top-
   Math.max(0,Math.min(offset,scroller.clientHeight-anchor.offsetHeight))
 }else{
  scroller.scrollTop=origin.top
 }
 return true
}

// Ordered manuscript uses in the hash-checked Theorem 3.4 fragment.
const firstUses=[
 ['lem:identities',499,'Inside the bracket, part (iv) gives f₁ > 0 and β₁ < 0. Together with s > 0 these force β < 0.'],
 ['lem:identities',500,'Part (iv) gives α₁(p₀) > 0. The choice of p₁ keeps α₁ positive up to the other endpoint. This supplies the other sign needed for 0 < y < 1.'],
 ['lem:riccati',504,'Lemma 3.2 bounds |u′|. On this bracket T₁, T₂ and s are positive, so u′ ≥ 1. Strict separation still needs an argument against a whole interval of equal slopes.'],
 ['lem:crossing',506,'The phase now runs from 0 to K with unbounded slope near p₀. The crossing principle gives one root on the bracket. Earlier roots still have to be excluded.'],
 ['lem:identities',509,'Before p₀, both f₁ and β₁ are negative. The resulting positive β and α force J₂ > 0, excluding any earlier root.'],
 ['lem:identities',518,'On the fixed interval 1 ≤ p/K ≤ 2, the bracket becomes two closed inequalities. Limits stay in the bracket, so uniqueness identifies every subsequential limit.']
]
export function useInCaller(caller,claim){
 if(!caller?.pinnedFirst)return ''
 const use=firstUses[caller.ordinal]
 if(!use||claim.id!==use[0]||caller.reference!==use[0])return ''
 return '<div class="clauseGuide"><small>Editorial reading · Theorem 3.4, line '+use[1]+'</small><p>'+use[2]+'</p></div>'
}

// Descriptions of how this particular proof uses its references.
const firstTime={
 'lem:identities':'The signs put the normalized height between zero and one on the bracket. Before the bracket the signs rule out an earlier zero.',
 'lem:riccati':'The slope bound lets the inverse phase keep up with the folded travelling phase. A weak inequality by itself would still allow an interval of coincidence.',
 'lem:crossing':'Analyticity and the unbounded slope rule out coincidence on an interval. The endpoint signs give existence, and strict separation gives uniqueness.'
}
export function strategy(book,claim,story,group,steps,escape,pinnedFirst){
 const cite=([j,line])=>{
  const target=book.claims[j]
  const role=pinnedFirst?firstTime[target.id]:null
  return '<button class="termRow" data-detour="'+Number(j)+'"><b>'+escape(target.number+' · '+target.title)+' →</b>'+
   '<small>Referenced at line '+line+'</small>'+(role?'<span>'+escape(role)+'</span>':'')+'</button>'
 }
 const links=Object.entries(claim.cites).sort((a,b)=>a[1]-b[1])
 let html='<small>Editorial guide · '+escape(story.title)+'</small><h3>'+escape(story.question)+'</h3><p>'+escape(story.lead)+'</p>'+
  '<h3>'+escape(group[1])+'</h3><p>'+escape(group[2])+'</p>'
 if(steps[claim.id])html+='<h3>'+escape(claim.number+' · '+claim.title)+'</h3><p>'+escape(steps[claim.id])+'</p>'
 if(links.length)html+='<h3>References in this argument</h3>'+links.map(cite).join('')
 if(pinnedFirst)html+='<p>The three lemmas locate the first root. To compare times, the paper also takes the cut-time formula from Sachkov (2010), Theorem 3.3.</p>'
 if(claim.used.length)html+='<h3>Arguments citing this result</h3>'+claim.used.map(j=>{
  const next=book.claims[j]
  return '<button class="termRow" data-detour="'+j+'">'+escape(next.number+' · '+next.title)+' →</button>'
 }).join('')
 return html+'<p>These are manuscript citations. A citation can supply context. Its presence alone does not establish a dependency in Lean.</p>'
}
