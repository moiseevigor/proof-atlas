import {digest} from './clauses.js'

const examples=[
 ['Article pairings','0a + 0b + 1t = 0','Only the time term remains, so t = 0.'],
 ['Time pairing doubled','0a + 0b + 2t = 0','Again t = 0. Dividing by 2 works just as well. The archived lemma uses 1.'],
 ['First angular pairing changed','1a + 0b + 1t = 0','Take (a, b, t) = (−1, 0, 1). The first term cancels the time term.'],
 ['Second angular pairing changed','0a + 1b + 1t = 0','Take (a, b, t) = (0, −1, 1). The second term cancels the time term.'],
 ['Time pairing lost','0a + 0b + 0t = 0','Take (a, b, t) = (0, 0, 1). The equation gives no information about time.']
]

export async function kernelGuide(book,claim,fragment,term){
 if(claim.id!=='prop:kernel'||book.sha!=='e9065a352b303960117241373817571653b7a00011860aa3004d1e1c8b164405'||
    await digest(fragment)!=='85c56e87933a281d2ec70fa2585705255e26e5c952246c69e2707fcfc7317bab')return
 const guide=document.createElement('details')
 guide.className='kernelGuide'
 guide.innerHTML='<summary>Why must the time component vanish?</summary>'+
  '<p>Write the kernel vector as (a, b, t) = (v<sub>ψ</sub>, v<sub>k</sub>, v<sub>t</sub>). Here t is a variation in time, not the travel time itself. The vector equation is aη<sub>ψ</sub> + bη<sub>k</sub> + tξ = 0.</p>'+
  '<p>Pair with the covector from Lemma 3.1. Its values on η<sub>ψ</sub>, η<sub>k</sub> and ξ become the three coefficients below. Which ones matter?</p>'+
  '<label>Choose the pairings<select>'+examples.map(([title],i)=>'<option value="'+i+'">'+title+'</option>').join('')+'</select></label>'+
  '<output aria-live="polite"><strong></strong><span></span></output>'+
  '<p>For the scalar equation alone to force t = 0 for every solution, both angular coefficients must vanish and the time coefficient must be nonzero. A scalar counterexample need not solve the original vector equation.</p>'+
  '<p><b>Why exactly these conditions?</b> Write ax + by + tz = 0. If x = y = 0 and z ≠ 0, divide by z. Conversely, (a, b, t) = (−z, 0, x) always solves the equation, so forcing t = 0 requires x = 0. Likewise (0, −z, y) forces y = 0. If z = 0, (0, 0, 1) is a counterexample.</p>'+
  '<p>Back in the proof, t = 0 leaves two angular columns. They must be dependent and at least one must be nonzero to give a one-dimensional kernel.</p>'+
  '<p><a href="lean/KernelChecks.lean" target="_blank">Separate Lean proof of the scalar criterion ↗</a></p>'
 const select=guide.querySelector('select')
 select.onchange=()=>{
  const [,equation,reason]=examples[select.selectedIndex]
  guide.querySelector('strong').textContent=equation
  guide.querySelector('output span').textContent=reason
 }
 select.onchange()
 const first='value'+'/body'.repeat(14)+'/fn/arg/fn/arg'+'/fn'.repeat(6)
 if(claim.ids.includes(155)&&term?.name==='SE2Article.kernel_time'&&term.path===first&&term.dep==='congrArg'&&
    term.sha==='286ef92297e2ff0d31d5fb0794b0b87393d21b7c497a0e8546c57c9816565b1b'){
  guide.insertAdjacentHTML('beforeend','<p>In the archived proof the pairings are assumptions. The first congrArg simplifies a scalar expression. The seventh applies the covector to the vector equation.</p>'+
   '<button data-kernel="7">Apply the covector · call 7 →</button> <button data-kernel="1">Compare the archive · call 1 →</button>')
 }
 return guide
}
