// The hosted experiment is separate from the archived passages and proof terms.
function orbit(n) {
  const values = [n]
  while (n !== 1 && values.length <= 500) {
    n = n % 2 === 0 ? n / 2 : 3 * n + 1
    if (!Number.isSafeInteger(n)) break
    values.push(n)
  }
  return values
}

function explorer() {
  const panel = document.createElement('div')
  panel.className = 'atlas_orbit'
  panel.innerHTML = `
    <small>Collatz · Interactive example</small>
    <h1>Where does the proof take over?</h1>
    <p>Halve an even number. For an odd number, multiply by three and add one.
    Does every positive start reach 1? That question is open. Try finding a power of two along the way.</p>
    <section aria-label="Explore a Collatz orbit">
      <form><label>Start <input type="number" min="1" max="10000" required value="12"></label>
      <button>Trace</button><span>Try ${[1, 21, 27, 32].map(n => '<button type="button">'+n+'</button>').join('')}</span></form>
      <div><b>● Before the checkpoint</b> <b>● Powers of two</b></div>
      <svg viewBox="0 0 540 150" role="img"></svg>
      <input type="range" min="0" aria-label="Step along the orbit">
      <output aria-live="polite"></output>
      <p></p>
      <a href="./#book=0&claim=3&id=3&node=term">Read the checkpoint theorem ↗</a>
    </section>
    <nav aria-label="Explore the proofs">
      <a href="./#book=0&claim=4&id=4&node=term&dep=4">Dependencies of the proof for 12</a>
      <a href="./#book=0&claim=0&mode=geometry&view=tree&id=0&route=value">Explore induction in Lean</a>
      <a href="../collatz.zip" download>Download edition</a>
    </nav>`
  const form = panel.querySelector('form')
  const start = form.querySelector('input')
  const slider = panel.querySelector('[type=range]')
  const plot = panel.querySelector('svg')
  const output = panel.querySelector('output')
  const summary = panel.querySelector('section p')
  function trace() {
    const values = orbit(start.valueAsNumber)
    const last = values.length - 1
    const a = values.findIndex(v => Number.isInteger(Math.log2(v)))
    const peak = Math.max(...values)
    const x = i => last ? 18 + 504 * i / last : 270
    const y = v => 130 - 104 * v / peak
    const line = (from, to, color) => {
      const points = values.slice(from, to+1).map((v,i) => x(from+i)+','+y(v))
      return '<polyline fill="none" stroke="'+color+'" stroke-width="3" points="'+points.join(' ')+'"/>'
    }
    plot.setAttribute('aria-label', 'Orbit from '+values[0]+', peak '+peak+', ending at '+values[last]+' after '+last+' steps')
    plot.innerHTML = '<path d="M18 130H522" stroke="#bbc9d9"/>' +
      line(0, a < 0 ? last : a, '#285eb2') + (a < 0 ? '' : line(a, last, '#087460')) +
      values.map((v,i) => {
        const color = a >= 0 && i >= a ? '#087460' : '#285eb2'
        const label = last <= 12 ? `<text x="${x(i)}" y="${y(v)-11}" font-size="18" text-anchor="middle" fill="${color}">${v}</text>` : ''
        return label + `<circle cx="${x(i)}" cy="${y(v)}" r="${last>30?2:4}" fill="${color}"/>`
      }).join('') + '<circle r="7" stroke="#132e53" stroke-width="3" fill="white"/>'
    function select() {
      const i = slider.valueAsNumber, n = values[i]
      plot.lastElementChild.setAttribute('cx', x(i))
      plot.lastElementChild.setAttribute('cy', y(n))
      const rule = i === last ? (n === 1 ? '1 reached' : 'Stopped at '+n)
        : (n % 2 ? '3 × '+n+' + 1' : n+' ÷ 2')+' = '+values[i+1]
      output.value = 'Step '+i+' of '+last+'  ·  '+rule
      slider.setAttribute('aria-valuetext',output.value)
    }
    slider.max = last
    slider.disabled = !last
    slider.value = Math.max(0, a)
    slider.oninput = select
    select()
    const exponent = String(last-a).replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d])
    summary.textContent = !last ? 'Already at 1. No steps are needed.' :
      a < 0 ? 'No power of two found within the calculation limit.' :
      `At step ${a}, the value is ${values[a]} = 2${exponent}. From here, halving gives 1 in ${last-a} more steps. Total steps = ${a} + ${last-a} = ${last}.`
  }
  form.onsubmit = event => { event.preventDefault(); trace() }
  for (const button of form.querySelectorAll('[type=button]')) {
    button.onclick = () => { start.value = button.textContent; trace() }
  }
  trace()
  return panel
}

const routes = JSON.parse(document.querySelector('script[data-orbit]').dataset.orbit)
function mount() {
  const paper = document.querySelector('#articleReview .pair .comparisonPaper')
  if (!paper || paper.querySelector('.atlas_orbit')) return
  paper.prepend(explorer())
  for (const row of document.querySelectorAll('#articleReview .pair')) {
    const index = row.dataset.claim
    const {path, dep} = routes[index]
    const link = document.createElement('a')
    link.href = './#book=0&claim='+index+'&mode=geometry&view=tree&id='+index+'&route='+path
    link.textContent = 'Locate '+dep+' in the proof tree ↗'
    link.className = 'atlas_proofRoute'
    row.querySelector('.comparisonPaper').append(link)
  }
}
new MutationObserver(mount).observe(document.querySelector('#articleReview') || document.body, {subtree:true, childList:true})
mount()
