const get = id => document.getElementById(id)
const knob = get('knob')
const set = (id, value) => { get(id).textContent = value }
const degrees = n => (n / 10).toFixed(1) + ' °C'
let temperature

// Both rows use the same horizontal scale. Heights and tick positions are fixed.
function chart(rows, start, end, format, description) {
  const x = n => 36 + (n - start) * 328 / (end - start)
  const svg = get('chart')
  function add(tag, attrs, text) {
    const node = document.createElementNS(svg.namespaceURI, tag)
    for (const [key, value] of Object.entries(attrs)) node.setAttribute(key, value)
    if (text) node.textContent = text
    svg.append(node)
  }
  svg.replaceChildren()
  add('title', {id:'graphTitle'}, description)
  for (let i=0; i<=4; i++) {
    const tick = start + i * (end-start)/4
    add('path', {d:'M'+x(tick)+' 32v115', stroke:'#bdcdc1','stroke-dasharray':'3 4'})
    add('text', {x:x(tick),y:169,'text-anchor':'middle'}, format(tick))
  }
  rows.forEach(([label, lo, center, hi], i) => {
    const y = 52 + 76*i
    const color = i ? '#97511f' : '#116450'
    add('text', {x:18,y:y-26,fill:color,'font-weight':600}, label)
    add('path', {d:'M'+x(lo)+' '+y+'H'+x(hi),stroke:color,'stroke-width':4})
    for (const n of [lo,hi]) add('path',{d:'M'+x(n)+' '+(y-10)+'v20',stroke:color,'stroke-width':2})
    add('circle',{cx:x(center),cy:y,r:6,fill:color})
  })
}

function update() {
  const n = Number(knob.value)
  const steps = []
  if (temperature) {
    const upper = 200+n, lower = 206-n
    set('number',degrees(n))
    chart([['12:00   ·   20.0 °C',200-n,200,upper],['12:10   ·   20.6 °C',lower,206,206+n]],187,219,degrees,
      'First interval ends at '+degrees(upper)+'. Second begins at '+degrees(lower)+'.')
    set('verdict', n<3 ? 'Warming follows.' : n===3 ? 'The intervals touch.' : 'The intervals overlap.')
    set('reason',n<3 ? 'Even the smallest possible increase is '+degrees(lower-upper)+'.' :
      'Both readings are consistent with a true temperature of 20.3 °C. A strict rise no longer follows.')
    steps.push('The first temperature is at most '+degrees(upper)+'.',
      'The second is at least '+degrees(lower)+'.',
      degrees(upper)+(upper<lower?' < ':upper===lower?' = ':' > ')+degrees(lower)+'.')
    set('scope', 'The archived theorem uses integer tenths and the original ±0.2 °C bounds. Changing the slider recalculates the intervals locally without running Lean.')
  } else {
    const women = 557+n
    const gap = 1198*1835-women*2691
    const percent = (a,b) => (100*a/b).toFixed(3)+'%'
    set('number',String(n))
    chart([['Men   ·   '+percent(1198,2691),0,100*1198/2691,100*1198/2691],
      ['Women   ·   '+percent(women,1835),0,100*women/1835,100*women/1835]],0,60,x=>x+'%',
      'Pooled admission rates for men and women with '+n+' decisions changed.')
    set('verdict',gap<0?'The ordering reverses.':'The original ordering holds.')
    set('reason','The exact difference after cross multiplication is '+gap.toLocaleString('en-US')+'. A negative value puts the women’s rate higher.')
    steps.push('Keep the totals at 2,691 men and 1,835 women.',
      'Compare 1,198 / 2,691 with '+women+' / 1,835.',
      'Each switch closes the gap by 2,691. At 259 the gap is 2,474. At 260 it is −217.')
    set('scope','This simulation changes rejections to admissions in department C. The archived proof also rules out every smaller set of changes. The counts alone cannot establish cause.')
  }
  knob.setAttribute('aria-valuetext',get('number').textContent)
  get('steps').replaceChildren(...steps.map(text=>Object.assign(document.createElement('li'),{textContent:text})))
}

function choose(heat) {
  temperature = heat
  get('heat').setAttribute('aria-pressed',heat)
  get('rates').setAttribute('aria-pressed',!heat)
  set('case',heat?'01 / Simulated experiment':'02 / Berkeley, 1973')
  set('question',heat?'Did the sample warm?':'Can the rates reverse?')
  set('setup',heat?'Two readings are 20.0 °C and 20.6 °C. Vary the error allowed for each instrument reading.':
    'Of the 391 women rejected by department C, change some decisions to admissions. Compare the pooled rates across all six departments.')
  set('parameter',heat?'Maximum error':'Decisions changed')
  knob.max = heat?10:391
  knob.value = heat?2:0
  set('limit',heat?degrees(10):'391')
  set('edge',heat?'Try ±0.3 °C':'Try 260 changes')
  get('openReader').href = heat?'../example/#book=0&claim=1&mode=geometry&view=tree&id=0&route=value/body/body/body/body/fn/fn/fn/fn/fn':'../admissions/#book=0&claim=4&mode=geometry&view=tree&id=1&route=value'
  update()
}
knob.oninput = update
get('edge').onclick = () => { knob.value = temperature?3:260; update() }
get('reset').onclick = () => choose(temperature)
get('heat').onclick = () => choose(true)
get('rates').onclick = () => choose(false)
choose(true)
