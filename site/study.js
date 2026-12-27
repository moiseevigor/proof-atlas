// Hosted explorations stay outside the archived reading fragments and Lean packets.
const studies = {
  admissions: {
    title: 'What changes when the department mix is the same?',
    label: 'Department weights', options: ['Observed', 'Common', 'Equal'], initial: 0,
    calculate(index) {
      // Admitted and total by department, in UCBAdmissions order A–F.
      const rows = [[512,825,89,108],[353,560,17,25],[120,325,202,593],
                    [138,417,131,375],[53,191,94,393],[22,373,24,341]]
      function rate(column) {
        let total = 0, admitted = 0
        for (const row of rows) {
          const weight = [row[column+1], row[1]+row[3], 1][index]
          total += weight
          admitted += weight * row[column] / row[column+1]
        }
        return (100 * admitted / total).toFixed(2)
      }
      return ['Male '+rate(0)+'% · Female '+rate(2)+'%',
              ['Each group keeps its own mix of applicants.',
               'Both groups use department shares among all 4,526 applicants.',
               'Each department receives one sixth of the weight.'][index] +
               ' The comparison alone cannot establish cause.']
    }
  },
  mendel: {
    title: 'Where does the rounded ratio change?',
    label: 'Extra dominant cases', max: 10, initial: 8,
    calculate(d) {
      const a = 14949+d, b = 5010+10-d
      return [a+' ÷ '+b+' ≈ '+(a/b).toFixed(2),
              'Assign '+d+' to dominant and '+(10-d)+' to recessive. The rounding threshold is 2.985. This allocation is hypothetical.']
    }
  },
  expansion: {
    title: 'When do the intervals overlap?',
    label: 'Width multiplier', min: 1, max: 5, initial: 1,
    calculate(k) {
      const high = 6740+50*k, low = 7304-104*k
      return [(low > high ? 'Gap ' : 'Overlap ')+(Math.abs(low-high)/100).toFixed(2)+' km/s/Mpc',
              'Planck upper endpoint '+(high/100).toFixed(2)+' · SH0ES lower endpoint '+(low/100).toFixed(2)+'. These widths are a sensitivity test, not physical bounds.']
    }
  },
  example: {
    title: 'Could the readings be equal after correction?',
    label: 'Error bound per reading (°C)', max: 6, initial: 2,
    format: n => (n/10).toFixed(1),
    calculate(n) {
      const gap = 6-2*n
      return ['Minimum rise '+(gap/10).toFixed(1)+' °C',
              'Compare '+((206-n)/10).toFixed(1)+' °C at 12:10 with '+((200+n)/10).toFixed(1)+' °C at noon. '+
              (gap > 0 ? 'Even the closest endpoints imply warming.' : gap === 0 ? 'The intervals touch. Equal temperatures are possible.' : 'The intervals overlap. Cooling is possible too.')]
    }
  }
}

const followUp = {
  admissions: 'Which department weights reverse the pooled comparison?',
  mendel: 'How sensitive is the ratio to disputed classifications?',
  expansion: 'Can you reproduce the gap between the two Hubble estimates?',
  example: 'Which error bounds still guarantee a rise in temperature?'
}
const settings = document.querySelector('script[data-study]').dataset
const study = studies[settings.study]
const reader = document.getElementById('stream')
function attachStudy() {
  const guide = reader.querySelector('.manuscript')
  if (!guide || reader.querySelector('.atlas_study')) return
  const panel = document.createElement('section')
  panel.className = 'atlas_study'
  const expansion = settings.study === 'expansion'
  const start = expansion ? '?start=hubble-tension&amp;task=0' : ''
  panel.innerHTML = `<h2>${study.title}</h2><label>${study.label}
    ${study.options ? '<select>'+study.options.map(choice=>'<option>'+choice+'</option>').join('')+'</select>'
      : '<b></b><input type="range" min="'+(study.min ?? 0)+'" max="'+study.max+'">'}</label>
    <output aria-live="polite"></output><p></p>
    <a href="${settings.proof}">Inspect the original proof</a>
    <a href="edition.zip" download>Download ZIP</a>
    <details><summary>Research this with a team on Bistro Research</summary>
      <p>${followUp[settings.study]}</p>
      <a href="https://bistroresearch.com/contribute${start}#projects">Start a project ↗</a>
      <a href="https://bistroresearch.com/${expansion?'gallery/hubble-tension':'projects'}">${expansion?'Explore the problem':'Find collaborators'} ↗</a>
    </details>`
  const control = panel.querySelector('input,select')
  if (study.options) control.selectedIndex = study.initial
  else control.value = study.initial
  function update() {
    const n = study.options ? control.selectedIndex : control.valueAsNumber
    if (!study.options) {
      const value = study.format ? study.format(n) : String(n)
      panel.querySelector('b').textContent = value
      control.setAttribute('aria-valuetext', value)
    }
    const [result, description] = study.calculate(n)
    panel.querySelector('output').value = result
    panel.querySelector('p').textContent = description
  }
  control.addEventListener('input', update)
  update()
  guide.append(panel)
}
// The experiment stays with the manuscript introduction. Keep the experiment out of the citation text.
new MutationObserver(attachStudy).observe(reader, {childList:true})
attachStudy()
