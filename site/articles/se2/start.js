// Lay out the actual reader behind the placeholder so font metrics, scrolling
// and intersection observers all use the final viewport.
const loading = document.getElementById('readerLoading')
const route = new URLSearchParams(location.hash.slice(1))
if (['claim','node','id','mark','fragment','dep','phrase'].some(key => route.has(key))) {
  loading.classList.add('withLean')
}
const frame = () => new Promise(resolve => requestAnimationFrame(resolve))
try {
  await import('./app.js')
  const sheet = document.querySelector('#articleReview .sheets')
  if (sheet) {
    // Landing on a proof expands nearby typeset passages on the next frames.
    let previous, stable = 0
    for (let i = 0; i < 10 && stable < 2; i++) {
      await frame()
      const current = sheet.scrollTop + ':' + sheet.scrollHeight
      stable = current === previous ? stable + 1 : 0
      previous = current
    }
  }
  document.body.removeAttribute('aria-busy')
  loading.remove()
} catch (error) {
  console.error(error)
  const retry = document.createElement('button')
  retry.textContent = 'Try again'
  retry.onclick = () => location.reload()
  loading.replaceChildren('Could not open this article. ', retry)
  loading.setAttribute('role','alert')
  document.body.replaceChildren(loading)
  document.body.removeAttribute('aria-busy')
}
