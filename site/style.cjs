const fs = require('node:fs')
const sass = require('sass')
const postcss = require('postcss')
const modules = require('postcss-modules')
const from = 'site/Page.module.scss'
postcss([modules({generateScopedName: 'atlas_[local]',getJSON(){}})])
  .process(sass.compile(from).css, {from})
  .then(result => {
    const dir = 'build/pages/'
    fs.writeFileSync(dir+'page.css', result.css)
    const home = dir+'index.html'
    let html = fs.readFileSync(home,'utf8')
    for(const file of ['page.css','page.js']){
      const hash = require('node:crypto').createHash('sha256').update(fs.readFileSync(dir+file)).digest('hex').slice(0,12)
      html = html.replace(new RegExp('"'+file.replace('.', '[.]')+'([?]v=[a-f0-9]+)?"'), '"'+file+'?v='+hash+'"')
    }
    fs.writeFileSync(home, html)
  })
