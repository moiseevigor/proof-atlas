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
    const pages = fs.readdirSync(dir,{recursive:true}).filter(path=>path.endsWith('index.html'))
    for(const file of ['page.css','page.js','study.js','collatz.js']){
      const hash = require('node:crypto').createHash('sha256').update(fs.readFileSync(dir+file)).digest('hex').slice(0,12)
      const ref = new RegExp('"(/?)'+file.replace('.', '[.]')+'([?]v=[a-f0-9]+)?"','g')
      for(const path of pages){
        const html = fs.readFileSync(dir+path,'utf8')
        const updated = html.replace(ref, '"$1'+file+'?v='+hash+'"')
        if(updated!==html) fs.writeFileSync(dir+path,updated)
      }
    }
  })
