const fs = require('node:fs')
const sass = require('sass')
const postcss = require('postcss')
const modules = require('postcss-modules')
for(const name of ['Editor','Reading']){
const from = __dirname + '/'+name+'.module.scss'
postcss([modules({generateScopedName:'atlas_[local]',getJSON(){}})])
  .process(sass.compile(from).css,{from})
  .then(result=>fs.writeFileSync(__dirname+'/'+name.toLowerCase()+'.css',result.css))
}
