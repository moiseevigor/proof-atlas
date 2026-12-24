const sass = require('sass')
const postcss = require('postcss')
const modules = require('postcss-modules')
const fs = require('node:fs')
const from = __dirname + '/Atlas.module.scss'
const css = sass.compile(from).css
postcss([modules({generateScopedName: 'se2_[local]',getJSON(){}})])
  .process(css, {from})
  .then(result => fs.writeFileSync(__dirname + '/public/style.css',result.css))
