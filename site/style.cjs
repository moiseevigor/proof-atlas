const fs = require('node:fs')
const sass = require('sass')
const postcss = require('postcss')
const modules = require('postcss-modules')
const from = 'site/Page.module.scss'
postcss([modules({generateScopedName: 'atlas_[local]',getJSON(){}})])
  .process(sass.compile(from).css, {from})
  .then(result => fs.writeFileSync('build/pages/page.css', result.css))
