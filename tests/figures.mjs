// node tests/figures.mjs · the browser's formulas and checks, on the same cases as test_figures.py
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {compile,prepare,restore,write} from '../src/proof_atlas/reader/public/figure.js'
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)))
const cases=read('fixtures/figure-formulas.json')
for(const [text,values,expected] of cases.values)assert.ok(Math.abs(compile(text,Object.keys(values))(values)-expected)<1e-9,text)
for(const [text,values] of cases.undefined)assert.ok(!Number.isFinite(compile(text,Object.keys(values))(values)),text)
for(const text of [...cases.refused,'('.repeat(60)+'1'+')'.repeat(60),'-'.repeat(150)+'1','1+'.repeat(100)+'1'])assert.throws(()=>compile(text,['h']),undefined,text)
const edition={passage:'p',terms:[{name:'flatEnds',sha:'t'}]}
const figure=change=>{const d=read('../examples/figures/figures.json').figures[0];Object.assign(d,{passage:'p',term:{name:'flatEnds',sha:'t'}});change?.(d);return d}
const m=prepare(figure(),edition)
for(const h of [0,.3,1]){
 for(const x of [0,1]){assert.equal(m.at({h},x).y,0);assert.ok(Math.abs(m.at({h},x).dy)<1e-12)}
 assert.ok(Math.abs(m.at({h},.5).y-h)<1e-12)
}
// For a small height the cost tends to the integral of ddy², which is 1024 h² / 5.
assert.ok(Math.abs(m.integrate({h:.001},100)/(1024e-6/5)-1)<1e-3)
assert.throws(()=>prepare(figure(d=>{d.passage='old'}),edition),/text changed/)
assert.throws(()=>prepare(figure(d=>{d.term.sha='old'}),edition),/Lean result changed/)
assert.throws(()=>prepare(figure(d=>{d.renderer='surface/1'}),edition),/cannot draw/)
assert.throws(()=>prepare(figure(d=>{d.functions.dy='31*h*x*(1-x)*(1-2*x)'}),edition),/not the derivative/)
assert.throws(()=>prepare(figure(d=>{d.functions.k='1/x'}),edition),/no value/)
assert.throws(()=>prepare(figure(d=>{d.integral.steps=1e6}),edition),/steps/)
assert.deepEqual(restore(m,write({h:.7,x:.2})),{h:.7,x:.2})
for(const bad of ['h:2,x:.2','h:2,x:0.2','h:0.2','h:0.2,x:0.2,z:1','h:0.2,y:0.2','h:NaN,x:0','','__proto__:1,x:0.1'])assert.throws(()=>restore(m,bad),undefined,bad)
console.log('figures: formulas, checks and saved states agree')
