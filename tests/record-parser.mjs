import assert from 'node:assert/strict'
import {csvRecords,checkedPairs} from '../src/proof_atlas/reader/public/record-links.js'
const csv='Dept,Group,Outcome,N,Note\r\n"North, East",A,no,1,"line\n2"\r\n"North, East",B,yes,2,"quote ""here"""\r\n"North, East",A,yes,3,\r\n"North, East",B,no,4,'
const records=csvRecords(csv)
assert.equal(records.length,5)
assert.equal(records[1].cells[4],'line\n2')
assert.equal(records[2].cells[4],'quote "here"')
assert.equal(records[3].raw,'"North, East",A,yes,3,')
const statement={
 excerpt:'| Dept | A | B |\n| --- | --- | --- |\n| North, East | 3/4 | 2/6 |',
 frequencies:{group:'Group',outcome:'Outcome',frequency:'N',levels:['yes','no']},
 table:{rows:[['North, East · A','3 + 1 = 4','3, 1'],['North, East · B','2 + 4 = 6','2, 4']]}
}
assert.deepEqual(checkedPairs(statement,records).map(row=>row.fraction),['3/4','2/6'])
for(const broken of [csv.replace('no,1','no,2'),csv.replace('A,no','B,no'),csv.replace('no,1','yes,1'),csv.replace('Dept','Unit')]){
 assert.throws(()=>checkedPairs(statement,csvRecords(broken)))
}
assert.throws(()=>csvRecords('a,"missing'))
assert.throws(()=>csvRecords('"a"b'))
