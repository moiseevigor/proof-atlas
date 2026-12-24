"""Select two deterministic strata from the pinned Goedel workbook. No execution."""
import hashlib
import json
from pathlib import Path
import re
import sys
import pyarrow.parquet as pq

def digest(data):
    return hashlib.sha256(data).hexdigest()

source, prior, destination = map(Path, sys.argv[1:4])
batch = int(sys.argv[4]) if len(sys.argv)>4 else 0
assert batch in (0, 1, 2, 3, 4, 5, 6, 7)
assert digest(source.read_bytes()) == '24fcb50eecc2ccbcc52a58c6412c6d10edbeaa9483a97d30e207fb20ef6e2677'
old = json.loads(prior.read_text())
assert len(old) == 24
exclude = {row['problem_id'] for row in old}
strata = {'linarith': [], 'nlinarith': []}
for row in pq.read_table(source, columns=['problem_id', 'full_proof']).to_pylist():
    name, text = row['problem_id'], row['full_proof']
    if name in exclude or not re.fullmatch(r'lean_workbook_(plus_)?[0-9]+', name):
        continue
    clean = re.sub(r'/\-.*?\-/|--[^\n]*', '', text, flags=re.S)
    code = clean[clean.find('theorem '+name):].strip()
    if 'ℝ' not in code or len(code)>700 or code.count('theorem')!=1:
        continue
    match = re.fullmatch(r'theorem [\w\s():ℝ<>=≤≥+*/^.-]+:=\s*by\s+(n?linarith)\s*(\[[\w\s,.()+*/^\-]*\])?', code)
    if not match or re.search(r'\b(axiom|unsafe|def|instance|example|sorry|admit|run_cmd|macro|syntax|set_option|import|end|where|by\s+exact)\b',code):
        continue
    tactic = match[1]
    strata[tactic].append((digest(('AtlasArithmetic1:'+name).encode()),name,code,digest(text.encode())))

destination.mkdir()
selected = []
def statement(code):
    return "".join(code.split(":=", 1)[0].split()[2:])


seen = {statement(code) for candidates in strata.values() for _, _, code, _ in sorted(candidates)[:24]}
if batch >= 3:
    for folder in ('holdout', 'replication', 'third', 'fourth', 'fifth', 'sixth', 'seventh')[:batch]:
        previous = json.loads((destination.parent / folder / 'selection.json').read_text())
        assert len(previous) == 24
        exclude.update(r['name'] for r in previous)
        seen.update(statement(r['code']) for r in previous)
for tactic, candidates in strata.items():
    if batch >= 3:
        if tactic != 'nlinarith':
            continue
        for _, name, code, sha in sorted(candidates):
            goal = code.split(':=')[0].split(':')[-1]
            if name in exclude or statement(code) in seen or not re.search('[≤≥<>]', goal):
                continue
            if batch >= 5 and not re.search(r'(?:>\s*0\b|\b0\s*<)',code.split(':=')[0].rsplit(':',1)[0]):
                continue
            seen.add(statement(code))
            selected.append(dict(name=name, tactic=tactic, sha=sha, code=code))
            if len(selected)==24:
                break
        continue
    if batch < 2:
        assert len(candidates) >= 12*(batch+1)
    for _, name, code, sha in sorted(candidates)[12*batch:]:
        if batch == 2:
            if len(selected) == 24:
                break
            if statement(code) in seen:
                continue
            seen.add(statement(code))
        elif len(selected) == (12 if tactic == 'linarith' else 24):
            break
        selected.append(dict(name=name, tactic=tactic, sha=sha, code=code))
assert len(selected) == 24
(destination/'selection.json').write_text(json.dumps(selected, ensure_ascii=False))
(destination/'Held.lean').write_text('import Mathlib\nopen Real\nset_option maxHeartbeats 3200000\n'+
    '\n\n'.join(r['code']+'\n#print axioms '+r['name'] for r in selected)+'\n')
print({t:len(c) for t,c in strata.items()})
