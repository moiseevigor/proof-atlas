"""Exploratory orbit check on printed polynomials with three distinct names.

Use only when the declaration has three distinct real variables. This checks
formula symmetry, not the symmetry of Lean proof terms or hypotheses.
"""
from collections import Counter
import json
import sys
from check_sums import parse


def orbit_summary(terms):
    polys = [parse(t['text']) for t in terms]
    if not polys or any(p is None for p in polys):
        return
    variables = sorted({v for p in polys for monomial in p for v in monomial})
    if len(variables) != 3 or not all(v.startswith('v') for v in variables):
        return
    perm = dict(zip(variables, variables[1:] + variables[:1]))

    def rotate(p):
        return tuple(sorted((tuple(sorted(perm[v] for v in key)), n) for key, n in p))

    counts = Counter(tuple(sorted(p.items())) for p in polys)
    if any(counts[rotate(p)] != n for p, n in counts.items()):
        return
    fixed = sum(n for p, n in counts.items() if rotate(p) == p)
    return fixed, (len(polys)-fixed)//3


assert orbit_summary([{'text':x} for x in ('a*b','b*c','c*a')]) == (0,1)
assert orbit_summary([{'text':x} for x in ('a*b','b*c','c*a','a*b')]) is None
for row in json.load(sys.stdin):
    for block in row.get('sums', []):
        plan = block.get('plan')
        if not plan or not plan['opposite']:
            continue
        terms = [t for t in plan['other'] if t['sign'] != '=']
        summary = orbit_summary(terms)
        if summary and summary[1]:
            print(row['name'], len(terms), *summary)
