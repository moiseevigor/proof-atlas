"""Report clean controls separately from deliberately invalid candidates."""
import json
import sys
from collections import Counter
from check_sums import source_sum

if not __debug__:
    raise RuntimeError('Assertions are required')
rows = json.load(sys.stdin)
counts, accepted = Counter(), Counter()
controls = clean = unsupported = 0
for row in rows:
    if row.get('failed'):
        unsupported += 1
        continue
    unsupported += int(not row['sums'])
    for c in row['sums']:
        controls += 1
        terms = c['terms']
        if not source_sum(terms):
            continue
        clean += 1
        for name, (n, false) in c['mutations'].items():
            counts[name] += n
            accepted[name] += false
        # Coherently alter the displayed equation and its AST. An added
        # unit cannot preserve a cancellation over the reals.
        first = terms[0]
        changed = dict(first, text='('+first['text']+' + 1)',
                       tree={'op':'HAdd.hAdd','args':[first['tree'],{'op':'nat','value':'1'}]})
        counts['residual'] += 1
        accepted['residual'] += source_sum([changed]+terms[1:])
        # Balanced pair keeps the sum; altered display must still fail
        # against the original expression at each occurrence.
        if len(terms)>1:
            pair = [dict(t,text='('+t['text']+op+'1)') for t,op in zip(terms,[' + ',' − '])]
            counts['balancedDisplay'] += 1
            accepted['balancedDisplay'] += source_sum(pair+terms[2:])
print(json.dumps(dict(batch=sys.argv[1],rows=len(rows),unsupported=unsupported,controls=controls,
                      clean=clean,counts=counts,accepted=accepted,total=sum(counts.values()),
                      false=sum(accepted.values()))))
if clean!=controls or sum(accepted.values()):
    raise SystemExit(1)
