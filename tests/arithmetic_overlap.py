"""Identify repeated type trees modulo binder names in compiled proof samples."""
import gzip
import hashlib
import json
from pathlib import Path
import sys


def signature(z, root):
    digests = []
    for kind, payload, children in zip(z["kind"], z["payloads"], z["children"]):
        parts = [kind]
        if kind == 4:
            parts.extend([payload["name"], len(payload["levels"])])
        elif kind == 0:
            parts.append(payload["index"])
        elif kind == 9:
            parts.append(payload["value"])
        elif kind in (6, 7):
            parts.append(payload["binderInfo"])
        elif kind == 11:
            parts.extend([payload["typeName"], payload["index"]])
        parts.extend(digests[i] for i in children)
        digests.append(hashlib.sha256(json.dumps(parts).encode()).hexdigest())
        if len(digests) > root:
            return digests[root]


site = Path(sys.argv[1])
manifest = (site / 'public/data/proof-atlas/goedel-sample-manifest.js').read_text()
seen = {}
for d in json.loads(manifest.split('=', 1)[1].strip().rstrip(';'))['edition']['declarations']:
    if d['kind'] == 'theorem' and d['bodyAvailable']:
        z = json.loads(gzip.decompress((site / d['indexFile'].lstrip('/')).read_bytes()))
        seen[signature(z, z['roots'][0])] = d['name']
for folder in sys.argv[2:]:
    for i, line in enumerate((Path(folder) / 'paths.tsv').read_text().splitlines()):
        z = json.loads((Path(folder) / f'{i}.json').read_text())
        key = signature(z, z['type'])
        if key in seen:
            print(z['name'], 'repeats', seen[key])
        else:
            seen[key] = z['name']
