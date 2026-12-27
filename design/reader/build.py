"""Build three self-contained reader prototypes from public proof packets."""
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / 'build/reader-proposals'
PORTS = [[], [], [], [], [], ['fn','arg'], ['domain','body'], ['domain','body'],
         ['type','value','body'], [], ['expr'], ['expr']]
half = 'value/body/fn/arg/body/body'
# Editorial references. A source excerpt and an occurrence have distinct scopes.
links = [
    ('Collatz',1,1,half+'/type/fn/arg/fn','step'),
    ('Collatz',3,5,'type/body/fn/arg/fn/fn','walk'),
    ('Collatz',7,8,'value/body','Nat.recAux'),
    ('Collatz',9,9,'value/body/fn/fn/arg','Eq.refl'),
    ('Collatz',10,14,half+'/value/arg/arg','Decidable.casesOn'),
    ('Collatz',15,15,half+'/body','Eq.mpr'),
    ('OddTurn',3,4,'value','And.intro'),
    None,
]

def build():
    packets = {}
    evidence = []
    for item in links:
        if not item:
            evidence.append(None)
            continue
        name, start, end, route, head = item
        src = ROOT / 'site/editions' / name
        raw = src.with_suffix('.json.gz').read_bytes()
        record = json.loads(gzip.decompress(raw))
        source = src.with_suffix('.lean').read_text()
        assert record['source'].startswith(source)
        z = record['packet']
        root, *steps = route.split('/')
        node = z[root]
        for port in steps:
            node = z['children'][node][PORTS[z['kind'][node]].index(port)]
        h = node
        while z['kind'][h] == 5:
            h = z['children'][h][0]
        assert z['payloads'][h]['name'] == head, (route, h)
        packets[name] = dict(z, sha=hashlib.sha256(raw).hexdigest(),
                             source=source.splitlines(), version=record['version'])
        evidence.append(dict(name=name,start=start,end=end,route=route,head=head,node=node))
    data = json.dumps(dict(evidence=evidence,packets=packets,ports=PORTS),
                      ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c')
    html = (HERE / 'index.html').read_text().replace('/*STYLES*/',(HERE/'reader.css').read_text())
    html = html.replace('/*DATA*/',data).replace('/*LOGIC*/',(HERE/'ui.js').read_text())
    OUT.mkdir(exist_ok=True,parents=True)
    for mode in ('paper','review','structure'):
        (OUT/f'{mode}.html').write_text(html.replace('START_VIEW',mode))
    print('Verified', len(links)-1, 'source and term links. Built',OUT)

if __name__ == '__main__':
    build()
