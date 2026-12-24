"""Compare the installed browser arithmetic with independent exact rational calculations."""

from fractions import Fraction
import json
from random import Random
import subprocess

from proof_atlas import READER

rng = Random(120)
tables = [
    [[(1, 32), (3, 32)]] * 2,  # 3.125 and 9.375 percent
    [[(1, 100000), (2, 100000)]] * 2,  # same displayed percentage but strict order
    [[(0, 1), (0, 1)], [(1, 1), (1, 1)]],
    [[(99, 100), (10, 10)], [(0, 10), (1, 100)]],
]
for size in range(2, 10):
    for bound in (100, 10**24):
        for _ in range(8):
            rows = []
            for _ in range(size):
                pair = []
                for _ in range(2):
                    total = rng.randint(1, bound)
                    pair.append((rng.randint(0, total), total))
                rows.append(pair)
            tables.append(rows)


def expected(rows, standardize):
    def percent(rate):
        x = round(rate * 10000)
        return f"{x//100}.{x%100:02d}%"

    def record(values, text):
        a, b = values
        return [*text, "<" if a < b else ">" if a > b else "="]

    result = []
    pools = [(sum(a for a, _ in group), sum(b for _, b in group)) for group in zip(*rows, strict=True)]
    for row in [*rows, pools]:
        result.append(record([Fraction(*v) for v in row], [f"{a}/{b}" for a, b in row]))
    if standardize:
        mass = [row[0][1] + row[1][1] for row in rows]
        weighted = [
            sum(Fraction(*row[g]) * w for row, w in zip(rows, mass, strict=True)) / sum(mass) for g in (0, 1)
        ]
        result.append(record(weighted, list(map(percent, weighted))))
    return result


module = (READER / "public/rate-trace.js").as_uri()
js = """
import {rates} from 'MODULE'
import {readFileSync} from 'node:fs'
const cases=JSON.parse(readFileSync(0,'utf8'))
for(const item of cases){
 const pairs=item.map(([yes,no])=>({pair:[{value:BigInt(yes)},{value:BigInt(no)}]}))
 for(const mode of [false,true])console.log(JSON.stringify(rates(pairs,mode).display))
}
""".replace(
    "MODULE", module
)
raw = [[[str(n), str(d - n)] for row in table for n, d in row] for table in tables]
lines = subprocess.check_output(
    ["node", "--input-type=module", "-e", js], input=json.dumps(raw).encode()
).splitlines()
checks = [expected(t, m) for t in tables for m in (False, True)]
for line, answer in zip(lines, checks, strict=True):
    assert json.loads(line) == answer
print(len(checks), "tables and", 3 * sum(map(len, checks)), "values and order signs matched")
