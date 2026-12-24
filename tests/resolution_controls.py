"""Produce independently grouped answers for every partial query of small example grids."""

import json
from itertools import combinations, product
from pathlib import Path
import sys
from proof_atlas.rules import rule
from proof_atlas.resolve_grid import diagnose, resolve, support, outside


def check(key):
    root = Path(key)
    ev = json.loads((root / "atlas.config.json").read_bytes())["replayEvidence"]
    data = json.loads(ev["guide"])["grid"]
    sizes = [len(a["choices"]) for a in data["plan"]["axes"]]
    cells = [[c["holds"] for c in r["cells"]] for r in data["results"]]
    points = list(product(*(range(n) for n in sizes)))
    cases = []
    for known in product(*([None, *range(n)] for n in sizes)):
        for mask in range(1 << len(data["conditions"])):
            required = [i for i in range(len(data["conditions"])) if mask & (1 << i)]
            request = dict(grid=data["digest"], known=list(known), required=required)
            answer = resolve(data, request)
            rows = answer["yes"] + answer["no"]
            if rows:
                # A decision is possible exactly when each observed tuple has a unique truth value.
                eligible = []
                for subset in range(1 << len(sizes)):
                    columns = [i for i in range(len(sizes)) if subset & (1 << i)]
                    labels = {tuple(points[r][j] for j in columns) for r in rows}
                    labelled = {(tuple(points[r][j] for j in columns), cells[r][-1]) for r in rows}
                    if len(labels) == len(labelled):
                        eligible.append(columns)
                assert [v for v in eligible if len(v) == min(map(len, eligible))] == answer["minimum"]
            universe = set(range(len(points)))
            allowed = [
                {i for i, p in enumerate(points) if p[j] == k} for j, k in enumerate(known) if k is not None
            ]
            allowed.extend({i for i, c in enumerate(cells) if c[j]} for j in required)

            def matches(columns):
                return universe.intersection(*(allowed[j] for j in columns))

            assert matches(range(len(allowed))) == set(rows)
            basis = support(data, request, answer)
            outcomes = {cells[r][-1] for r in rows}
            assert bool(basis) == (len(outcomes) == 1)
            if basis:
                opposing = {r for r in universe if cells[r][-1] not in outcomes}
                core = set(basis["core"])
                assert not matches(core) & opposing
                for j, witness in zip(basis["core"], basis["witnesses"], strict=True):
                    assert min(matches(core - {j}) & opposing) == witness
            extra = outside(data, request, answer)
            expected = []
            for i, probe in enumerate(data["plan"]["probes"]):
                truth = [c["holds"] for c in data["probes"][i]["cells"]]
                if truth[-1] in outcomes or any(not truth[j] for j in required):
                    continue
                if all(k is None or probe["values"][j] == k for j, k in enumerate(known)):
                    expected.append(i)
            assert extra == expected
            info = diagnose(data, request)
            if rows:
                assert info is None
            else:
                core = set(info["core"])
                assert not matches(core)
                for j, witness in zip(info["core"], info["witnesses"], strict=True):
                    assert min(matches(core - {j})) == witness
                active = set(range(len(allowed)))
                for count in range(1, len(active) + 1):
                    alternatives = [
                        (i, cols)
                        for cols in combinations(range(len(active)), count)
                        for i in matches(active - set(cols))
                    ]
                    if alternatives:
                        break
                assert sorted(alternatives) == [(r["row"], tuple(r["release"])) for r in info["nearest"]]
            general = rule(data, request, answer)
            bad = [i for i in sorted(rows) if not cells[i][-1]]
            failures = [i for i in expected if not data["probes"][i]["cells"][-1]["holds"]]
            assert general["witness"] == (
                f"AtlasPoint{bad[0]}" if bad else f"AtlasProbe{failures[0]}" if failures else None
            )
            cases.append([known, required, answer, info, basis, extra, general])
    Path(key + "-all.json").write_text(json.dumps(cases))
    from collections import Counter

    print(key, Counter(c[-1]["status"] for c in cases))
    print(
        key,
        len(cases),
        "settled, reversed, rescued",
        sum(bool(c[4]) for c in cases),
        sum(bool(c[4] and c[5]) for c in cases),
        sum(bool(c[3] and c[5]) for c in cases),
    )


for key in sys.argv[1:]:
    check(key)
