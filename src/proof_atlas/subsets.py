"""Finite sensitivity analysis for a two-group frequency table."""

from fractions import Fraction
import csv
import io
import hashlib
import html
import json

from .strata import parse_table


def selections(rows):
    if not 2 <= len(rows) <= 6:
        raise ValueError("Use two to six strata for exhaustive subset review")

    def order(a, b):
        return ">" if a > b else "<" if a < b else "="

    results = []
    for mask in range(1, 1 << len(rows)):
        indices = [i for i in range(len(rows)) if mask & (1 << i)]
        cells = [rows[i][1] for i in indices]
        a, b, c, d = map(sum, zip(*cells))
        common = [
            sum(Fraction(row[k], row[k + 1]) * (row[1] + row[3]) for row in cells) / (b + d) for k in (0, 2)
        ]
        results.append(
            dict(
                indices=indices,
                totals=[str(v) for v in (a, b, c, d)],
                rates=[round(v * 10000) for v in [Fraction(a, b), Fraction(c, d), *common]],
                signs=[order(a * d, b * c), order(*common)],
            )
        )
    return results


def derive(statement, statements, index, *, datasets):
    from .frequency_certificate import audit_prefix

    table = statements[statement["subsets"]]
    spec = table["frequencies"]
    raw = datasets[spec["file"]]
    headers, rows = parse_table(table["excerpt"])
    name = f"subsetRates{index}"
    prefix, tests, cells, _ = audit_prefix(table, raw, name)
    data = [tuple(counts) for _, counts in rows]
    prefix += f"""    let data : List (Nat × Nat × Nat × Nat) := {data}
    let cell := fun (i g : Nat) =>
      let p := data[i]?.getD (0,0,0,0)
      if g == 0 then (p.1,p.2.1) else p.2.2
    let valid := fun (i g y n : Nat) =>
      let p := cell i g
      audit (i+2) (g+2) y n p.1 p.2
    let pooled := fun (s : List Nat) (g : Nat) =>
      let parts := s.map (fun i => cell i g)
      ((parts.map Prod.fst).sum, (parts.map Prod.snd).sum)
    let weight := fun (i : Nat) => (cell i 0).2 + (cell i 1).2
    let mixed := fun (s : List Nat) (g : Nat) =>
      let parts := s.map (fun i => ((cell i g).1 * weight i, (cell i g).2))
      let z := parts.foldl (fun (x : Nat × Nat) y => (x.1*y.2+y.1*x.2,x.2*y.2)) (0,1)
      (z.1,z.2 * (s.map weight).sum)
    let percent := fun (p : Nat × Nat) =>
      let x := p.1 * 10000
      let q := x / p.2
      let r := 2 * (x % p.2)
      if r > p.2 || (r == p.2 && q % 2 == 1) then q+1 else q
    let sign := fun (x y : Nat × Nat) => compare (x.1*y.2) (y.1*x.2)
    let review := fun (s : List Nat) (a b c d u v w z : Nat) (p q : Ordering) =>
      let x := mixed s 0
      let y := mixed s 1
      pooled s 0 == (a,b) && pooled s 1 == (c,d) && b > 0 && d > 0 && x.2 > 0 && y.2 > 0 &&
        percent (a,b) == u && percent (c,d) == v && percent x == w && percent y == z &&
        sign (a,b) (c,d) == p && sign x y == q
"""
    for i, (label, _) in enumerate(rows):
        for g, group in enumerate(headers[1:]):
            y, n = [cells[label, group, level][1] for level in spec["levels"]]
            tests.append(
                dict(
                    lean=f"(valid {i} {g} {y} {n} = true)",
                    meaning=f"{label} · {group} · CSV records {y} and {n}",
                )
            )
    signs = {"<": ".lt", "=": ".eq", ">": ".gt"}
    results = selections(rows)
    for k, item in enumerate(results, 1):
        ids = item["indices"]
        args = " ".join([*item["totals"], *map(str, item["rates"]), *(signs[s] for s in item["signs"])])
        membership = f"cases[{k-1}]? = some {ids} ∧ " if statement.get("certify_coverage") else ""
        tests.append(
            dict(
                lean=f"({membership}review {ids} {args} = true)",
                meaning="Included rows · " + ", ".join(rows[i][0] for i in ids),
                subset=k,
            )
        )

    def conjunction(items):
        if len(items) == 1:
            return items[0]["lean"]
        mid = len(items) // 2
        return "(" + conjunction(items[:mid]) + " ∧\n    " + conjunction(items[mid:]) + ")"

    options = "set_option synthInstance.maxSize 4096\nset_option maxHeartbeats 2000000\n"
    scope = "Lean checks the listed count pairs against the CSV and manuscript strings. For each listed selection it checks pooled totals, four rounded percentages and both exact orderings."
    if statement.get("certify_coverage"):
        from .subset_coverage import BASE, extend

        extra, universal = extend(results, tests)
        goal = " ∧\n    ".join(t["lean"] for t in universal) + " ∧\n    " + conjunction(tests)
        source = (
            BASE.read_text()
            + "\n"
            + options
            + prefix
            + extra
            + "    "
            + goal
            + " := by\n  exact ⟨atlasCoverage _, atlasLowerBound _ _ _ (by decide), by decide⟩\n"
        )
        tests.extend(universal)
        scope += " Lean also checks enumeration, uniqueness, order counts and the omission bound. Python verifies file digests and record coverage."
    else:
        source = options + prefix + "    " + conjunction(tests) + " := by\n  decide\n"
        scope += " Python enumerates the selections and verifies file digests and record coverage."
    return (
        dict(
            alignment=tests,
            formal=dict(
                module=f"SubsetRates{index}",
                name=name,
                dependency="Nat",
                sha256=hashlib.sha256(source.encode()).hexdigest(),
            ),
            scope=scope,
        ),
        source,
    )


def render_subsets(statement, paper, place, linked, routes, datasets):
    ref = statement["subsets"]
    if ref not in statement.get("rests_on", []) or ref == statement["id"]:
        raise ValueError("Cite the frequency table supplying the subsets")
    table = paper["statements"][place[ref]]
    if "frequencies" not in table:
        raise ValueError("Subsets require a reconciled frequency table")
    headers, rows = parse_table(table["excerpt"])
    results = selections(rows)
    spec = table["frequencies"]
    records = [[int(n) for n in r[2].split(", ")] for r in table["table"]["rows"]]
    raw = datasets[spec["file"]]
    stream = io.StringIO(raw.decode("utf-8-sig"), newline="")
    lines = stream.readlines()
    reader = csv.reader(lines, strict=True)
    records_text = []
    start = 0
    for _ in reader:
        records_text.append("".join(lines[start : reader.line_num]).rstrip("\r\n"))
        start = reader.line_num
    data = dict(
        lines=records_text,
        headers=headers,
        labels=[r[0] for r in rows],
        records=records,
        file=spec["file"],
        sha=spec["sha256"],
        results=results,
        claim=place[statement["id"]],
    )
    if linked:
        data["id"] = linked[0]
        spans = {t["subset"]: t["lean"] for t in statement["alignment"] if "subset" in t}
        for mask, item in enumerate(results, 1):
            paths = [path for path in routes[spans[mask]] if path.startswith("type/")]
            if len(paths) != 1:
                raise ValueError("Expected one subset statement position")
            item["route"] = paths[0]
    if statement.get("certify_coverage"):
        from .subset_coverage import summary

        data["coverage"] = summary(results)
        proof = {}
        for test in statement["alignment"]:
            if "coverage" in test:
                positions = [p for p in routes[test["lean"]] if p.startswith("type/")]
                if len(positions) != 1:
                    raise ValueError("Expected one coverage statement position")
                proof[test["coverage"]] = positions[0]
        data["coverage"]["proof"] = proof
    payload = html.escape(json.dumps(data, ensure_ascii=False))
    return f'<section data-subsets="{payload}"><p>Checking archived frequency records…</p></section>'
