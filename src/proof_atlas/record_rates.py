"""One closed theorem from labeled frequency records to exact rates."""

import hashlib
from fractions import Fraction

from .frequency_certificate import audit_prefix
from .strata import parse_table, standardize


def rate_prefix(table, raw, name, standardized, *, display=True):
    headers, rows = parse_table(table["excerpt"])
    prefix, tests, cells, freq = audit_prefix(table, raw, name)
    links = [
        tuple(cells[label, group, level][1] for level in table["frequencies"]["levels"])
        for label, _ in rows
        for group in headers[1:]
    ]
    prefix += f"""    let links : List (Nat × Nat) := {links}
    let used := links.flatMap (fun p => [p.1, p.2])
    let indices := fun (k : Nat) => links[k]?.getD (0,0)
    let frequency := fun (i : Nat) => ((fields i)[{freq}]?.bind decimal).getD 0
    let readCell := fun (k : Nat) =>
      let p := indices k
      let yes := frequency p.1
      (yes, yes + frequency p.2)
    let verified := fun (k a b : Nat) =>
      let p := indices k
      readCell k == (a,b) && audit (k / 2 + 2) (k % 2 + 2) p.1 p.2 a b
    let strata := List.range (links.length / 2)
    let pool := fun (g : Nat) =>
      let cells := strata.map (fun i => readCell (2 * i + g))
      ((cells.map Prod.fst).sum, (cells.map Prod.snd).sum)
"""
    if display:
        prefix += """    let cross := fun (a b : Nat × Nat) => (a.1 * b.2, b.1 * a.2)
"""
    if standardized:
        prefix += """    let weights := strata.map (fun i => (readCell (2*i)).2 + (readCell (2*i+1)).2)
    let weighted := fun (g : Nat) =>
      let parts := strata.map (fun i =>
        let f := readCell (2*i+g)
        (f.1 * (weights[i]?.getD 0), f.2))
      let sum := parts.foldl (fun (x : Nat × Nat) y => (x.1*y.2 + y.1*x.2, x.2*y.2)) (0,1)
      (sum.1, sum.2 * weights.sum)
"""
        if display:
            prefix += """    let hundredths := fun (f : Nat × Nat) =>
      let q := f.1 * 10000 / f.2
      let twice := 2 * (f.1 * 10000 % f.2)
      if twice > f.2 || (twice == f.2 && q % 2 == 1) then q+1 else q
"""

    return prefix, tests, links, headers, rows


def link_rates(fields, table, raw, index, standardized, explain, order_check=None):
    name = f"recordRates{index}"
    prefix, tests, links, headers, rows = rate_prefix(table, raw, name, standardized)
    if explain:
        prefix += """    let step := fun (i g own common before after : Nat) =>
      let f := readCell (2*i+g)
      let total := (pool g).2
      let w := weights[i]?.getD 0
      hundredths (f.2, total) == own && hundredths (w, weights.sum) == common &&
        hundredths (f.1, total) == before && hundredths (f.1*w, f.2*weights.sum) == after
"""

    def check(span, meaning, cell=None):
        entry = dict(lean=f"({span})", meaning=meaning)
        if cell:
            entry["cell"] = cell
        tests.append(entry)

    check(
        "used.eraseDups.length = csv.length - 1 ∧ used.all (fun r => 0 < r && r < csv.length) = true ∧ used.length = csv.length - 1",
        "Every CSV record used exactly once",
    )
    check("links.length = 2 * (table.length - 2)", "Two fractions per data row")

    def order(i, left, right):
        label, _, _, sign = fields["table"]["rows"][i]
        expr = f"cross ({left}) ({right})"
        check(f"({expr}).1 {sign} ({expr}).2", f"{label} · {headers[1]} {sign} {headers[2]}", [i + 1, 3])

    for i, (label, counts) in enumerate(rows):
        for g in range(2):
            k = 2 * i + g
            a, b = counts[2 * g : 2 * g + 2]
            check(
                f"verified {k} {a} {b} = true",
                f"{label} · {headers[g+1]} · records {links[k][0]} and {links[k][1]}",
                [i + 1, g + 1],
            )
        order(i, f"readCell {2*i}", f"readCell {2*i+1}")
    totals = [sum(col) for col in zip(*(counts for _, counts in rows))]
    for g in range(2):
        check(
            f"pool {g} = ({totals[2*g]}, {totals[2*g+1]})", f"Pooled · {headers[g+1]}", [len(rows) + 1, g + 1]
        )
    order(len(rows), "pool 0", "pool 1")
    if standardized:
        weights, values, _, _ = standardize(rows)
        check(f"weights = {weights}", "Combined row totals in table order")
        for g, v in enumerate(values):
            check(
                f"(weighted {g}).2 > 0 ∧ (weighted {g}).1 * {v.denominator} = (weighted {g}).2 * {v.numerator} ∧ hundredths (weighted {g}) = {round(v*10000)}",
                f"Exact weighted fraction and rounded percentage · {headers[g+1]}",
                [len(rows) + 2, g + 1],
            )
        order(len(rows) + 1, "weighted 0", "weighted 1")
    if explain:
        for i, (label, counts) in enumerate(rows):
            common = Fraction(weights[i], sum(weights))
            for g in range(2):
                a, b = counts[2 * g : 2 * g + 2]
                own = Fraction(b, totals[2 * g + 1])
                rate = Fraction(a, b)
                parts = [round(v * 10000) for v in (own, common, rate * own, rate * common)]
                args = " ".join(map(str, parts))
                check(
                    f"step {i} {g} {args} = true",
                    f"{label} · {headers[g+1]} · observed and common shares, then contributions in hundredths of a percentage point",
                )
                tests[-1]["weight_step"] = [i, g, *parts]
    if order_check:
        tests.append(order_check)
        prefix = "set_option synthInstance.maxSize 1024\n" + prefix
    source = prefix + "    " + " ∧\n    ".join(t["lean"] for t in tests) + " := by\n  decide\n"
    fields.update(
        alignment=tests,
        formal=dict(
            module=f"RecordRates{index}",
            name=name,
            dependency="Nat",
            sha256=hashlib.sha256(source.encode()).hexdigest(),
        ),
        scope="Lean checks record coverage, labels, cell fractions and rate comparisons directly from the selected CSV and Markdown strings."
        + (
            " The same theorem checks the combined row weights, exact weighted rates and displayed percentages rounded to nearest with ties to even."
            if standardized
            else ""
        ),
        proof="Read both frequencies for each cell. The first is the numerator and their sum is the denominator. "
        + fields["proof"],
    )
    return fields, source
