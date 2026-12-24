"""Sharp bounds for unrecorded presences in two fixed samples."""

import hashlib
from pathlib import Path
from .strata import parse_table


def allocation_checks(headers, rows, tests):
    proofs = []
    for col in (0, 2):
        site = headers[1 + col // 2]
        cells = [f"({v[col+1]}-{v[col]})" for _, v in rows]
        capacities = [v[col + 1] - v[col] for _, v in rows]
        for j, (label, _) in enumerate(rows):
            others = "[" + ", ".join(cells[:j] + cells[j + 1 :]) + "]"
            rest = sum(capacities) - capacities[j]
            i = 2 * j + col // 2
            n, k = f"n{i}", f"k{i}"
            tests.append(
                (
                    f"{site} · {label} feasible misses",
                    f"(∀ {n} {k} : Nat, canAssign {others} {cells[j]} {n} {k} ↔ {n} - {rest} ≤ {k} ∧ {k} ≤ min {n} {capacities[j]})",
                )
            )
            proofs.append(f"assignment_range {others} {cells[j]}")
    return proofs


def derive(statement, statements, index):
    ref = statement["missed_detections"]
    if (
        not isinstance(ref, str)
        or ref not in statements
        or ref == statement["id"]
        or ref not in statement.get("rests_on", [])
    ):
        raise ValueError("Cite the separate detection table in rests_on")
    headers, rows = parse_table(statements[ref]["excerpt"])
    columns = list(zip(*(values for _, values in rows)))
    a, b, c, d = map(sum, columns)
    low, high = headers[1:]
    if a * d >= c * b or c == d:
        raise ValueError("Put the lower pooled detection rate first and keep the higher rate below one")
    if max(b, d) > 2**31 - 1:
        raise ValueError("Use sample sizes below 2^31 for interactive counts")
    q, r = divmod(c * b, d)
    first = q - a + int(r != 0)
    reverse = q - a + 1
    sign = ">" if r else "="
    sums = " ∧ ".join(f"({' + '.join(map(str,col))} : Nat) = {sum(col)}" for col in columns)
    tests = [
        ("Recorded totals", f"({sums})"),
        ("Recorded ordering", f"(({a} : Nat) * {d} < {c} * {b})"),
        (
            "Exact guarantee",
            f"(∀ m : Nat, (∀ x y : Nat, x ≤ {b-a} → y ≤ {d-c} → x ≤ m → ({a}+x)*{d} < ({c}+y)*{b}) ↔ m < {first})",
        ),
        ("First counterexample", f"(({first} : Nat) ≤ {b-a} ∧ ({a}+{first})*{d} {sign} {c}*{b})"),
        ("Strict reversal", f"(({reverse} : Nat) ≤ {b-a} ∧ ({a}+{reverse})*{d} > ({c}+0)*{b})"),
        (
            "Why fewer cannot reverse it",
            f"(∀ x y : Nat, x ≤ {b-a} → y ≤ {d-c} → ({a}+x)*{d} > ({c}+y)*{b} → {reverse} ≤ x)",
        ),
    ]
    certified = statement.get("certify_allocations")
    prefix = ""
    extra = ""
    if certified:
        prefix = Path(__file__).with_name("Allocation.lean").read_text() + "\n"
        extra = ", " + ", ".join(allocation_checks(headers, rows, tests))
    name = f"missedDetections{index}"
    source = (
        prefix
        + f"theorem {name} :\n    "
        + " ∧\n    ".join(test for _, test in tests)
        + f""" := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_{extra}⟩
  · intro m
    constructor
    · intro h
      by_cases hm : {first} ≤ m
      · have bad := h {first} 0 (by decide) (by decide) hm
        omega
      · omega
    · intro hm x y hx hy h
      omega
  · intro x y hx hy h
    omega
"""
    )
    outcome = "ties the rates" if not r else "already reverses the order"
    fields = dict(
        text=f"{high} recorded more detections per plot ({c}/{d} versus {a}/{b}). Even among the surveyed plots, the true ordering depends on missed detections. With no misses at {high}, missing {first} occupied plots at {low} {outcome}.",
        proof=f"Each miss adds one occupied plot. The hardest case for a strict {high} lead is zero misses there. Compare ({a} + x) × {d} with {c} × {b}. A cap of {first-1} misses at {low} guarantees the lead. Any larger cap allows a counterexample. A strict reversal needs at least {reverse} misses at {low}.",
        assumptions="Each plot appears once. Every detection is genuine. Any subset of plots without a detection may be occupied.",
        scope=f"Lean checks the sums, cross products, exact cap and minimum reversal for integer totals. x and y count misses at {low} and {high}, respectively. Python reads the table. The browser illustrates one allocation by row.",
        limit="The survey supplies no bound on misses and no sampling argument for extending these fractions to either population.",
        alignment=[dict(lean=test, meaning=label) for label, test in tests],
        detection_model=dict(
            labels=[low, high], rows=[list(row) for row in rows], first=first, reverse=reverse
        ),
        formal=dict(
            name=name,
            module=f"MissedDetections{index}",
            dependency="Nat",
            sha256=hashlib.sha256(source.encode()).hexdigest(),
        ),
    )
    if certified:
        fields["detection_model"]["allocations"] = True
        fields[
            "proof"
        ] += " Fix one row and a total n. With room for R misses elsewhere, at least n − R must fall here, or zero when R exceeds n. At most the smaller of n and this row’s capacity can fall here. For any integer in between, fill the other rows in order with the remaining misses."
        fields["scope"] = fields["scope"].replace(
            "The browser illustrates one allocation by row.",
            "Lean checks each row’s exact interval. In canAssign the list gives the other row capacities, followed by this row’s capacity, the total n and the selected count k. The browser computes an example.",
        )
    return fields, source
