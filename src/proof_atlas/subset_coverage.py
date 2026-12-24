"""Finite coverage and sharp omission bounds for the compiled stratum comparisons."""

from pathlib import Path

BASE = Path(__file__).with_name("SubsetCoverage.lean")


def summary(results):
    full = results[-1]
    n = len(full["indices"])

    def reversed_pair(a, b):
        return {a, b} == {"<", ">"}

    def swaps(item):
        return all(reversed_pair(a, b) for a, b in zip(item["signs"], full["signs"], strict=True))

    candidates = [(n - len(item["indices"]), i) for i, item in enumerate(results, 1) if swaps(item)]
    minimum = min(candidates)[0] if candidates else None
    return dict(
        opposite=sum(reversed_pair(*item["signs"]) for item in results),
        unchanged=sum(len(item["indices"]) == n - 1 and item["signs"] == full["signs"] for item in results),
        swaps=len(candidates),
        minimum=minimum,
        witnesses=[i for count, i in candidates if count == minimum],
    )


def extend(results, tests):
    totals = summary(results)
    minimum = totals["minimum"]
    k = minimum if minimum is not None else len(results[-1]["indices"])
    prefix = """    let full := List.range data.length
    let cases := atlasNonempty full
    let orders := fun (s : List Nat) => (sign (pooled s 0) (pooled s 1), sign (mixed s 0) (mixed s 1))
    let opposite := fun (x y : Ordering) => (x == .lt && y == .gt) || (x == .gt && y == .lt)
    let swap := fun (s : List Nat) =>
      opposite (orders s).1 (orders full).1 && opposite (orders s).2 (orders full).2
    let single := cases.filter (fun s => s.length + 1 == full.length)
"""

    def add(key, span, label):
        tests.append(dict(lean=f"({span})", meaning=label, coverage=key))

    add(
        "list",
        "cases.all (fun s => s != [] && s.all (fun i => i < data.length)) = true",
        "Every retained row index is within the table",
    )
    add("unique", f"cases.Nodup ∧ cases.length = {len(results)}", "No duplicate selections and exact count")
    add(
        "opposite",
        f"(cases.filter (fun s => opposite (orders s).1 (orders s).2)).length = {totals['opposite']}",
        "Selections with strictly opposite orderings",
    )
    add(
        "unchanged",
        f"single.length = full.length ∧ (single.filter (fun s => orders s == orders full)).length = {totals['unchanged']}",
        "Single omissions preserving both orderings",
    )
    add(
        "swaps",
        f"(cases.filter swap).length = {totals['swaps']}",
        "Both strict orderings flip relative to all rows",
    )
    if minimum is not None:
        witnesses = [results[i - 1]["indices"] for i in totals["witnesses"]]
        add(
            "witnesses",
            f"cases.filter (fun s => swap s && full.length - s.length == {minimum}) = {witnesses}",
            "All selections attaining the minimum number of omissions",
        )
    universal = [
        dict(
            lean="(∀ s, s ∈ cases ↔ s.Sublist full ∧ s ≠ [])",
            meaning="Coverage of all nonempty selections in table order",
            coverage="all",
        ),
        dict(
            lean=f"(∀ s, s.Sublist full → s ≠ [] → swap s = true → {k} ≤ full.length - s.length)",
            meaning="Necessary number of omissions for two strict flips",
            coverage="bound",
        ),
    ]
    return prefix, universal
