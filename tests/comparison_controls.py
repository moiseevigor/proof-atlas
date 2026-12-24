"""Use Lean 4.33.1 on generated controls and a compiled comparison site."""

from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import tempfile

from proof_atlas.unit_certificate import check_comparison, theorem
from proof_atlas.unit_review import differences, snapshot
from proof_atlas.lean import compile_generated


def sample(rows):
    headers = ["Report", "Sample"]
    counts = []
    for j, header in enumerate(headers):
        ids = [row[j] for row in rows]
        counts.append([header, len(set(ids)), sum(ids[:i].count(k) for i, k in enumerate(ids))])
    return dict(
        info=dict(claim="audit", register="data"),
        headers=headers,
        pairs={},
        cells={(i, j): "" for i in [1, 2] for j in [1, 2]},
        counts=counts,
        records={k: dict(values=[v], line=i) for i, (k, v) in enumerate(rows)},
    )


def main(site):
    report = check_comparison(site)
    before, after = [snapshot(site / side, "counts") for side in ("before", "after")]
    with tempfile.TemporaryDirectory() as tmp:
        for error in ("omit", "flags", "counts", "row"):
            wrong = deepcopy(report)
            if error == "omit":
                wrong["pairs"].pop()
            elif error == "flags":
                wrong["pairs"][0]["before"]["shared"] = ["Class"]
            elif error == "counts":
                wrong["counts_equal"] = False
            else:
                wrong["records"][0]["after"]["values"][1] = 31
            source, _ = theorem(before, after, wrong)
            file = Path(tmp) / "Wrong.lean"
            file.write_text(source)
            run = subprocess.run(["lean", file.name], cwd=tmp, capture_output=True, text=True)
            assert run.returncode and "Tactic `decide` proved" in run.stdout and "is false" in run.stdout, run
            print(error, "rejected as false")
    first = sample([(3, 5), (1, 5), (2, 7)])
    for rows in [[(1, 5), (2, 7), (3, 5)], [(4, 9), (3, 6), (1, 5)], [(0, 1)]]:
        second = sample(rows)
        comparison = differences(first, second)
        source, checks = theorem(first, second, comparison)
        record = compile_generated(
            dict(
                formal=dict(module="RegisterRevision", name="registerRevision", dependency="Nat"),
                alignment=[dict(lean=span) for _, span in checks],
            ),
            source,
            "lean",
        )
        assert len(record["packet"]["trace"]["spans"]) == 8
        print("common IDs", comparison["common_reports"], "compiled")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
