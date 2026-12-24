"""Lean controls for coverage, aggregation, ties and rounded standardized percentages."""

from pathlib import Path
import subprocess
import sys
import tempfile

from proof_atlas.strata import derive


def main(root):
    source = (root / "lean/RecordRates2.lean").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Control.lean"
        for label, old, new in [
            ("share", "step 0 0 3066", "step 0 0 3065"),
            ("contribution", "step 0 1 589 2061 485 1699", "step 0 1 589 2061 485 1698"),
            ("reuse", "[(1, 2), (3, 4)", "[(1, 2), (3, 2)"),
            ("extra", '"24,Rejected,Female,F,317"]', '"24,Rejected,Female,F,317", "25,Admitted,Male,X,1"]'),
            ("pool", "pool 0 = (1198, 2691)", "pool 0 = (1199, 2691)"),
            ("weights", "[933, 585, 918", "[932, 586, 918"),
            ("rounding", "hundredths (weighted 1) = 4300", "hundredths (weighted 1) = 4299"),
            ("sign", "(weighted 1)).1 <", "(weighted 1)).1 >"),
        ]:
            assert source.count(old) == 1, label
            path.write_text(source.replace(old, new))
            run = subprocess.run(["lean", path.name], cwd=tmp, capture_output=True, text=True)
            assert (
                run.returncode and "Tactic `decide` proved" in run.stdout and "is false" in run.stdout
            ), run.stdout[:400]
            print(label, "rejected as false")
        # Update both records and the manuscript cell consistently. The local
        # audit should pass while the stale pool and weighted checks fail.
        revised = source
        for old, new in [
            ("1,Admitted,Male,A,512", "1,Admitted,Male,A,513"),
            ("2,Rejected,Male,A,313", "2,Rejected,Male,A,312"),
            ("512/825", "513/825"),
            ("verified 0 512 825", "verified 0 513 825"),
        ]:
            assert revised.count(old) == 1
            revised = revised.replace(old, new)
        local, remainder = revised.split("    (pool 0 =", 1)
        path.write_text(local + "    True := by\n  decide\n")
        subprocess.run(["lean", path.name], cwd=tmp, check=True)
        for label, check in [
            ("stale pool", "    (pool 0 =" + remainder.split(" ∧\n", 1)[0]),
            (
                "stale weighted rate",
                next(
                    line.removesuffix(" ∧")
                    for line in remainder.splitlines()
                    if "hundredths (weighted 0)" in line
                ),
            ),
        ]:
            path.write_text(local + check + " := by\n  decide\n")
            run = subprocess.run(["lean", path.name], cwd=tmp, capture_output=True, text=True)
            assert (
                run.returncode and "Tactic `decide` proved" in run.stdout and "is false" in run.stdout
            ), run.stdout[:400]
            print(label, "rejected after locally consistent revision")
        # Percentages of 0.005 and 0.015 round in opposite directions.
        spec = dict(group="Group", outcome="Status", levels=["Yes", "No"], frequency="N", file="counts.csv")
        records = ["N,Status,Group,Site"]
        for site in ("B", "A"):
            for group, n in [("X", 1), ("Y", 3)]:
                records.extend([f"{20000-n},No,{group},{site}", f"{n},Yes,{group},{site}"])
        table = dict(
            frequencies=spec,
            excerpt="| Site | X | Y |\n| --- | --- | --- |\n| A | 1/20000 | 3/20000 |\n| B | 1/20000 | 3/20000 |",
        )
        for standardize in [True, False]:
            claim = dict(
                id="results",
                strata="table",
                from_records=True,
                standardize=standardize,
                explain_weights=standardize,
            )
            fields, synthetic = derive(
                claim, {"table": table}, 1, datasets={"counts.csv": "\n".join(records).encode()}
            )
            if standardize:
                assert fields["table"]["rows"][-1][1:3] == ["0.00%", "0.02%"]
            path.write_text(synthetic)
            subprocess.run(["lean", path.name], cwd=tmp, check=True)
            print("Reordered records and columns compiled, standardize", standardize)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
