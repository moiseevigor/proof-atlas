"""Run with the installed wheel and Lean 4.33.1. All data are fictional."""

from pathlib import Path
import subprocess
import tempfile

from proof_atlas import manuscript, project, starter


def main():
    examples = Path(__file__).resolve().parents[1] / "examples"
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        original, rebuilt = base / "original", base / "rebuilt"
        starter.init(original, example="units")
        manuscript.annotate(examples / "units.md", examples / "units.json", rebuilt, compile_sources=True)
        assert project.validate(original, packets=True) == project.validate(rebuilt, packets=True)
        source = (rebuilt / "lean/Units2.lean").read_text()
        # The Work count is also four. Change only the Learner pair claim.
        target = "a.2.2.1 == b.2.2.1))).length = 4"
        assert source.count(target) == 1
        # Swap two submissions between learners. The group sizes and all eight
        # counts are unchanged, but report 11 now matches 16 instead of 12.
        swapped = source.replace("(12, 102, 31, 8)", "(12, 102, 32, 8)").replace(
            "(16, 103, 32, 8)", "(16, 103, 31, 8)"
        )
        assert swapped != source
        counts_only = swapped.split("    ((rows.flatMap (fun a => (rows.filter")[0].removesuffix(" ∧\n")
        assert counts_only.endswith("length = 7)")
        (base / "CountsOnly.lean").write_text(counts_only + " := by\n  decide\n")
        subprocess.run(["lean", "CountsOnly.lean"], cwd=base, check=True)
        print("Swapped learner IDs still satisfy the eight counts")
        for name, old, new in [
            ("SwappedLearners", source, swapped),
            ("IncorrectPairs", target, target[:-1] + "5"),
            ("ChangedLearner", "(12, 102, 31, 8)", "(12, 102, 32, 8)"),
        ]:
            assert source.count(old) == 1
            file = base / f"{name}.lean"
            file.write_text(source.replace(old, new))
            run = subprocess.run(["lean", file.name], cwd=base, capture_output=True, text=True)
            assert (
                run.returncode != 0 and "Tactic `decide` proved" in run.stdout and "is false" in run.stdout
            ), run
            print(name, "rejected as false")


if __name__ == "__main__":
    main()
