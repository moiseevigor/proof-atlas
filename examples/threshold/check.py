"""Check the same pair against the two source editions, in separate Lean environments."""

from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory
from proof_atlas.citation_review import Index
from proof_atlas.replay import replay_sources


def check(root):
    for floor, sign in ((5, ""), (6, "¬ ")):
        edition = Index(root / str(floor))
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            stage = work / "objects"
            replay_sources(edition.root, edition.terms, "lean", work, stage=stage)
            (work / "Control.lean").write_text(
                f"""import Pair

example : {sign}(accepted 5 ∧ accepted 7) := by
  rw [← pairFloor]
  unfold accepted sensorFloor
  decide +kernel
"""
            )
            subprocess.run(
                ["lean", "Control.lean"], cwd=work, env=dict(os.environ, LEAN_PATH=str(stage)), check=True
            )
            print(f"Cutoff {floor} checked {sign}(accepted 5 ∧ accepted 7)")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
