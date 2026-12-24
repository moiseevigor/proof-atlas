"""Check which inputs distinguish the two model definitions in the packed article."""

import json
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile


def check(edition, path):
    with ZipFile(edition) as archive:
        config = json.loads(archive.read("atlas.config.json"))
    guide = json.loads(config["replayEvidence"]["guide"])
    axes = guide["grid"]["plan"]["axes"]
    assert [a["parameter"] for a in axes] == ["x", "y", "before", "after"]
    for axis in axes[:2]:
        assert [v["lean"] for v in axis["choices"]] == ["0", "1"]
    definitions = []
    for item in guide["answers"]:
        known = item["selection"]["known"]
        assert known[:3] == [None] * 3 and item["selection"]["required"] == [1]
        definitions.append(axes[3]["choices"][known[-1]]["lean"])
    a, b = definitions
    source = f"""
def modelA : Nat → Int := {a}
def modelB : Nat → Int := {b}

theorem difference (i : Nat) : modelA i ≠ modelB i ↔ i = 2 := by
  by_cases h : i = 2 <;> simp [modelA, modelB, h]

theorem displayed (i : Nat) (h : i < 2) : modelA i = 204 ∧ modelB i = 204 := by
  have hn : i ≠ 2 := by omega
  simp [modelA, modelB, hn]

-- The observations alone suffice if the question is limited to observed labels.
theorem observedOnly (later before : Nat → Int) (h0 : later 0 = 204)
    (h1 : later 1 = 204) (i : Nat) (hi : i < 2) (early : before i ≤ 202) :
    before i < later i := by
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl <;> omega

-- No extra display label below 2 can distinguish the models. Label 2 can.
example : modelB 2 < 202 ∧ 202 < modelA 2 := by decide
"""
    with path.open("x") as handle:
        handle.write(source)
    subprocess.run(["lean", str(path)], check=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]), Path(sys.argv[2]))
