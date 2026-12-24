"""Run alongside an extracted allocations edition in data/ with Lean on PATH."""

from pathlib import Path
import subprocess
from proof_atlas.detections import derive


def check(source, valid):
    result = subprocess.run(["lean", "--stdin"], text=True, input=source, capture_output=True, timeout=60)
    assert (result.returncode == 0) == valid, result.stdout + result.stderr


source = Path("data/lean/MissedDetections3.lean").read_text()
check(source, True)
for old, new in [
    ("n0 - 80", "n0 - 79"),
    ("min n0 1", "min n0 2"),
    ("[(100-20)]", "[(100-21)]"),
    ("min n c ::", "n :: "),
    ("k ≤ capacity", "k < capacity"),
]:
    assert old in source
    check(source.replace(old, new, 1), False)
table = "|Row|A|B|\n|---|---|---|\n|One|0/1|1/2|\n|Two|1/1|2/3|\n|Three|1/4|3/4|"
_, other = derive(
    dict(id="claim", missed_detections="counts", rests_on=["counts"], certify_allocations=True),
    {"counts": dict(excerpt=table)},
    3,
)
check(other, True)
print("Two certificates accepted, five changed bounds, capacities and definitions rejected")
