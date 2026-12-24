"""Run with the installed module and Lean 4.33.1 on PATH."""

import subprocess
from pathlib import Path
from test_detections import model


def check(source, valid):
    result = subprocess.run(["lean", "--stdin"], text=True, input=source, capture_output=True, timeout=60)
    assert (result.returncode == 0) == valid, result.stdout + result.stderr


source = Path("data/lean/MissedDetections3.lean").read_text()
check(source, True)
for args in [(0, 3, 1, 2), (0, 2, 1, 4), (1, 3, 2, 3)]:
    check(model(*args)[1], True)
for old, new in [
    ("m < 52", "m < 53"),
    ("m < 52", "m < 51"),
    ("(29+52)", "(29+51)"),
    ("53 ≤ x", "54 ≤ x"),
    ("9 + 20", "8 + 20"),
    ("x ≤ 81", "x ≤ 51"),
]:
    assert old in source
    check(source.replace(old, new), False)
print("Four Lean examples accepted, six false variants rejected")
