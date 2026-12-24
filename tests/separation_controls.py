"""Run from the checkout with Lean and the installed package on PATH."""

import json
from pathlib import Path
import subprocess
from proof_atlas.separation import derive
from proof_atlas.tracing import instrument


def check(source, valid=True):
    result = subprocess.run(["lean", "--stdin"], text=True, input=source, capture_output=True, timeout=90)
    assert (result.returncode == 0) == valid, result.stdout + result.stderr
    if not valid:
        assert "omega" in result.stdout, result.stdout


records = json.loads((Path(__file__).resolve().parents[1] / "examples/admissions/linked.json").read_bytes())
for text, a, b, d in [
    ("|R|A|B|\n|---|---|---|\n|X|0/5|3/4|\n|Y|0/6|4/5|", ("each", ">"), ("each", "="), None),
    ("|R|A|B|\n|---|---|---|\n|X|7/10|2/10|\n|Y|9/10|3/10|", ("each", ">"), ("common", ">"), 5),
    (records["statements"][1]["excerpt"], ("pooled", ">"), ("common", "<"), 9),
]:
    spec = dict(
        id="demo",
        separation=dict(table="t", author=dict(target=a[0], sign=a[1]), reader=dict(target=b[0], sign=b[1])),
    )
    fields, src = derive(spec, {"t": dict(excerpt=text)}, 2)
    assert (fields["separation_result"] or {}).get("distance") == d
    check(src)
    check(instrument(src, [a["lean"] for a in fields["alignment"]]))
    if d:
        check(src.replace(f"< {d} →", f"< {d+1} →"), False)
        check(src.replace(f"Nat) = {d} ∧", f"Nat) = {d+1} ∧"), False)
    else:
        check(src.replace(" ↔ ", " ↔ ¬ ", 1), False)
    print(fields["text"])
