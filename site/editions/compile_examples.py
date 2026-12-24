"""Rebuild the three public theorem packets with Lean 4.33.1 on PATH."""
import gzip
import json
from pathlib import Path
from proof_atlas.lean import compile_theorem

root = Path(__file__).parent
for module, theorem, dependency in (
    ("Collatz", "powersReachOne", "Nat.pow_succ"),
    ("Cubes", "fortyTwo", "Eq.refl"),
    ("Twins", "middleOfTwins", "Nat.mod_mod_of_dvd"),
):
    record = compile_theorem(root / (module + ".lean"), theorem, dependency)
    if "sorryAx" in record["axioms"]:
        raise ValueError(theorem)
    print(theorem, record["axioms"], record["path"])
    (root / (module + ".json.gz")).write_bytes(gzip.compress(json.dumps(record).encode(), mtime=0))
