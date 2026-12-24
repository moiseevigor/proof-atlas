"""Rebuild the six public theorem packets with Lean 4.33.1 on PATH."""
import gzip
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from proof_atlas.lean import compile_module

root = Path(__file__).parent
examples = (
    ("Collatz", "powersReachOne", "Nat.pow_succ"),
    ("Cubes", "fortyTwo", "Eq.refl"),
    ("Twins", "middleOfTwins", "Nat.mod_mod_of_dvd"),
    ("OddTurn", "oddTurn", "And.intro"),
    ("Perturbation", "cubeChange", "Eq.refl"),
    ("FalseConverse", "compositeEndpoint", "And.intro"),
)

with TemporaryDirectory() as work:
    for module, theorem, dependency in examples:
        record = compile_module(
            root / (module + ".lean"), {theorem: (dependency, ())},
            imports=Path(work), save_object=module == "Collatz",
        )[theorem]
        if "sorryAx" in record["axioms"]:
            raise ValueError(theorem)
        print(theorem, record["axioms"], record["path"])
        (root / (module + ".json.gz")).write_bytes(gzip.compress(json.dumps(record).encode(), mtime=0))
