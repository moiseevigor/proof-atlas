"""Recompile the synthetic temperature example using Lean 4.33.1."""

import json
from pathlib import Path
import sys

from proof_atlas import starter
from proof_atlas.lean import compile_theorem


def generate(output):
    package = Path(starter.__file__).parent
    paper = json.loads((package / "temperature.json").read_text())
    record = compile_theorem(
        Path(__file__).with_name("Temperature.lean"),
        "warming",
        "Int.lt_of_lt_of_le",
        spans=[a["lean"] for a in paper["statements"][1]["alignment"]],
    )
    shipped = json.loads((package / "warming.json").read_text())["rise"]
    if any(record[k] != shipped[k] for k in record if k != "olean_sha"):
        raise ValueError("Re-export differs from the packaged proof or source")
    starter.build(paper, output, formal={"rise": record})


if __name__ == "__main__":
    generate(sys.argv[1])
