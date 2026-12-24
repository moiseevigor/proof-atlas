"""Build the fictional reassignment as a separate annotated article."""

import argparse
import hashlib
import json
from pathlib import Path
import tempfile

from proof_atlas.manuscript import annotate


def revised(output):
    base = Path(__file__).parent
    paper = json.loads((base / "units.json").read_bytes())
    original = (base / "units.md").read_bytes()
    if hashlib.sha256(original).hexdigest() != paper["sha256"]:
        raise ValueError("Review the original register before applying the example changes")
    data = original.decode()
    register = paper["statements"][1]
    revised_rows = register["table"]["rows"]
    for row in revised_rows:
        if row[0] in (12, 16):
            old = "| " + " | ".join(map(str, row)) + " |"
            row[2] = {12: 32, 16: 31}[row[0]]
            new = "| " + " | ".join(map(str, row)) + " |"
            data = data.replace(old, new)
            register["excerpt"] = register["excerpt"].replace(old, new)
    paper.update(
        key="classroom-revised",
        name="Classroom assessments after reassignment",
        file="revised.md",
        sha256=hashlib.sha256(data.encode()).hexdigest(),
    )
    paper["statements"][3][
        "answer"
    ] = "Pupil 31. Reports 11 and 14 concern submission 101. Report 16 concerns submission 103 and pairs with each of them."
    with tempfile.TemporaryDirectory() as tmp:
        draft = Path(tmp) / paper["file"]
        draft.write_bytes(data.encode())
        plan = Path(tmp) / "revised.json"
        plan.write_text(json.dumps(paper))
        annotate(draft, plan, output, compile_sources=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    revised(parser.parse_args().output)
