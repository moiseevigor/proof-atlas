"""Simulate widening only the upper calibration drift limit from 0.15 to 0.16."""

from hashlib import sha256
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

from proof_atlas.manuscript import annotate

HERE = Path(__file__).parent


def revise(text):
    return (
        text.replace("0.15]", "0.16]")
        .replace("[0.45,", "[0.44,")
        .replace("9/20 ≤ q", "11/25 ≤ q")
        .replace("3/20)", "4/25)")
    )


def revised_edition(output):
    with TemporaryDirectory() as tmp:
        folder = Path(tmp) / "sources"
        shutil.copytree(HERE / "modules", folder)
        article = folder / "weighing.md"
        article.write_text(revise((HERE / article.name).read_text()))
        source = folder / "Calibration.lean"
        source.write_text(revise(source.read_text()))
        plan = folder / "weighing.json"
        spec = json.loads(plan.read_bytes())
        spec["sha256"] = sha256(article.read_bytes()).hexdigest()
        (i,) = [i for i, row in enumerate(spec["statements"]) if row["id"] == "calibrationInterval"]
        row = json.loads(revise(json.dumps(spec["statements"][i], ensure_ascii=False)))
        row["formal"]["sha256"] = sha256(source.read_bytes()).hexdigest()
        spec["statements"][i] = row
        plan.write_text(json.dumps(spec, ensure_ascii=False))
        annotate(article, plan, output, compile_sources=True)


if __name__ == "__main__":
    revised_edition(Path(sys.argv[1]))
