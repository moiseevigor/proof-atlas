"""Replay the SE(2) declarations recovered by the generic domain comparison."""

from contextlib import ExitStack
import json
from pathlib import Path
import sys
import tempfile
from zipfile import ZipFile

from replay_inputs import replay


def audit(project, archives):
    terms = json.loads((project / "atlas.json").read_bytes())
    # Interrupted prefixes of the pinned SE(2) snapshot with complete generic matches.
    indices = [
        114,
        119,
        120,
        139,
        334,
        520,
        629,
        638,
        639,
        683,
        709,
        740,
        1144,
        1168,
        1458,
        1460,
        1463,
        1470,
        1483,
        1741,
    ]
    # Four additional declarations return quantified results without local lambdas.
    indices.extend([1076, 1077, 1203, 1472])
    with ExitStack() as stack:
        files = [
            stack.enter_context(ZipFile(archives / f))
            for f in ["se2-article-bridges.zip", "se2-cusp-certificate-objects.zip"]
        ]
        folder = Path(stack.enter_context(tempfile.TemporaryDirectory()))
        for i in indices:
            name = terms[i]["module"]
            if not all(part.isidentifier() for part in name.split(".")):
                raise ValueError("Invalid compiled module name")
            key = "compiled/" + name.split(".")[-1] + ".olean"
            (folder / (name + ".olean")).write_bytes(next(f.read(key) for f in files if key in f.namelist()))
        replay(project, folder, indices)


if __name__ == "__main__":
    audit(Path(sys.argv[1]), Path(sys.argv[2]))
