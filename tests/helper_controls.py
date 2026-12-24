"""Run with the installed wheel and Lean 4.33.1 on PATH."""

from pathlib import Path
import tempfile
import subprocess
import shutil

from proof_atlas import helpers
from proof_atlas.lean import compile_theorem

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    path = work / "HelperCases.lean"
    shutil.copyfile(Path(__file__).with_name(path.name), path)
    subprocess.run(["lean", "-o", "HelperCases.olean", path.name], cwd=work, check=True)
    catalog = {}
    helpers.scan(work, {"HelperCases": "HelperCases.olean"}, "lean", catalog)
    for theorem, dep, kind in [
        ("hiddenReading", "stableReading", "axiom"),
        ("selectedReading", "hiddenReading", "theorem"),
    ]:
        packet = compile_theorem(path, theorem, dep)["packet"]
        rows = helpers.matches(packet, catalog, {theorem})
        assert rows == [
            dict(
                name="instrumentStable", route="type", candidates=[dict(module="HelperCases", kind="axiom")]
            ),
            dict(name=dep, route="value", candidates=[dict(module="HelperCases", kind=kind)]),
        ], rows
        print(theorem, "matched", dep, kind, "and excluded unrelatedReading")
