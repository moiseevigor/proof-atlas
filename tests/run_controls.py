"""Check repeated readings and reject altered interval, threshold and conflict claims."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from proof_atlas import design, recorded_run


def check():
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        with ZipFile(Path(design.__file__).with_name("models.zip")) as archive:
            guide = json.loads(json.loads(archive.read("atlas.config.json"))["replayEvidence"]["guide"])
            (folder / "Samples.lean").write_bytes(archive.read("lean/Samples.lean"))
        env = dict(os.environ, LEAN_PATH=tmp)
        subprocess.run(["lean", "-o", "Samples.olean", "Samples.lean"], cwd=folder, env=env, check=True)

        def run(script, valid):
            (folder / "Check.lean").write_text(script)
            proc = subprocess.run(["lean", "Check.lean"], cwd=folder, env=env, capture_output=True, text=True)
            assert (proc.returncode == 0) == valid, proc.stdout
            if not valid:
                assert "error:" in proc.stdout

        record = guide["measurement"]

        def generate(rows, error=0):
            request = dict(measurement=record["digest"], readings=rows, offset=2, error=error)
            fit = recorded_run.resolve(record, request)
            return design.report_source(*recorded_run.proof(record, request, fit))

        run(generate([[0, 204]] * 31 + [[2, 203]]), True)
        pair = generate([[0, 204], [2, 203]])
        run(pair, True)
        run(pair.replace("runData u r) ↔ 1 ≤ r", "runData u r) ↔ 2 ≤ r"), False)
        run(pair.replace("[(2, 203), (0, 204)]", "[(2, 203)]"), False)
        run(pair.replace("[(2, 203), (0, 204)]", "[(2, 203), (0, 205)]"), False)
        both = generate([[0, 204], [2, 203]], 1)
        run(both, True)
        run(both.replace("(-1 : Int) ≤ u ∧ u ≤ (0)", "(-1 : Int) ≤ u ∧ u ≤ (1)"), False)
        print("Checked repeated readings and rejected four altered claims")


if __name__ == "__main__":
    check()
