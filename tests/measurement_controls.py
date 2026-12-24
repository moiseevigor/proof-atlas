"""Compile a second comparison and reject false observations, support and precision."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from proof_atlas import measurements


def check():
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        with ZipFile(Path(measurements.__file__).with_name("models.zip")) as archive:
            guide = json.loads(json.loads(archive.read("atlas.config.json"))["replayEvidence"]["guide"])
            (folder / "Samples.lean").write_bytes(archive.read("lean/Samples.lean"))
        env = dict(os.environ, LEAN_PATH=tmp)
        subprocess.run(["lean", "-o", "Samples.olean", "Samples.lean"], check=True, env=env, cwd=tmp)

        def run(script, valid):
            (folder / "Check.lean").write_text(script)
            result = subprocess.run(["lean", "Check.lean"], cwd=tmp, env=env, capture_output=True, text=True)
            assert (result.returncode == 0) == valid, result.stdout
            if not valid:
                assert "error:" in result.stdout

        plan = guide["measurement"]["plan"]
        choices = guide["grid"]["plan"]["axes"][-1]["choices"]
        choices[3]["lean"] = "fun _ => -1"
        choices[5]["lean"] = "fun i => if i = 3 then 3 else if i = 6 then -3 else -1"
        plan.update(observed=[[0, -1]], differences=[[3, -1, 3], [6, -1, -3]], early_ceiling=-2)

        def build():
            return measurements.source(guide, plan, "Samples")[0]

        script = build()
        run(script, True)
        run(script.replace("2 * e < 4", "2 * e ≤ 4"), False)
        run(script.replace("modelA 0 = (-1)", "modelA 0 = (0)"), False)
        run(script.replace("6 ≤ 4*e", "6 ≤ 2*e"), False)
        run(script.replace("4 ≤ 2*c + 2*e", "4 ≤ 2*c + e"), False)
        plan["differences"].pop()
        run(build(), False)
        print("Checked two separating labels, rejected five mutations")


if __name__ == "__main__":
    check()
