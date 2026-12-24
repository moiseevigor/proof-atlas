"""Exercise the two-addition lower bound and deliberately corrupt a plan."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from proof_atlas import design, measurements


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

        plan = guide["measurement"]["plan"]
        choices = guide["grid"]["plan"]["axes"][-1]["choices"]
        choices[3]["lean"] = "fun _ => 0"
        choices[5]["lean"] = "fun i => if i = 3 then 3 else if i = 6 then -3 else 0"
        plan.update(observed=[[0, 0], [1, 0]], differences=[[3, 0, 3], [6, 0, -3]], early_ceiling=-1)
        record = dict(plan=plan, digest="test", source=measurements.source(guide, plan, "Samples")[0])

        def generate(labels):
            request = dict(measurement="test", labels=labels, offset=2, error=1)
            result = design.resolve(record, request)
            print(labels, result)
            return design.proof(record, request, result)[0]

        script = generate([0])
        run(script, True)
        run(generate([0, 1]), True)
        run(generate([0, 3]), True)
        run(generate([0, 3, 6]), True)
        run(script.replace("if i = 0 then (-1)", "if i = 0 then (-2)"), False)
        run(script.replace("¬ possible [0, 3, 6]", "¬ possible [0, 3]"), False)
        run(script.replace("possible (i :: [0])", "possible (i :: [0, 3])"), False)
        print("Rejected false witness, insufficient extension and false lower bound")


if __name__ == "__main__":
    check()
