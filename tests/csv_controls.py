"""Reject a changed log even if the derived fit checks would still pass."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from proof_atlas import design, recorded_run, run_archive


def check():
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        with ZipFile(Path(design.__file__).with_name("logged.zip")) as archive:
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
        script = guide["recorded"]["source"]
        run(script, True)
        for old, new in [
            ("2,203,2,0", "2,204,2,0"),
            ("1,204,2,0", "0,204,2,0"),
            ("1,204,2,0", "1,204,2,1"),
            ("label,reading,offset_limit,error_limit", "label,reading,error_limit,offset_limit"),
        ]:
            raw = json.dumps(guide["recorded"]["csv"])
            assert raw.count(old) == 1 and script.count(raw) == 1
            run(script.replace(raw, raw.replace(old, new)), False)
        for old, new in [
            ("valid 1 [[4]]", "valid 2 [[4]]"),
            ("[[4]]", "[[2]]"),
            ("0 (0 : Int) 2 residualsA", "0 (1 : Int) 2 residualsA"),
        ]:
            assert old in script
            run(script.replace(old, new), False)

        for old, new in [
            ("[(2, 0, 0), (3, 0, 0)", "[(2, 0, 0), (2, 0, 0)"),
            ("(4, -1, -1)", "(4, -1, 0)"),
            ("windowsA.filter (fun w => keep w.1)", "windowsA.filter (fun w => true)"),
            ("bounds.1 ≤ bounds.2", "bounds.1 < bounds.2"),
        ]:
            assert old in script
            run(script.replace(old, new), False)

        def extended(text):
            request = run_archive.parse(record, text)
            result = recorded_run.resolve(record, request)
            return design.report_source(
                *run_archive.proof(record, request, result, text, run_archive.omissions(record, request))
            )

        ties = extended(run_archive.HEADER + "\n0,204,2,0\n0,205,2,0\n")
        run(ties, True)
        assert "[[3], [2]]" in ties
        run(ties.replace("[[3], [2]]", "[[3]]"), False)
        run(extended(run_archive.HEADER + "\n" + "".join(f"0,{204+i},32,0\n" for i in range(32))), True)
        text = run_archive.HEADER + "\n" + "0,-1,2,1\n" * 32
        run(extended(text), True)
        print(
            "Rejected four CSV, four window and four sensitivity mutations. Checked 32 tied options and 32 repeated signed values"
        )


if __name__ == "__main__":
    check()
