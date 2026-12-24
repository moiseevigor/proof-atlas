"""Recheck generated proofs for representative boundary conditions with Lean core."""

from pathlib import Path
import tempfile
import subprocess

from proof_atlas.paired import derive
from test_paired import example

with tempfile.TemporaryDirectory() as work:
    inputs = [
        (1, 0, 0),
        (1, 1, 0),
        (2, 0, 2),
        (50, 30, 40),
        (18, 18, 18),
        (42, 17, 17),
        (2147483647, 1100000000, 1234567890),
    ]
    with Path(work, "Controls.lean").open("w") as stream:
        for i, triple in enumerate(inputs):
            _, src = derive(*example(*triple), i)
            stream.write(src + "\n")
    subprocess.run(["lean", "Controls.lean"], cwd=work, check=True)
    print(len(inputs), "boundary proofs passed")
    for key, code in [
        ("wrong digit", src.replace("get 0 2", "get 0 3")),
        ("wrong parity", src.replace("t % 2 = 0", "t % 2 = 1")),
    ]:
        assert src != code
        Path(work, "Reject.lean").write_text(code)
        run = subprocess.run(["lean", "Reject.lean"], cwd=work, text=True, capture_output=True)
        assert run.returncode != 0 and "error:" in run.stdout, run.stdout
        print("Rejected", key)
