"""Test classification across a nested Lean package with an unindexed dependency."""

import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from proof_atlas.roles import classify_library

with TemporaryDirectory() as tmp:
    work = Path(tmp)
    package = work / "indexed/Example"
    package.mkdir(parents=True)
    (package / "Base.lean").write_text(
        "namespace Example\ndef Allowed (n : Nat) : Prop := n = 2\nend Example\n"
    )
    (package / "Proof.lean").write_text(
        """import Example.Base
namespace Example
theorem checkInput (n : Nat) (h : Allowed n) : n = 2 := h
end Example
"""
    )
    for module in ("Base", "Proof"):
        subprocess.run(
            ["lean", "-o", f"Example/{module}.olean", f"Example/{module}.lean"],
            cwd=package.parent,
            check=True,
            env={**os.environ, "LEAN_PATH": "."},
        )
    dep = work / "deps/Example"
    dep.mkdir(parents=True)
    (package / "Base.olean").rename(dep / "Base.olean")
    (dep / "Proof.olean").write_bytes(b"must not replace indexed module")
    term = dict(module="Example.Proof", name="Example.checkInput")
    (rows,) = classify_library(work, [term], "lean", [dep.parent])
    assert [row["proposition"] for row in rows] == [False, True]
    print(rows)
    try:
        classify_library(work, [term | {"module": "Example.Base"}, term], "lean", [dep.parent])
    except subprocess.CalledProcessError as error:
        assert "wrong owner" in error.output, error.output
        print("Wrong owner rejected")
    else:
        raise AssertionError("Wrong owner accepted")
