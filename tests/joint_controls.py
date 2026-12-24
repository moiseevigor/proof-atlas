"""Small native negative controls using two distinct proofs of the same proposition."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from proof_atlas.joint_paths import verify


def check():
    with TemporaryDirectory() as tmp:
        base = Path(tmp)
        (base / "Probe.lean").write_text(
            """theorem firstProof (p : Prop) (h : p) : p := h
theorem otherProof (p : Prop) (h : p) : p := h
theorem caller (p : Prop) (h : p) : p := firstProof p h
"""
        )
        subprocess.run(["lean", "-o", "module0.olean", "Probe.lean"], cwd=base, check=True)
        for i, (name, route, error) in enumerate(
            [
                ("firstProof", "value/body/body/fn/fn", None),
                ("otherProof", "value/body/body/fn/fn", "wrong target"),
                ("firstProof", "value/body/body/arg", "wrong target"),
                ("firstProof", "value/domain/body", "unexpected port"),
            ]
        ):
            work = base / str(i)
            work.mkdir()
            (work / "module0.olean").hardlink_to(base / "module0.olean")
            nodes = [dict(name=n, module="Probe") for n in ("caller", name)]
            try:
                result = verify(
                    work,
                    "lean",
                    {"module0.olean": "Probe"},
                    nodes,
                    [dict(origin=0, target=1, route=route)],
                    [],
                )
            except subprocess.CalledProcessError as e:
                if not error or error not in e.output:
                    raise AssertionError(e.output) from e
            else:
                assert error is None and result["calls"][0]["arguments"][1]["proposition"]
        print(
            "Matched caller and rejected a different proof of the same type, a wrong argument and an impossible route"
        )


if __name__ == "__main__":
    check()
