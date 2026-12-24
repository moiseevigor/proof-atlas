"""A native control for the difference between archive checks and fresh compilation."""

from pathlib import Path
from tempfile import TemporaryDirectory
from proof_atlas import starter, project
from proof_atlas.replay import replay
from test_replay import change_literal

with TemporaryDirectory() as tmp:
    root = Path(tmp) / "altered"
    starter.init(root)
    change_literal(root)
    project.validate(root, packets=True)
    try:
        replay(root, compile_sources=True)
    except ValueError as exc:
        if "packet field payloads" not in str(exc):
            raise
        print("Control passed:", exc)
    else:
        raise AssertionError("Replayed altered expression")
