"""Produce two controlled editions with the same manuscript and different imported cutoffs."""

from hashlib import sha256
from pathlib import Path
import json
import shutil
import sys
from tempfile import TemporaryDirectory

from proof_atlas.manuscript import annotate

HERE = Path(__file__).parent


def generate(output):
    output.mkdir()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        spec = json.loads((HERE / "plan.json").read_bytes())
        for name in ("sensors.md", "Pair.lean"):
            shutil.copyfile(HERE / name, folder / name)
        for floor in (5, 6):
            source = f"def sensorFloor : Nat := {floor}\ndef accepted (x : Nat) : Prop := sensorFloor ≤ x\n"
            (folder / "Sensor.lean").write_text(source)
            spec["lean_support"] = {"Sensor": sha256(source.encode()).hexdigest()}
            (folder / "plan.json").write_text(json.dumps(spec))
            annotate(folder / "sensors.md", folder / "plan.json", output / str(floor), compile_sources=True)


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
