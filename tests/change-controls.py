"""Run in the directory containing the five calibration exports from change-browser.cjs."""

import json
from pathlib import Path
import subprocess
import tempfile
from zipfile import ZipFile

from proof_atlas.project import validate

controls = {
    "left": ("fits q (51/5)", "fits q (52/5)"),
    "right": ("let q : Rat := 4/5", "let q : Rat := 81/100"),
    "excluded": ("¬ possible q", "possible q"),
    "empty": ("possible delta ↔ False", "possible delta ↔ True"),
    "precise": ("9/20 ≤ delta", "11/25 ≤ delta"),
}
for name, (original, mutation) in controls.items():
    record = json.loads(Path(name + ".json").read_bytes())
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        with ZipFile(name + ".zip") as archive:
            archive.extractall(folder)
        validate(folder, packets=True)
        s = json.loads((folder / "annotations.json").read_bytes())["statements"][0]
        assert s["change_case"] == record
        report = json.loads(
            json.loads((folder / "atlas.config.json").read_bytes())["replayEvidence"]["report"]
        )
        row = report["results"][0]
        assert row["spans"] == 3 and row["name"] == "checkedScenario"
        source = (folder / "lean/Scenario.lean").read_text()
        assert source.count(original) == 1
        check = folder / "Control.lean"
        check.write_text(source)
        subprocess.run(["lean", check.name], cwd=folder, capture_output=True, check=True)
        check.write_text(source.replace(original, mutation))
        result = subprocess.run(["lean", check.name], cwd=folder, capture_output=True, text=True)
        assert result.returncode and "error:" in result.stdout, result.stdout
        print(name, "original compiled, mutated result rejected", flush=True)
