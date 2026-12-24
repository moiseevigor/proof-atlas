"""Recompile each stability model and check the packaged edition against its sources."""

from pathlib import Path
import hashlib
import json
import sys
from proof_atlas.manuscript import annotate, compare
from proof_atlas.project import pack

examples = Path(__file__).resolve().parents[1] / "examples"
root = Path(sys.argv[1])
for edition, limit, minimum in [("probe", "0.1", "0.5"), ("offset", "0", "0.6"), ("loose", "0.8", "0")]:
    work = root / ("source-drift-" + edition)
    work.mkdir(parents=True)
    raw = (examples / "drift.tex").read_bytes().replace(b"$0.1", b"$" + limit.encode())
    source = work / "drift.tex"
    source.write_bytes(raw)
    plan = json.loads((examples / "drift.json").read_bytes())
    plan["key"] = "drift-" + edition
    plan["sha256"] = hashlib.sha256(raw).hexdigest()
    drift = plan["statements"][2]
    drift["excerpt"] = drift["excerpt"].replace("$0.1", "$" + limit)
    path = work / "drift.json"
    path.write_text(json.dumps(plan))
    out = root / plan["key"]
    if edition != "probe":
        report = compare(root / "drift-probe", source)
        assert report["excerpts"][3]["review_paths"] == [["rise", "drift"]]
    annotate(source, path, out, compile_sources=True)
    archive = root / (out.name + ".zip")
    pack(out, archive)
    if edition == "probe" and (root / "installed").exists():
        pack(root / "installed", root / "installed.zip")
        assert archive.read_bytes() == (root / "installed.zip").read_bytes()
    claim = json.loads((out / "annotations.json").read_bytes())["statements"][3]
    assert f"minimum change is {minimum} °C" in claim["proof"]
    print(edition, claim["proof"], (out / "read/0-3.html").read_text().count("data-trace="), flush=True)
