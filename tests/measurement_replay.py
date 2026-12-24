"""Replay the three synthetic editions with an installed package and Lean."""

import hashlib
import json
from pathlib import Path
import shutil
import sys
import tempfile

from proof_atlas.manuscript import annotate, compare
from proof_atlas.project import pack, validate

examples = Path(__file__).resolve().parents[1] / "examples"
root = Path(sys.argv[1]).resolve()
for edition, radius, guaranteed in [("probe", "0.2", 3), ("mixed", "0.25", 1), ("revised", "0.3", 0)]:
    work = root / ("source-" + edition)
    work.mkdir()
    raw = (examples / "probe.tex").read_bytes().replace(b"$0.2", b"$" + radius.encode())
    source = work / "probe.tex"
    source.write_bytes(raw)
    plan = json.loads((examples / "measurement.json").read_bytes())
    plan["sha256"] = hashlib.sha256(raw).hexdigest()
    plan["key"] = "measurement-" + edition
    error = plan["statements"][1]
    error["excerpt"] = error["excerpt"].replace("$0.2", "$" + radius)
    path = work / "plan.json"
    path.write_text(json.dumps(plan))
    if edition != "probe":
        report = compare(root / "measurement-probe", source)
        assert [r["id"] for r in report["excerpts"] if r["status"] == "missing"] == ["error"]
        assert report["excerpts"][2]["review_paths"] == [["rise", "error"]]
    out = root / plan["key"]
    annotate(source, path, out, compile_sources=True)
    pack(out, root / (out.name + ".zip"))
    resolved = json.loads((out / "annotations.json").read_bytes())
    claim = resolved["statements"][2]
    assert sum(row[-1] == "Guaranteed" for row in claim["table"]["rows"]) == guaranteed
    print(edition, claim["proof"], (out / "read/0-2.html").read_text().count("data-trace="), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        copy = Path(tmp) / "copy"
        shutil.copytree(out, copy)
        claim["measurement"]["unit"] = "K"
        data = json.dumps(resolved).encode()
        (copy / "annotations.json").write_bytes(data)
        config = copy / "atlas.config.json"
        settings = json.loads(config.read_bytes())
        settings["pins"]["annotations"] = hashlib.sha256(data).hexdigest()
        config.write_text(json.dumps(settings))
        try:
            validate(copy, packets=True)
        except ValueError as exc:
            assert "Changed measurement derivation" in str(exc), exc
        else:
            raise AssertionError("Accepted a stale measurement result")
