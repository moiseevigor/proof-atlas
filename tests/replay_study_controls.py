"""Reproduce the two reports and test the distinctions in the private scoring key."""

import gzip
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from proof_atlas import starter, study
from proof_atlas.replay import replay, sha


def alter(root, field):
    index = root / "atlas.json"
    terms = json.loads(index.read_bytes())
    ledger = root / "axioms.json"
    axioms = json.loads(ledger.read_bytes())
    if field == "source":
        path = root / "terms/0.gz"
        packet = json.loads(gzip.decompress(path.read_bytes()))
        for graph in (packet, packet["trace"]["packet"]):
            assert "tenths" in graph["lean"]
            graph["lean"] = graph["lean"].replace("tenths", "hundredths")
        raw = json.dumps(packet).encode()
        path.write_bytes(gzip.compress(raw, mtime=0))
        terms[0]["sha"] = sha(raw)
        index.write_text(json.dumps(terms))
        axioms["index"] = sha(index.read_bytes())
    else:
        axioms["axioms"]["warming"] = []
    ledger.write_text(json.dumps(axioms))
    config = root / "atlas.config.json"
    settings = json.loads(config.read_bytes())
    settings["pins"]["axioms"] = sha(ledger.read_bytes())
    config.write_text(json.dumps(settings))


with TemporaryDirectory() as tmp:
    work = Path(tmp)
    root = work / "article"
    starter.init(root, example="replay")
    plan = study.read_plan("replay")
    source = root / "lean/Temperature.lean"
    shutil.copyfile(source, work / source.name)
    subprocess.run(["lean", "-o", "Temperature.olean", source.name], cwd=work, check=True)
    assert replay(root, objects=[work]) == plan["reports"][0]
    assert replay(root, compile_sources=True) == plan["reports"][1]
    for field, reason in [("source", "displayed source differs"), ("axioms", "axiom report differs")]:
        variant = work / field
        shutil.copytree(root, variant)
        alter(variant, field)
        result = replay(variant, objects=[work])
        assert result["manifest_sha256"] != plan["reports"][0]["manifest_sha256"]
        edition_error = "Changed packet edition" if field == "source" else "metadata"
        for check, expected in (
            (lambda: study.prepare(variant, plan, "scope"), edition_error),
            (lambda: replay(variant, compile_sources=True), reason),
        ):
            try:
                check()
            except ValueError as exc:
                assert expected in str(exc), exc
                print(field, exc)
            else:
                raise AssertionError("Unexpected acceptance")
    with (work / source.name).open("a") as out:
        out.write(
            """
theorem transfer (before after : Int)
    (first : before ≤ 201) (second : 205 ≤ after) : before < after :=
  warming before after (Int.le_trans first (by decide)) (Int.le_trans (by decide) second)
#print axioms transfer
"""
        )
    subprocess.run(["lean", source.name], cwd=work, check=True)
