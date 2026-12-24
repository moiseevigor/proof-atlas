"""Check source editions and regenerate the cosmology example from archived summaries."""

from pathlib import Path
import gzip
import hashlib
import json
import re
import subprocess
import sys
import tempfile

from proof_atlas import bounds, starter


def verify_sources(spec, files):
    for row, pdf in zip(spec["inputs"], files, strict=True):
        source = row["source"]
        if hashlib.sha256(pdf.read_bytes()).hexdigest() != source["sha256"]:
            raise ValueError(f"{pdf}: wrong edition")
        page = str(source["page"])
        text = subprocess.check_output(["pdftotext", "-layout", "-f", page, "-l", page, pdf, "-"], text=True)
        pair = re.escape(row["center"]) + r"\s*±\s*" + re.escape(row["radius"])
        if len(re.findall(r"H0\s*=\s*\(?" + pair + r"\)?\s*km\s*s−1\s*Mpc−1", text)) != 1:
            raise ValueError(f"{pdf}: reported Hubble summary not uniquely located")
        print(row["label"], row["center"], "±", row["radius"], "matched", source["url"])


def load(folder, index):
    return json.loads(gzip.decompress((folder / f"terms/{index}.gz").read_bytes()))


def replay(files, output, example="expansion"):
    if example not in ("expansion", "precision", "digits", "nearest"):
        raise ValueError("Choose expansion, precision, digits or nearest")
    path = (
        Path(__file__).with_name(example + ".json")
        if example != "expansion"
        else Path(bounds.__file__).with_name("expansion.json")
    )
    spec = json.loads(path.read_text())
    verify_sources(spec, files)
    bounds.edition(spec, output)
    with tempfile.TemporaryDirectory() as tmp:
        reference = Path(tmp) / "archived"
        starter.init(reference, example=example)
        terms = json.loads((reference / "atlas.json").read_bytes())
        for index, term in enumerate(terms):
            if load(reference, index) != load(output, index):
                raise ValueError(f"Different packet for comparison {index}")
            print(term["name"], "original and instrumented packets matched")


if __name__ == "__main__":
    replay([Path(s) for s in sys.argv[1:3]], Path(sys.argv[3]), *sys.argv[4:])
