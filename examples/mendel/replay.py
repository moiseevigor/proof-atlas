"""Audit the pinned translation, recompute the arithmetic, then recompile both theorems."""

import hashlib
import json
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

from proof_atlas import starter
from proof_atlas.lean import compile_theorem

HERE = Path(__file__).parent
PACKAGE = Path(starter.__file__).parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_source(paper, pdf):
    require(hashlib.sha256(pdf.read_bytes()).hexdigest() == paper["source"]["sha256"], "PDF edition mismatch")
    raw = subprocess.check_output(["pdftotext", "-raw", "-f", "4", "-l", "5", pdf, "-"], text=True)
    # Inspect the numerals in the first sentence group of each numbered experiment.
    ordinals = ["First", "Second", "Third", "Fourth", "Fifth", "Sixth", "Seventh"]
    entries = paper["statements"][0]["table"]["rows"]
    require(len(entries) == 7, "Expected seven experiments")
    for i, (ordinal, entry) in enumerate(zip(ordinals, entries, strict=True)):
        section = raw.split(ordinal + " experiment:", 1)[1]
        numbers = [int(n) for n in re.findall(r"\b\d+\b", section[:310])]
        offset = 1 if i < 2 else 0
        total, d, r = numbers[offset : offset + 3]
        require(entry[1:] == [d, r, total], f"Transcription mismatch in experiment {i+1}")
    require("2.98:1" in raw.split("Seventh experiment:", 1)[1][:950], "Missing summary")
    print("Matched the pinned PDF, 21 numerals and the printed summary on pp. 410–411.")


def arithmetic(rows, records):
    gaps = [t - d - r for _, d, r, t in rows]
    require(gaps == [0, 0, 0, 0, 0, 10, 0], "Changed discrepancy")
    d = sum(row[1] for row in rows)
    r = sum(row[2] for row in rows)
    source = records["pool"]["source"]
    for column, total in ((1, d), (2, r)):
        expression = " + ".join(str(row[column]) for row in rows)
        require(f"{expression} = ({total} : Nat)" in source, "Column differs from Lean sum")
    require(
        f"{rows[5][1]} + {rows[5][2]} + {gaps[5]} = ({rows[5][3]} : Nat)" in source,
        "Discrepancy differs from Lean source",
    )

    def hundredths(x):
        return int(100 * x + Fraction(1, 2))

    pooled = Fraction(d, r)
    mean = sum(Fraction(a, b) for _, a, b, _ in rows) / len(rows)
    require(pooled != mean and hundredths(mean) == hundredths(pooled) == 298, "Averaging check failed")
    gap = gaps[5]
    scenarios = [hundredths(Fraction(d + i, r + gap - i)) for i in range(gap + 1)]
    require(scenarios == [298] * 9 + [299] * 2, "Unexpected sensitivity")
    require(597 * (r + gap) - 200 * d == 7140, "Changed rounding cutoff")
    print(f"Pool {d}/{r} = {float(pooled):.8f}, mean {float(mean):.8f}, hundredths by allocation {scenarios}")


def replay(pdf, output):
    paper = json.loads((PACKAGE / "mendel.json").read_text())
    records = json.loads((PACKAGE / "mendel-proofs.json").read_text())
    verify_source(paper, pdf)
    arithmetic(paper["statements"][0]["table"]["rows"], records)
    compiled = {}
    for key, record in records.items():
        statement = next(s for s in paper["statements"] if s["id"] == key)
        fresh = compile_theorem(
            HERE / (record["module"] + ".lean"),
            record["packet"]["name"],
            record["dep"],
            spans=[a["lean"] for a in statement["alignment"]],
        )
        for field in fresh:
            if field != "olean_sha":
                require(fresh[field] == record[field], f"{key} changed in {field}")
        compiled[key] = fresh
        print(key, "matches packaged packet, route and source. Axioms", fresh["axioms"])
    starter.build(paper, output, formal=compiled)


if __name__ == "__main__":
    replay(Path(sys.argv[1]), Path(sys.argv[2]))
