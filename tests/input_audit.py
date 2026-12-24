"""Read-only input audit across one or more local Atlas editions."""

from collections import Counter
import json
from pathlib import Path
import sys
import subprocess
from proof_atlas import READER
from proof_atlas.inputs import input_report
from proof_atlas.project import verify_packet


def audit(root, pipe):
    terms = json.loads((root / "atlas.json").read_bytes())
    totals = Counter()
    for i, term in enumerate(terms):
        packet = verify_packet(root / f"terms/{i}.gz", term, terms)
        report = input_report(packet)
        rows = report["inputs"]
        print(
            json.dumps(
                dict(
                    file=str(root / f"terms/{i}.gz"), expected=rows, result=report["result"], sha=term["sha"]
                )
            ),
            file=pipe,
        )
        for row in rows:
            n = row["references"]
            if n == 0:
                print("No reference", i, term["name"], row["name"], flush=True)
            totals["unpaired" if n is None else "referenced" if n else "zero"] += 1
    print(root, len(terms), dict(totals), flush=True)


if __name__ == "__main__":
    script = Path(__file__).with_name("input-parity.mjs")
    with subprocess.Popen(["node", script, READER], stdin=subprocess.PIPE, text=True) as process:
        with process.stdin as pipe:
            for directory in sys.argv[1:]:
                audit(Path(directory), pipe)
        if process.wait():
            raise SystemExit("Reader input comparison failed")
