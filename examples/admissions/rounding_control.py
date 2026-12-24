"""Generate a deliberately synthetic comparison, keeping only the archived record keys."""

import csv
from pathlib import Path
import sys


def generate(output):
    with Path(__file__).with_name("UCBAdmissions.csv").open(newline="") as stream:
        source = csv.DictReader(stream)
        records = list(source)
        fields = source.fieldnames
    for row in records:
        yes = 10000 if row["Gender"] == "Male" else 10001
        row["Freq"] = str(yes if row["Admit"] == "Admitted" else 20000 - yes)
    with output.open("x", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(reversed(records))


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
