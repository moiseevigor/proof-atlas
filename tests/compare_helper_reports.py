"""Compare a --scan-helpers report, an --explain-helpers report and optional prior input replay."""

from collections import Counter
import json
from pathlib import Path
import sys


def read(path):
    return json.loads(Path(path).read_bytes())


def compare(scan, current, previous=None):
    assert current["manifest_sha256"] == scan["manifest_sha256"]
    assert current["helper_scanner_sha256"] == scan["helper_scanner_sha256"]
    rows = current["results"]
    for row, prior in zip(rows, scan["results"], strict=True):
        assert all(row[k] == v for k, v in prior.items())
    if previous:
        assert current["manifest_sha256"] == previous["manifest_sha256"]
        for row, prior in zip(rows, previous["results"], strict=True):
            assert row["inputs"] == prior["inputs"]
    groups = Counter()
    located = set()
    for row in rows:
        for hit, detail in zip(row["helpers"], row["helper_details"], strict=True):
            if detail.get("outside_scan"):
                assert detail["source"] is None
                groups["outside"] += 1
            elif detail["internal"]:
                groups["internal"] += 1
            elif detail["source"]:
                groups["located"] += 1
                located.add(hit["name"])
                if hit["name"].startswith("_private."):
                    groups["private_located"] += 1
            else:
                groups["other"] += 1
    print(dict(groups), len(located), "distinct non-internal names located")


if __name__ == "__main__":
    compare(*(read(path) for path in sys.argv[1:]))
