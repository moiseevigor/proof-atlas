"""Compile edge cases and reject changes to the replacement bounds."""

from pathlib import Path
import tempfile
import subprocess

from proof_atlas.paired import derive
from test_paired import example


def check(text, expected):
    (folder / "Test.lean").write_text(text)
    result = subprocess.run(
        ["lean", "Test.lean"], cwd=folder, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    )
    if expected:
        assert result.returncode == 0, result.stdout[:600]
    else:
        assert result.returncode and "error:" in result.stdout, result.stdout[:600]


with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    inputs = [
        (1, 0, 0),
        (1, 1, 0),
        (2, 0, 2),
        (50, 30, 40),
        (18, 18, 18),
        (42, 17, 17),
        (2147483647, 1100000000, 1234567890),
        (250, 191, 104),
    ]
    sources = []
    for i, values in enumerate(inputs):
        claim, items = example(*values)
        claim["replacement_sensitivity"] = True
        _, src = derive(claim, items, i)
        sources.append(src if not i else src[src.index("theorem replacementCounts") :])
    check("\n".join(sources), True)
    print(len(inputs), "specializations checked")
    for before, after in [
        ("87 ≤ r", "86 ≤ r"),
        ("r > 0 ∨ t%2=(191+104)", "r > 1 ∨ t%2=(191+104)"),
        ("191+g ≤ 104+l+r", "191+g < 104+l+r"),
        ("↑(191-r)", "↑(191-r+1)"),
    ]:
        assert src.count(before) == 1
        check(src.replace(before, after), False)
        print("Rejected", after)
