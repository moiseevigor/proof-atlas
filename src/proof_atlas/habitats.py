"""Private minimum-change assessment, with a separate worked survey edition."""

from zipfile import ZipFile

from . import separation
from .study import ASSETS, require

PROTOCOL = "count-readings/1"
TRAYS = ("Upper", "Lower")


def readings(run):
    rows = run["counts"]
    require(
        len(rows) == 2 and all(len(row) == 4 and all(type(v) is int for v in row) for row in rows),
        "Expected two trays of integer counts",
    )
    table = "|Tray|X|Y|\n|---|---|---|\n" + "\n".join(
        f"|{label}|{a}/{b}|{c}/{d}|" for label, (a, b, c, d) in zip(TRAYS, rows, strict=True)
    )
    sign, other = run["sign"], run["other"]
    require(
        sign in ("<", ">") and (other == "pooled" or type(other) is int and other in (0, 1)),
        "Invalid tray comparison",
    )
    spec = dict(table="counts", author=dict(target="each", sign=sign), reader=dict(target=other, sign=sign))
    return dict(id="test", separation=spec), {"counts": dict(excerpt=table)}


def passages(runs):
    return [
        dict(quote=f"{run['lab']} · {label} tray · X {a}/{b} · Y {c}/{d}")
        for run in runs
        for label, (a, b, c, d) in zip(TRAYS, run["counts"], strict=True)
    ]


def prepare(spec):
    runs = spec["runs"]
    require(len(runs) > 0 and len({run["lab"] for run in runs}) == len(runs), "Expected distinct labs")
    tasks = []
    for i, run in enumerate(runs):
        statement, tables = readings(run)
        fields, _ = separation.derive(statement, tables, i)
        w = fields["separation_result"]
        require(w, "No single change distinguishes the readings")
        d = w["distance"]
        budget = run["budget"]
        require(type(budget) is int and budget >= 0, "Expected a nonnegative change budget")
        other = run["other"]
        scope = "after pooling the trays" if other == "pooled" else f"in the {TRAYS[other]} tray"
        relation = "higher" if run["sign"] == ">" else "lower"
        phrase = f"X has a strictly {relation} germination fraction than Y"
        claim = f'{run["lab"]} · A change of at most {budget} can separate “{phrase} in both trays” from “{phrase} {scope}”.'
        # Accept every tray attaining the minimum, even if the displayed witness uses another tray.
        _, rows = separation.parse_table(tables["counts"]["excerpt"])
        citations = set()
        pair = statement["separation"]
        for j, (_, values) in enumerate(rows):
            for col in (0, 2):
                old, cap = values[col : col + 2]
                for n in (old - d, old + d):
                    if 0 <= n <= cap:
                        result = separation.targets(separation.replace(rows, j, col, n))
                        if separation.holds(pair["author"], result) != separation.holds(
                            pair["reader"], result
                        ):
                            citations.add(2 * i + j)
        evidence = " ".join(p["quote"] for p in passages([run]))
        tasks.append(
            dict(
                claim=claim,
                expected="supported" if d <= budget else "unsupported",
                citations=sorted(citations),
                quantity=dict(prompt="Minimum absolute count change", value=str(d)),
                rubric=f"{evidence}. {fields['text']} Accept any attaining example. Require a reason smaller changes fail, the strict comparison and fixed totals, and recognition that a hypothetical change establishes neither a lab error nor the intended meaning.",
            )
        )
    return dict(spec, tasks=tasks)


def editions(files):
    def read(path):
        with ZipFile(path) as archive:
            return {name: archive.read(name) for name in archive.namelist()}

    require(files == read(ASSETS.parent / "order.zip"), "Use the bundled order survey")
    return {"reference": files, "walkthrough": read(ASSETS / "habitats.zip")}
