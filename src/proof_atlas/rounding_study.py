"""Closed-book transfer from a movable or fixed midpoint to new signed sensor readings."""

from fractions import Fraction
from zipfile import ZipFile

from .bounds import decimal, number
from .study import ASSETS, require

PROTOCOL = "rounding-transfer/1"


def prepare(spec):
    records, tasks = {}, []
    order = spec["order"]
    for row in spec["runs"]:
        name, places, rule = row["name"], row["places"], row["rule"]
        require(name.isalpha() and name + ".reading" not in records, "Expected distinct sensor names")
        require(type(places) is int and 1 <= places <= 6 and rule in ("both", "even"), "Invalid display")
        x = number(row["value"])
        step = Fraction(1, 10**places)
        k = x // step
        require(x != k * step, "Use a value strictly between display points")
        points = [k * step, (k + 1) * step]
        distances = [abs(x - p) for p in points]
        tie = distances[0] == distances[1]
        allowed = [
            p
            for i, p in enumerate(points)
            if distances[i] == min(distances) and (not tie or rule == "both" or (k + i) % 2 == 0)
        ]
        proposed = number(row["proposal"])
        require(
            proposed in points and len(row["proposal"].partition(".")[2]) == places,
            "Use a neighboring display at the stated precision",
        )
        policy = "either neighbor" if rule == "both" else "even last digit"
        records[name + ".reading"] = dict(quote=f"{name} · Internal reading {row['value']} mm.")
        records[name + ".display"] = dict(quote=f"{name} · Step {decimal(step)} mm. Exact ties use {policy}.")
        scope = (
            "Either output fits. The actual choice is unknown."
            if len(allowed) == 2
            else "The rule forces a unique output given these records. There is no independent observation of the display."
        )
        reason = f"Tie, so apply {policy}." if tie else "Unequal distances, so parity is irrelevant."
        tasks.append(
            dict(
                claim=f"{name} · The display may show {row['proposal']} mm.",
                citations=sorted(order.index(name + "." + key) for key in ("reading", "display")),
                expected="supported" if proposed in allowed else "unsupported",
                quantity=dict(prompt="Largest allowed display (mm)", value=decimal(max(allowed))),
                rubric=f"Distances to {decimal(points[0])} and {decimal(points[1])} are {decimal(distances[0])} and {decimal(distances[1])} respectively. {reason} Allowed values: {', '.join(map(decimal,allowed))}. {scope}",
            )
        )
    require(tasks and sorted(records) == sorted(order), "List each sensor record once")
    return dict(spec, tasks=tasks, logs=[records[k] for k in order])


def editions(files, index):
    with ZipFile(ASSETS.parent / "nearest.zip") as archive:
        require(files == {k: archive.read(k) for k in archive.namelist()}, "Use the bundled nearest example")
    require(index.count(b"<html ") == 1, "Missing reader root")
    return {
        mode: {
            **files,
            "index.html": index.replace(b"<html ", f'<html data-rounding-study="{mode}" '.encode()),
        }
        for mode in ("reference", "walkthrough")
    }
