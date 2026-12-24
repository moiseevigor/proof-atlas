"""Measure transfer from a finite tag menu to constrained laboratory schedules."""

from zipfile import ZipFile

from .study import ASSETS, require

PROTOCOL = "menu-transfer/1"


def maximum(a, b, minutes):
    # Replacing an A with an available B preserves count and frees a minute.
    y = min(b, minutes)
    x = min(a, (minutes - y) // 2)
    return x, y


def prepare(spec):
    runs = spec["runs"]
    names = [row["lab"] for row in runs]
    order = spec["previews"]
    require(names and len(set(names)) == len(names) and sorted(order) == sorted(names), "Check lab names")
    tasks, logs = [], []
    for i, row in enumerate(runs):
        lab = row["lab"]
        a, b, m, cap, t = (row[k] for k in ("a", "b", "minutes", "cap", "threshold"))
        above = row["above"]
        require(
            type(above) is bool and all(type(v) is int and v >= 0 for v in (a, b, m, cap, t)),
            "Invalid assay limits",
        )
        x, y = maximum(a, b, m)
        u, v = maximum(min(a, cap), min(b, cap), m)
        if u + v > t:
            scope = "A preview witness already exceeds the threshold, even if the full maximum is larger."
        elif cap >= max(a, b):
            scope = "All feasible pairs are visible because neither lab cap exceeds the display limit."
        else:
            scope = "The preview alone cannot exclude larger feasible runs."
        phrase = f"A run can process more than {t}" if above else f"Every run processes at most {t}"
        logs.append(dict(quote=f"{lab} · At most {a} A and {b} B. Instrument available for {m} minutes."))
        tasks.append(
            dict(
                claim=f"{lab} · {phrase} samples in total.",
                expected="supported" if (x + y > t) == above else "unsupported",
                citations=[i, len(names) + order.index(lab)],
                quantity=dict(prompt="Largest total in the preview", value=str(u + v)),
                rubric=f"{lab} · A ≤ {a}, B ≤ {b}, 2A + B ≤ {m}. Preview additionally caps each at {cap}. Preview maximum {u+v} at ({u}, {v}). Full maximum {x+y} at ({x}, {y}). Accept other attaining pairs. Require an upper bound for each, e.g. add the count caps, or bound twice the total by minutes plus the B cap. Compare to {t} with strictness. {scope} Distinguish the display limit from actual constraints.",
            )
        )
    for name in order:
        cap = runs[names.index(name)]["cap"]
        logs.append(dict(quote=f"{name} · Preview shows A up to {cap} and B up to {cap}."))
    return dict(spec, tasks=tasks, logs=logs)


def editions(files):
    def read(path):
        with ZipFile(path) as archive:
            return {k: archive.read(k) for k in archive.namelist()}

    require(files == read(ASSETS.parent / "tags.zip"), "Use the bundled tag survey")
    return {"reference": read(ASSETS / "menu.zip"), "walkthrough": files}
