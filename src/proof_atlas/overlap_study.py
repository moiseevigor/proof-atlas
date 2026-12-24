"""Private assessment of transfer from pond surveys to panel testing."""

from zipfile import ZipFile

from .study import ASSETS, require

PROTOCOL = "survey-overlap/1"


def prepare(spec):
    runs = spec["runs"]
    names = [row["farm"] for row in runs]
    register = spec["register"]
    require(
        names and len(set(names)) == len(names) and sorted(names) == sorted(register), "Check farm register"
    )
    logs, tasks = [], []
    for i, row in enumerate(runs):
        n, a, b, r, g, l = (row[k] for k in "nabrgl")
        require(
            n > 0 and all(type(v) is int and 0 <= v <= n for v in (n, a, b, r, g, l)), "Invalid panel counts"
        )
        # At minimum replacement all excess passes must be on just one unmatched side.
        p = min(a - l, b - g)
        x, y = a - l - p, b - g - p
        low, high = x + y, n - l - g
        z = high - low - p
        require(min(p, z) >= 0, "No replacement count admits the pair")
        farm = names[i]
        logs.append(dict(quote=f"{farm} · {n} panels per test. {a} passed first time and {b} second time."))
        tasks.append(
            dict(
                claim=f"{farm} · The register and test totals allow {g} gains together with {l} losses.",
                expected="supported" if low <= r <= high else "unsupported",
                citations=[i, len(names) + register.index(farm)],
                quantity=dict(prompt="Minimum replacements for this pair", value=str(low)),
                rubric=f"{farm} · {n} tested each time, {a} then {b} passed. At the minimum, {p} pass twice, {z} fail twice, {g} gain and {l} lose. Removed and added panels contribute {x} and {y} passes. Require the unmatched difference of {low} as a lower bound and a compatible history. The register gives {r}. Feasible range {low} to {high}, since at least {g+l} must be matched. Require a reason for the verdict and distinguish possibility from actual changes.",
            )
        )
    for name in register:
        logs.append(dict(quote=f"{name} · Register lists {runs[names.index(name)]['r']} replacements."))
    return dict(spec, tasks=tasks, logs=logs)


def editions(files, index):
    with ZipFile(ASSETS.parent / "overlap.zip") as archive:
        require(files == {k: archive.read(k) for k in archive.namelist()}, "Use the bundled overlap survey")
    require(index.count(b"<html ") == 1, "Missing reader root")
    return {
        mode: {
            **files,
            "index.html": index.replace(b"<html ", f'<html data-overlap-study="{mode}" '.encode()),
        }
        for mode in ("reference", "walkthrough")
    }
