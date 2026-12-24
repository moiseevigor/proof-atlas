"""Transfer from offset intersections to timed joint observations."""

from zipfile import ZipFile

from .study import ASSETS, require

PROTOCOL = "windows-transfer/1"
SOURCES = ("detector", "red", "blue")


def prepare(spec):
    runs = spec["runs"]
    order = spec["order"]
    stations = [r["station"] for r in runs]
    require(
        stations
        and all(isinstance(s, str) and s.isalpha() for s in stations)
        and len(set(stations)) == len(stations),
        "Use distinct station names",
    )
    expected = [f"{s}.{k}" for s in stations for k in SOURCES]
    require(sorted(order) == sorted(expected), "Specify each record once")
    tasks, records = [], {}
    for run in runs:
        station, duration = run["station"], run["duration"]
        require(type(duration) is int and duration > 0, "Use a positive whole duration")
        start = run["start"]
        require(type(start) is int and start >= 0, "Use a whole start minute")
        for key in SOURCES:
            a, b = run[key]
            require(type(a) is int and type(b) is int and 0 <= a < b, "Invalid opening interval")
            label = "Detector" if key == "detector" else key.capitalize() + " signal"
            records[f"{station}.{key}"] = dict(quote=f"{station} · {label} from minute {a} to {b}.")
        latest = max(run[k][0] for k in SOURCES)
        earliest = min(run[k][1] for k in SOURCES)
        active = [k for k in SOURCES if run[k][0] == latest or run[k][1] == earliest]
        require(
            len(active) == 2
            and sum(run[k][0] == latest for k in SOURCES) == 1
            and sum(run[k][1] == earliest for k in SOURCES) == 1,
            "Need two unique limiting records",
        )
        last = earliest - duration
        count = max(0, last - latest + 1)
        reason = (
            f"Every whole start from {latest} to {last} works, including both endpoints."
            if count
            else f"Even the first possible start ends at {latest+duration}, after {earliest}."
        )
        tasks.append(
            dict(
                claim=f"{station} · A single {duration}-minute exposure starting at minute {start} can capture both signals.",
                citations=sorted(order.index(f"{station}.{k}") for k in active),
                expected="supported" if latest <= start <= last else "unsupported",
                quantity=dict(prompt="Number of possible start minutes", value=str(count)),
                rubric=f"{station} · Latest opening {latest} and earliest closing {earliest}. Require start ≥ {latest} and start + {duration} ≤ {earliest}. {reason} Count {count}. Check the proposed span {start} to {start+duration} against both bounds. Require one shared exposure and inclusive endpoint reasoning. The records give constraints only. They do not report an actual observation.",
            )
        )
    return dict(spec, tasks=tasks, logs=[records[k] for k in order])


def editions(files, index):
    with ZipFile(ASSETS.parent / "touching.zip") as archive:
        require(files == {k: archive.read(k) for k in archive.namelist()}, "Use the bundled touching example")
    require(index.count(b"<html ") == 1, "Missing reader root")
    return {
        mode: {**files, "index.html": index.replace(b"<html ", f'<html data-window-study="{mode}" '.encode())}
        for mode in ("reference", "walkthrough")
    }
