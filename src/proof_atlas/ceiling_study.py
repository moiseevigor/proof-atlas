"""Test transfer from a recovered call to the scope of a numerical guarantee."""

import json

from .replay import canonical, sha
from .study import require

PROTOCOL = "ceiling-transfer/1"


def prepare(spec):
    order = spec["order"]
    records, tasks = {}, []
    for row in spec["runs"]:
        name = row["name"]
        require(name.isalpha() and name + ".red" not in records, "Expected distinct detector names")
        a, b, c, n = (row[k] for k in ("red", "blue", "total", "slots"))
        require(all(type(v) is int and v > 0 for v in (a, b, c, n)), "Use positive whole limits")
        require(c > max(a, b) and c != a + b, "Require a unique decisive pair of records")
        for key, label in (("red", "red events"), ("blue", "blue events"), ("total", "events in total")):
            records[f"{name}.{key}"] = dict(quote=f"{name} · At most {row[key]} {label}.")
        y = min(b, c - a)
        maximum = 2 * a + y
        joint = c < a + b
        second = "total" if joint else "blue"
        reason = (
            f"Slots equal red plus total, at most {a} + {c}."
            if joint
            else f"Slots are at most twice {a} plus {b}."
        )
        kind = row["claim"]
        if kind == "guarantee":
            text = f"Every allowed frame uses at most {n} slots."
            supported = maximum <= n
        elif kind == "possibility":
            text = f"An allowed frame can use more than {n} slots."
            supported = maximum > n
        else:
            require(kind == "observation" and maximum > n, "Use an attainable but unobserved exceedance")
            text = f"The detector actually recorded a frame using more than {n} slots."
            supported = False
        tasks.append(
            dict(
                claim=f"{name} · {text}",
                citations=sorted(order.index(f"{name}.{k}") for k in ("red", second)),
                expected="supported" if supported else "unsupported",
                quantity=dict(prompt="Largest allowed number of slots", value=str(maximum)),
                rubric=f"{reason} Maximum {maximum}, attained at {a} red and {y} blue. Require a valid upper bound and attainment under all three simultaneous limits with whole counts. Compare to {n} for the {kind} claim. An allowed pair describes possibility only. The empty frame is allowed too. No observation is supplied.",
            )
        )
    require(tasks and sorted(records) == sorted(order), "List every detector record once")
    return dict(spec, tasks=tasks, logs=[records[k] for k in order])


def editions(files, plan):
    require(sha(canonical({k: sha(v) for k, v in files.items()})) in plan["editions"], "Wrong guided edition")
    config = json.loads(files["atlas.config.json"])
    evidence = config["chainEvidence"]
    guide = json.loads(evidence["guide"])
    require(len(guide["entries"]) == 1, "Expected a single worked comparison")
    entry = guide["entries"][0]
    del entry["answer"], entry["limit"]
    raw = canonical(guide)
    evidence.update(guide=raw.decode(), guide_sha256=sha(raw))
    return dict(reference={**files, "atlas.config.json": canonical(config)}, walkthrough=files)
