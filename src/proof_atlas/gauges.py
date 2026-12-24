"""Private answer key for the paired gauge calibration transfer study."""

from .bounds import number, decimal
from .study import require

PROTOCOL = "paired-gauges/1"


def key(names):
    require(
        isinstance(names, list)
        and len(names) in (1, 2)
        and all(isinstance(s, str) and s.isidentifier() for s in names)
        and len(set(names)) == len(names),
        "Expected distinct gauge names",
    )
    return tuple(sorted(names))


def passages(records):
    result = []
    for record in records:
        names = record["gauges"]
        subject = (
            f"Gauge {names[0]} · Absolute error"
            if len(names) == 1
            else f"Gauges {names[0]} and {names[1]} · Absolute difference of errors"
        )
        result.append(dict(quote=f'{subject} at most {record["limit"]} mm.'))
    return result


def prepare(spec):
    records = {}
    for i, record in enumerate(spec["records"]):
        names = key(record["gauges"])
        value = number(record["limit"])
        require(names not in records and value >= 0, "Duplicate or negative gauge record")
        records[names] = (i, value)
    tasks = []
    seen = set()
    for run in spec["runs"]:
        pair = key(run["gauges"])
        require(
            len(pair) == 2 and pair not in seen and all((g,) in records for g in pair),
            "Expected a new pair with both individual records",
        )
        seen.add(pair)
        a, b = run["gauges"]
        i, r = records[a,]
        j, s = records[b,]
        proposed = number(run["proposed"])
        require(proposed >= 0, "The proposed limit must pass the sign check")
        bound = r + s
        citations = sorted([i, j])
        reason = f"The two individual limits add to {decimal(bound)} mm. "
        if pair in records:
            k, d = records[pair]
            if d <= bound:
                bound = d
                citations = [k]
                reason += f"The pair record alone gives {decimal(d)} mm. "
            else:
                reason += f"The pair limit of {decimal(d)} mm is looser. "
        else:
            reason += "No pair record applies. "
        e = min(r, bound)
        f = e - bound
        supported = bound <= proposed
        relation = "within" if supported else "above"
        tasks.append(
            dict(
                claim=f'Gauges {a} and {b} must differ in displayed length by at most {run["proposed"]} mm.',
                expected="supported" if supported else "unsupported",
                citations=citations,
                quantity=dict(prompt="Largest possible absolute difference (mm)", value=decimal(bound)),
                rubric=reason
                + f"Errors {decimal(e)} and {decimal(f)} mm in the stated order attain {decimal(bound)} mm, {relation} the proposed limit. Accept any valid attaining pair. The sign check alone gives no calibration guarantee. The records bound possible differences and do not determine the observed value.",
            )
        )
    require(len(tasks) >= 2, "Expected at least two gauge runs")
    return dict(spec, tasks=tasks)
