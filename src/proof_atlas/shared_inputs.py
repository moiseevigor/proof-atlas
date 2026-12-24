"""Which calls receive the very same local proof from a caller?"""

from functools import lru_cache
from pathlib import Path

from .calls import arguments
from .inputs import inputs
from .premises import evidence
from .replay import packet
from .tracing import PORTS


def groups(caller, targets, get_packet, records, get_inputs):
    by_binder = {}
    for target, route in targets:
        record = records[target]
        callee = get_packet(target)
        call = arguments(caller, callee, route, record["inputs"], direct_only=True)
        for row in call["rows"]:
            binder = row["binder"]
            if not binder or row.get("role") != "hypothesis":
                continue
            domain = row["domain"]
            by_binder.setdefault(binder, []).append(
                dict(
                    target=target,
                    route=route,
                    argument=row["argument"],
                    domain=domain,
                    display=row["display"],
                    omitted=any(test["route"] == domain for test in record.get("omissions", [])),
                )
            )
    result = []
    for binder, uses in by_binder.items():
        if len({u["target"] for u in uses}) < 2:
            continue
        node = caller["value"]
        for port in binder.split("/")[1:]:
            node = caller["children"][node][PORTS[caller["kind"][node]].index(port)]
        data = caller["payloads"][node]
        for use in uses:
            pair = get_inputs(use["target"]).get(use["domain"], {})
            use.update(
                proof=pair.get("binder"), first_use=pair.get("first_use"), references=pair.get("references")
            )
        result.append(dict(binder=binder, name=data.get("declName", data.get("binderName")), uses=uses))
    return result


def shared_inputs(project, report_file=None):
    project = Path(project)
    _, terms, report, digest, _ = evidence(project, report_file)
    records = report["results"]
    if len({t["name"] for t in terms}) != len(terms):
        raise ValueError("Ambiguous declaration names")
    eligible = {
        r["index"]
        for r in records
        if any(h["proposition"] and not h["instance"] and not h["branch"] for h in r["inputs"])
    }

    @lru_cache(maxsize=12)
    def get_packet(i):
        return packet(project, i, terms[i])

    @lru_cache(maxsize=128)
    def get_inputs(i):
        return {row["statement"]: row for row in inputs(get_packet(i))}

    found = []
    for i, term in enumerate(terms):
        targets = [
            (int(k), "value" + suffix) for k, suffix in term["links"]["value"].items() if int(k) in eligible
        ]
        if len(targets) < 2:
            continue
        for group in groups(get_packet(i), sorted(targets), get_packet, records, get_inputs):
            found.append(dict(origin=i, **group))
    return dict(
        report_sha256=digest,
        scope="One listed proof reference per target. Direct non-instance hypotheses only. A reference does not establish necessity. Only a positive omission result records a kernel check.",
        groups=found,
    )
