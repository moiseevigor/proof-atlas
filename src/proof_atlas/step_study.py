"""Private keys for a set of exact, trace-checked Lean occurrences per answer."""


def occurrences(plan):
    result = {}
    for term in plan["formal"]:
        if term.get("require_trace") is not True:
            raise ValueError("Step citations require traced Lean evidence")
        for focus in term["focus"]:
            key = focus.get("id")
            position = (term["sha"], focus["route"])
            if not isinstance(key, str) or not key.strip() or key in result or position in result.values():
                raise ValueError("Expected distinct step names and positions")
            result[key] = position
    if not result:
        raise ValueError("Missing Lean steps")
    for task in plan["tasks"]:
        keys = task.get("steps")
        if (
            not isinstance(keys, list)
            or not all(isinstance(k, str) and k in result for k in keys)
            or len(set(keys)) != len(keys)
        ):
            raise ValueError("Supply a list of distinct known steps for each task")
    return result


def score_steps(positions, task, answer):
    selected = answer.get("steps")
    if selected == "?":
        return dict(correct=None, cited=None)
    if not isinstance(selected, list):
        raise ValueError("Missing step selection")
    lookup = {value: key for key, value in positions.items()}
    keys = []
    for item in selected:
        if (
            not isinstance(item, dict)
            or set(item) != {"sha", "route"}
            or not all(isinstance(v, str) for v in item.values())
        ):
            raise ValueError("Invalid step citation")
        key = lookup.get((item["sha"], item["route"]))
        if key is None or key in keys:
            raise ValueError("Unknown or duplicate step")
        keys.append(key)
    expected = set(task["steps"])
    return dict(
        correct=set(keys) == expected,
        cited=selected,
        missing=sorted(expected.difference(keys)),
        extra=sorted(set(keys) - expected),
    )


def summarize_steps(returned, count):
    from collections import Counter

    rows = []
    for i in range(count):
        answers = [reader["step_results"][i] for reader in returned]
        selected = [s for _, s in answers if s["correct"] is not None]
        rows.append(
            dict(
                question=i + 1,
                correct=sum(s["correct"] for s in selected),
                unsure=len(answers) - len(selected),
                correct_verdict_wrong_steps=sum(verdict and s["correct"] is False for verdict, s in answers),
                missing=dict(Counter(k for s in selected for k in s["missing"])),
                extra=dict(Counter(k for s in selected for k in s["extra"])),
            )
        )
    return rows
