"""Compile ties inside and at the ends of the interval with the installed exporter."""
from proof_atlas.sensitivity import derive
from proof_atlas.lean import compile_generated


def check(rows, expected):
    fields, source = derive(
        dict(id="s", sensitivity=dict(table="counts", row="I", group="L")),
        {"counts": dict(excerpt="|Row|L|R|\n|---|---|---|\n" + rows)},
        1,
    )
    assert all(row[1:] == expected for row in fields["table"]["rows"])
    record = compile_generated(fields, source, "lean")
    print(expected, record["version"], record["axioms"])


check("|I|1/2|1/2|\n|II|0/2|0/2|", ["0", "1", "2"])
check("|I|1/1|0/1|\n|II|0/1|0/1|", ["Never", "0", "1"])
check("|I|1/1|1/1|\n|II|1/1|1/1|", ["0", "1", "Never"])
