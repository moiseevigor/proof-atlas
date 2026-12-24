"""Run after recovery-browser.cjs in a fresh test directory with Lean 4.33.1.

Use --existing to check already built outputs without compiling again.
"""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import proof_atlas
from proof_atlas import project_source
from proof_atlas.draft import draft
from proof_atlas.manuscript import annotate
from proof_atlas.project import validate


def contents(folder):
    validate(folder, packets=True)
    return {
        str(path.relative_to(folder)): (
            gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
        )
        for path in folder.rglob("*")
        if path.is_file()
    }


def changed(left, right):
    assert set(left) == set(right)
    return {key for key in left if left[key] != right[key]}


def check_cases():
    import tempfile

    for case in sorted(Path("cases").iterdir()):
        saved = case / "saved.json"
        plan = json.loads(saved.read_bytes())
        with (
            tempfile.TemporaryDirectory() as temp,
            project_source(Path(proof_atlas.__file__).parent / (case.name + ".zip")) as original,
        ):
            page = Path(temp) / "editor.html"
            draft(case / plan["file"], page, resume=saved, lean_source=list(case.glob("*.lean")))
            payload = json.loads(page.read_text().split('id="payload">')[1].split("</script>")[0])
            expected = json.loads((original / "annotations.json").read_bytes())
            for statement in expected["statements"]:
                statement.pop("end")
            assert payload["paper"] == expected, case.name


def verify(existing):
    check_cases()
    for example, plan, out in [
        ("admissions-linked", "saved", "unedited"),
        ("admissions-linked", "edited", "edited"),
        ("allocations", "saved", "allocations"),
    ]:
        folder = Path("cases") / example
        recipe = folder / (plan + ".json")
        if not existing:
            annotate(
                folder / json.loads(recipe.read_bytes())["file"], recipe, Path(out), compile_sources=True
            )
    baseline = contents(Path("unedited"))
    revised = contents(Path("edited"))
    delta = changed(baseline, revised)
    assert delta == {"annotations.json", "atlas.config.json", "read/0-3.html", "read/editions.json"}, delta
    print("Same builder, prose revision", sorted(delta))
    for example, rebuilt in [("allocations", contents(Path("allocations"))), ("admissions-linked", baseline)]:
        with project_source(Path(proof_atlas.__file__).parent / (example + ".zip")) as folder:
            original = contents(folder)
        delta = changed(original, rebuilt)
        print(example, "archive differences", sorted(delta))
        if example == "allocations":
            assert not delta
        else:
            assert delta == {"atlas.json", "axioms.json", "atlas.config.json"}
            assert (
                original["atlas.json"].replace(b'"value": {},\n   "type": {}', b'"type": {},\n   "value": {}')
                == rebuilt["atlas.json"]
            )
            for source, target in [("atlas.json", "axioms.json"), ("axioms.json", "atlas.config.json")]:
                old, new = [
                    hashlib.sha256(data[source]).hexdigest().encode() for data in (original, rebuilt)
                ]
                assert original[target].replace(old, new) == rebuilt[target]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--existing", action="store_true")
    verify(parser.parse_args().existing)
