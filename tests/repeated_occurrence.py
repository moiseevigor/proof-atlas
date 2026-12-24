"""Opt-in Lean 4.33.1 regression test. Both sides of the conjunction share node 6."""

from pathlib import Path
import tempfile
import unittest

from proof_atlas.lean import compile_theorem
from proof_atlas.starter import build
from proof_atlas.study import prepare
from proof_atlas.tracing import source_routes
import json


class RepeatedOccurrence(unittest.TestCase):
    def test_equal_subtrees_are_not_interchangeable(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            file = root / "Twin.lean"
            file.write_text("theorem twin (x : Nat) : x = x ∧ x = (x) := by\n  exact And.intro rfl rfl\n")
            left, right = "x = x", "x = (x)"
            record = compile_theorem(file, "twin", "And.intro", spans=[left, right])
            routes = source_routes(record["packet"])
            self.assertEqual(routes[left], {"type/body/fn/arg": 6, "value/body/fn/fn/fn/arg": 6})
            self.assertEqual(routes[right], {"type/body/arg": 6, "value/body/fn/fn/arg": 6})
            project = root / "edition"
            text = "Both conjuncts express reflexivity."
            proof = "Supply one reflexivity proof for each conjunct."
            paper = dict(
                name="Repeated equality",
                key="twin",
                file="twin.tex",
                question="Which side?",
                lead=text,
                groups=[[0, "Repetition", text]],
                statements=[
                    dict(
                        id="twins",
                        kind="theorem",
                        number="1",
                        title="Two uses",
                        text=text,
                        proof=proof,
                        scope="Natural numbers",
                    )
                ],
            )
            build(paper, project, formal={"twins": record})
            term = json.loads((project / "atlas.json").read_text())[0]
            entry = json.loads((project / "read/editions.json").read_text())["0-0"]
            focus = dict(span=left, route="type/body/fn/arg", node=6)
            plan = dict(
                title="Twins",
                passages=[dict(key="0-0", quote=q, html=entry["html"]) for q in (text, proof)],
                formal=[dict(key="0-0", index=0, sha=term["sha"], require_trace=True, focus=[focus])],
                tasks=[
                    dict(
                        claim="Are the propositions equal?",
                        expected="supported",
                        citations=[0],
                        rubric="Parentheses leave the proposition unchanged.",
                    )
                ],
            )
            prepare(project, plan, "geometry")
            focus["route"] = "type/body/arg"
            with self.assertRaisesRegex(ValueError, "does not trace"):
                prepare(project, plan, "geometry")


if __name__ == "__main__":
    unittest.main()
