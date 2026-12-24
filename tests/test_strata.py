import hashlib
import json
from fractions import Fraction
from itertools import product
from pathlib import Path
import tempfile
import unittest

from proof_atlas import manuscript, project, starter, strata
from proof_atlas.tracing import instrument


class StrataTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.out = self.root / "edition"

    def test_exact_counts(self):
        for a, b, c, d in product(range(3), repeat=4):
            text = f"|Row|A|B|\n|---|---|---|\n|One|{a}/2|{b}/3|\n|Two|{c}/3|{d}/2|"
            fields, src = strata.derive(dict(id="test", strata="table"), {"table": {"excerpt": text}}, 1)
            instrument(src, [item["lean"] for item in fields["alignment"]])
            pairs = [
                (Fraction(a, 2), Fraction(b, 3)),
                (Fraction(c, 3), Fraction(d, 2)),
                (Fraction(a + c, 5), Fraction(b + d, 5)),
            ]
            expected = [">" if x > y else "<" if x < y else "=" for x, y in pairs]
            self.assertEqual(expected, [r[-1] for r in fields["table"]["rows"]])

    def test_invalid(self):
        for bad in ["0/0", "3/2", "-1/4", "20%", "1/2|2/3", "1/2*"]:
            with self.assertRaises(ValueError):
                strata.parse_table(f"|Row|A|B|\n|---|---|---|\n|One|{bad}|1/3|\n|Two|1/3|1/2|")

    def test_original_and_revision(self):
        starter.init(self.out, example="survey")
        raw = (Path(__file__).resolve().parents[1] / "examples/survey.md").read_bytes()
        original = self.out / "original/survey.md"
        self.assertEqual(raw, original.read_bytes())
        self.assertEqual((self.out / "transcript.tex").read_bytes(), b"\\endinput\n" + raw)
        candidate = self.root / "revised.md"
        candidate.write_bytes(raw.replace(b"9/10", b"1/10"))
        report = manuscript.compare(self.out, candidate, "survey.md")
        self.assertEqual(report["file"], "survey.md")
        self.assertEqual(report["original"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(
            [r["status"] for r in report["excerpts"]], ["same-line", "missing", "same-line", "same-line"]
        )
        self.assertEqual(report["excerpts"][2]["original"], 11)
        self.assertEqual(report["excerpts"][3]["review_paths"], [["population", "comparison", "counts"]])
        original.write_bytes(candidate.read_bytes())
        with self.assertRaisesRegex(ValueError, "Transcript differs"):
            project.validate(self.out)

    def test_rehashed_result(self):
        starter.init(self.out, example="survey")
        path = self.out / "annotations.json"
        plan = json.loads(path.read_bytes())
        plan["statements"][2]["table"]["rows"][-1][1] = "99/110"
        path.write_text(json.dumps(plan))
        config = self.out / "atlas.config.json"
        data = json.loads(config.read_bytes())
        data["pins"]["annotations"] = hashlib.sha256(path.read_bytes()).hexdigest()
        config.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, "Changed strata derivation"):
            project.validate(self.out)

    def test_text_source(self):
        file = self.root / "résumé #1.txt"
        raw = b"First\r\n<em>literal</em>\r\nLast"
        file.write_bytes(raw)
        plan = self.root / "plan.json"
        plan.write_text(
            json.dumps(
                dict(
                    name="Notes",
                    key="notes",
                    file=file.name,
                    sha256=hashlib.sha256(raw).hexdigest(),
                    question="What was written?",
                    lead="Literal input",
                    groups=[[0, "Group", "Description"]],
                    statements=[
                        dict(
                            number="1",
                            id="item",
                            kind="method",
                            title="Test",
                            text="Reading",
                            excerpt="<em>literal</em>\nLast",
                        )
                    ],
                )
            )
        )
        manuscript.annotate(file, plan, self.out)
        page = (self.out / "read/0-0.html").read_text()
        self.assertIn("lines 2–3", page)
        self.assertIn("&lt;em&gt;literal", page)
        self.assertIn("r%C3%A9sum%C3%A9%20%231.txt", page)
        self.assertEqual((self.out / "original" / file.name).read_bytes(), raw)
        self.assertEqual(manuscript.compare(self.out, file)["excerpts"][0]["status"], "same-line")
