import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import cohort, starter, study


class AssessmentTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "article"
        self.folder = self.root.parent / "pilot"
        self.plan = study.read_plan("tanks")
        starter.init(self.root, example="weighing-guided")

    def assign(self):
        cohort.assign(self.root, self.folder, self.plan, 1, ["reference", "walkthrough"])

    def test_equal_assessment_and_reader_difference(self):
        self.assign()
        register = json.loads((self.folder / "allocation.json").read_bytes())
        pages = []
        for row in register["assignments"]:
            text = (self.folder / "pages" / row["page"]).read_text()
            for word in ["walkthrough", "dryingLoss", "widthLimit", "rubric", "0.29", "−0.04"]:
                self.assertNotIn(word, text)
            pages.append(text.replace(row["study"], "ID"))
        self.assertEqual(*pages)
        a, b = [self.folder / "reading" / mode for mode in ("reference", "walkthrough")]
        changed = [
            p.relative_to(a)
            for p in a.rglob("*")
            if p.is_file() and p.read_bytes() != (b / p.relative_to(a)).read_bytes()
        ]
        self.assertEqual(changed, [Path("atlas.config.json")])
        configs = [json.loads((d / "atlas.config.json").read_bytes()) for d in (a, b)]
        for i, c in enumerate(configs):
            ev = c["replayEvidence"]
            self.assertEqual(len(json.loads(ev.pop("guide"))["steps"]), i)
            del ev["guide_sha256"]
        self.assertEqual(*configs)

    def test_site_changes_stop_scoring(self):
        self.assign()
        report = cohort.summarize(self.root, self.folder, self.plan)
        self.assertEqual(report["primary"]["all_assigned_mean_bounds"], [-4, 4])
        (self.folder / "reading" / "reference" / "app.js").write_text("edited")
        with self.assertRaisesRegex(ValueError, "site changed"):
            cohort.summarize(self.root, self.folder, self.plan)

    def test_limits_and_verdict(self):
        self.assertEqual(
            [t["quantity"]["value"] for t in self.plan["tasks"]], ["0.29", "-0.04", "0.2", "-0.08"]
        )
        self.assertEqual(
            [t["expected"] for t in self.plan["tasks"]],
            ["supported", "unsupported", "unsupported", "supported"],
        )
        with self.assertRaisesRegex(ValueError, "assign and cohort"):
            study.prepare(self.root, self.plan, "article")
        self.plan["guide_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "Wrong worked edition"):
            self.assign()
        self.assertFalse(self.folder.exists())
