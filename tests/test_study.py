import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import starter, study


class StudyTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "project"
        starter.init(self.root, example="mendel")
        self.plan = study.read_plan("mendel")

    def test_isolation(self):
        variants = [study.prepare(self.root, self.plan, m) for m in study.MODES]
        for data in variants:
            page = study.render(data)
            self.assertNotIn("rubric", page)
            self.assertNotIn("2.98106", page)
            self.assertNotIn("No allocation is asserted", page)
            self.assertEqual(data["passages"], variants[0]["passages"])
            self.assertEqual(data["questions"], variants[0]["questions"])
        self.assertEqual(len({d["study"] for d in variants}), 3)
        self.assertEqual(variants[0]["formal"], [])
        self.assertNotIn("packet", variants[1]["formal"][0])
        self.assertIn("packet", variants[2]["formal"][0])

    def test_separate_outcomes(self):
        data = study.prepare(self.root, self.plan, "article")
        response = dict(
            study=data["study"],
            mode="article",
            answers=[
                dict(verdict="supported", citation=0, explanation="Test A"),
                dict(verdict="supported", citation=0, explanation="Test B"),
                dict(verdict="unsure", citation=1, explanation="Test C"),
                dict(verdict="supported", citation=3, explanation="Test D"),
            ],
        )
        a, b, c, _ = study.score(self.root, self.plan, response)["results"]
        self.assertTrue(a["correct"])
        self.assertFalse(a["localized"])
        self.assertIsNone(a["false_acceptance"])
        self.assertTrue(b["false_acceptance"])
        self.assertTrue(b["localized"])
        self.assertFalse(c["false_acceptance"])
        self.assertFalse(c["correct"])
        self.assertIsNone(c["explanation_credit"])
        with self.assertRaises(ValueError):
            study.score(self.root, self.plan, response | {"mode": "lean"})
        response["answers"][0]["citation"] = True
        with self.assertRaises(ValueError):
            study.score(self.root, self.plan, response)

    def test_changed_passage_packet_or_route(self):
        for section, key, value in [
            ("passages", "html", "old"),
            ("passages", "quote", "invented"),
            ("formal", "index", 1),
            ("formal", "sha", "old"),
        ]:
            plan = study.read_plan("mendel")
            plan[section][0][key] = value
            with self.assertRaises(ValueError):
                study.prepare(self.root, plan, "geometry")
        self.plan["formal"][0]["focus"][0]["node"] = -1
        with self.assertRaisesRegex(ValueError, "occurrence"):
            study.prepare(self.root, self.plan, "geometry")

    def test_escape_and_control(self):
        self.plan["title"] = "</script><img src=x>"
        page = study.render(study.prepare(self.root, self.plan, "article"))
        self.assertNotIn(self.plan["title"], page)
        self.assertIn(r"\u003c/script>", page)

    def test_blind_assessment(self):
        data = study.prepare(self.root, self.plan, "geometry")
        response = dict(
            study=data["study"],
            mode="geometry",
            answers=[
                dict(verdict="unsure", citation=0, explanation="</script> No evidence.") for _ in range(4)
            ],
        )
        report = study.score(self.root, self.plan, response)
        sheet = study.review_sheet(report)
        self.assertEqual(set(sheet["items"][0]), {"question", "claim", "explanation", "rubric"})
        self.assertNotIn("geometry", json.dumps(sheet))
        self.assertNotIn("</script> No evidence.", study.render_review(report))
        judgments = [
            dict(
                question=i,
                reasoning=False,
                assumption=False,
                scope=True,
                condition_disclosed=False,
                note="Only the limit is stated.",
            )
            for i in range(1, 5)
        ]
        review = dict(sheet=sheet["sheet"], judgments=judgments)
        with self.assertRaises(ValueError):
            study.apply_review(report, review | {"sheet": "other"})
        with self.assertRaises(ValueError):
            study.apply_review(report, review | {"judgments": judgments[:-1]})
        study.apply_review(report, review)
        self.assertTrue(report["results"][0]["explanation_credit"]["scope"])
        self.assertFalse(report["results"][0]["explanation_credit"]["reasoning"])
        self.assertFalse(report["results"][0]["correct"])

    def test_reject_rekeyed_study(self):
        data = study.prepare(self.root, self.plan, "article")
        self.plan["tasks"][0]["expected"] = "unsupported"
        with self.assertRaisesRegex(ValueError, "edition"):
            study.score(self.root, self.plan, {"mode": "article", "study": data["study"], "answers": []})
