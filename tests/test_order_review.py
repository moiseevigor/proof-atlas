import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas.starter import init
from proof_atlas.order_review import review_orders, compare_orders


class ReviewOrdersTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.project = self.root / "data"
        init(self.project, example="order")
        self.form = self.root / "form.html"
        review_orders(self.project, self.form)
        self.html = self.form.read_text()
        self.payload = json.loads(self.html.split('id="data">')[1].split("</script>")[0])
        self.record = dict(
            schema=self.payload["schema"],
            edition=self.payload["edition"],
            reviewer="sample",
            answers=[
                dict(item=i + 1, reading=reading, phrase=p["excerpt"], reason="<script>test</script>")
                for i, (p, reading) in enumerate(
                    zip(
                        self.payload["prompts"],
                        [
                            dict(target=0, sign=">"),
                            dict(target="pooled", sign="<"),
                            dict(target="pooled", sign="<"),
                        ],
                        strict=True,
                    )
                )
            ],
        )

    def save(self, name="return.json"):
        path = self.root / name
        path.write_text(json.dumps(self.record))
        return path

    def test_blind(self):
        for text in [
            "deliberately",
            "29/110",
            "9/10",
            "Confirmed",
            "Refuted",
            "order_claim",
            "compareStrata",
            "order_result",
            "claim-2",
        ]:
            self.assertNotIn(text, self.html)
        self.assertEqual(len(self.payload["prompts"]), 3)
        for p in self.payload["prompts"]:
            self.assertEqual(set(p), {"item", "at", "end", "excerpt", "rows", "headers"})
        with self.assertRaises(FileExistsError):
            review_orders(self.project, self.form)

    def test_distinguish_verdict(self):
        site = self.root / "web"
        report = compare_orders(self.project, [self.save()], site=site)
        self.assertEqual(
            report["counts"], dict(same=1, different=2, different_verdict=1, same_verdict_different_formula=1)
        )
        self.assertFalse((site / "alternatives").exists())
        self.assertNotIn("<script>test", (site / "index.html").read_text())
        self.assertIn("Arithmetic only", (site / "index.html").read_text())
        self.assertTrue(all(row["evidence"]["route"].startswith("type/") for row in report["passages"]))

    def test_ambiguity(self):
        for answer in self.record["answers"]:
            answer["reading"] = "ambiguous"
        self.record["answers"][1]["reading"] = "other"
        report = compare_orders(
            self.project, [self.save()], site=self.root / "site", compile_sources=True, lean="never-called"
        )
        self.assertEqual(report["counts"], dict(ambiguous=2, other=1))
        self.assertFalse((self.root / "site/alternatives").exists())

    def test_bad_return(self):
        original = self.record["answers"][0]
        for edit in [
            dict(phrase="nothing"),
            dict(item=True),
            dict(item=2),
            dict(reason="  "),
            dict(reading=dict(target=False, sign=">")),
            dict(reading=dict(target=2, sign="<")),
            dict(reading=dict(target="each", sign="≤")),
            dict(reading="unclear"),
        ]:
            self.record["answers"][0] = original | edit
            with self.assertRaises(ValueError):
                compare_orders(self.project, [self.save()], site=self.root / "web")
            self.assertFalse((self.root / "web").exists())
        self.record["answers"][0] = original
        first = self.save()
        self.record["reviewer"] = " SAMPLE "
        with self.assertRaisesRegex(ValueError, "distinct"):
            compare_orders(self.project, [first, self.save("second.json")])
        self.record["answers"].pop()
        with self.assertRaisesRegex(ValueError, "one answer"):
            compare_orders(self.project, [self.save()])
        self.record["edition"] = "invalid"
        with self.assertRaisesRegex(ValueError, "edition"):
            compare_orders(self.project, [self.save()])

    def test_no_orders(self):
        init(self.root / "survey", example="survey")
        with self.assertRaisesRegex(ValueError, "order_claim"):
            review_orders(self.root / "survey", self.root / "new.html")
