import copy
import json
import unittest

from proof_atlas import assessment, ceiling_study, cohort, study
from proof_atlas.replay import canonical, sha


class CeilingStudy(unittest.TestCase):
    def setUp(self):
        self.plan = study.read_plan("ceilings")

    def test_reference(self):
        entry = dict(question="Why?", answer="Because", limit="Only here", binder="hp")
        raw = canonical(dict(entries=[entry]))
        value = dict(guide=raw.decode(), guide_sha256=sha(raw), report="same")
        files = {"atlas.config.json": canonical(dict(chainEvidence=value)), "note.tex": b"same"}
        digest = sha(canonical({k: sha(v) for k, v in files.items()}))
        sites = ceiling_study.editions(files, dict(editions=[digest]))
        self.assertEqual(sites["walkthrough"], files)
        other = sites["reference"]
        self.assertEqual(other["note.tex"], b"same")
        ev = json.loads(other["atlas.config.json"])["chainEvidence"]
        self.assertEqual(ev["report"], "same")
        self.assertEqual(ev["guide_sha256"], sha(ev["guide"].encode()))
        self.assertEqual(json.loads(ev["guide"])["entries"], [dict(question="Why?", binder="hp")])
        with self.assertRaises(ValueError):
            ceiling_study.editions(other, dict(editions=[digest]))

    def test_ambiguous_or_invalid(self):
        for changed in [
            dict(total=12),
            dict(total=7),
            dict(red=True),
            dict(name="Elm"),
            dict(claim="other"),
            dict(claim="observation"),
        ]:
            spec = copy.deepcopy(self.plan)
            spec["runs"][0].update(changed)
            with self.assertRaises(ValueError):
                assessment.plan_from_records(spec)

    def test_exhaustive(self):
        for row, t in zip(self.plan["runs"], self.plan["tasks"], strict=True):
            high = int(t["quantity"]["value"])
            a, b, c = row["red"], row["blue"], row["total"]
            possible = [2 * r + s for r in range(a + 1) for s in range(b + 1) if r + s <= c]
            self.assertEqual(high, max(possible))
            self.assertIn(0, possible)
            if row["claim"] == "observation":
                self.assertGreater(high, row["slots"])
                self.assertEqual(t["expected"], "unsupported")

    def test_scoring(self):
        answers = [
            dict(
                verdict=t["expected"],
                quantity=t["quantity"]["value"],
                citation=t["citations"][:],
                explanation="Synthetic",
            )
            for t in self.plan["tasks"]
        ]
        answers[0]["citation"].pop()
        answers[1]["quantity"] = "?"
        answers[2]["verdict"] = "supported"
        data = dict(study="s", mode="assessment", passages=self.plan["logs"], multiple=True)
        report = study.score_prepared(data, self.plan, dict(study="s", mode="assessment", answers=answers))
        marks = cohort.credits(report, require_records=True)
        self.assertEqual(marks["upper"], 1)
        self.assertEqual(marks["false_acceptance"], 1)
        self.assertIsNone(marks["primary"])
