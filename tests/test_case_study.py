"""Synthetic responses exercise scoring and review binding only."""

import copy
import unittest

from proof_atlas import study
from proof_atlas.case_study import prepare, score


class CaseStudy(unittest.TestCase):
    def setUp(self):
        def item(x, floor):
            return dict(
                left=f"passes {x}",
                right=f"accept {x}",
                test=f"{floor} ≤ {x}",
                domains=["Nat"],
                holds=x >= floor,
            )

        def row(x):
            return dict(inputs=[str(x)], before=item(x, 5), after=item(x, 6), changed=x == 5)

        article = dict(name="test", title="Test", excerpt="One </script> line")
        self.report = dict(before=article, after=article.copy(), definitions=dict(cases=[row(5), row(6)]))
        self.data = prepare(self.report)
        self.response = dict(
            study=self.data["study"],
            answers=[
                dict(
                    inputs=["5"],
                    initial=["unsure", "yes"],
                    revised=["yes", "no"],
                    reasons=dict(initial="missing definition", revised="first limit only"),
                ),
                dict(
                    inputs=["6"],
                    initial=["yes", "yes"],
                    revised=["no", "unsure"],
                    reasons=dict(initial="both", revised="synthetic wrong answer"),
                ),
            ],
        )

    def test_partial_and_unsure(self):
        result = score(self.report, self.response)
        self.assertEqual(
            result["counts"],
            dict(
                initial_pairs=1,
                revised_pairs=1,
                initial_wrong=1,
                revised_wrong=1,
                initial_unsure=1,
                revised_unsure=1,
                gained=1,
                lost=1,
            ),
        )
        self.assertEqual(result["results"][0]["correct"], [None, False])
        self.assertEqual(result["results"][3]["correct"], [False, None])
        self.assertTrue(all(x["explanation_credit"] is None for x in result["results"]))

    def test_separation(self):
        page = study.standalone("cases", self.data)
        self.assertNotIn("One </script>", page)
        for key in ('"holds"', '"expected"', '"changed"', '"rubric"'):
            self.assertNotIn(key, page)
        sheet = study.review_sheet(score(self.report, self.response))
        self.assertNotIn("5 ≤ 5", sheet["items"][0]["rubric"])
        self.assertIn("5 ≤ 5", sheet["items"][1]["rubric"])
        for item in sheet["items"]:
            self.assertEqual(set(item), {"question", "claim", "explanation", "rubric"})

    def test_binding(self):
        result = score(self.report, self.response)
        review = dict(
            sheet=study.review_sheet(result)["sheet"],
            judgments=[
                dict(
                    question=i,
                    reasoning=False,
                    scope=False,
                    assumption=True,
                    condition_disclosed=False,
                    note="synthetic",
                )
                for i in range(1, 5)
            ],
        )
        self.assertFalse(
            score(self.report, self.response, review)["results"][1]["explanation_credit"]["reasoning"]
        )
        self.response["answers"][0]["initial"][0] = "no"
        with self.assertRaises(ValueError):
            score(self.report, self.response, review)
        self.report["before"]["packet"] = "different"
        with self.assertRaises(ValueError):
            score(self.report, self.response)

    def test_invalid_inputs(self):
        for key, value in [
            ("inputs", ["4"]),
            ("initial", ["yes"]),
            ("revised", ["true", "yes"]),
            ("reasons", dict(initial=" ", revised="test")),
        ]:
            response = copy.deepcopy(self.response)
            response["answers"][0][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                score(self.report, response)
        for key, value in [("changed", False), ("inputs", ["6"]), ("inputs", ["5/1"])]:
            data = copy.deepcopy(self.report)
            data["definitions"]["cases"][0][key] = value
            with self.assertRaises(ValueError):
                prepare(data)
