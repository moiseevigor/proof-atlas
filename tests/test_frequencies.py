from fractions import Fraction
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import starter, project
from proof_atlas.frequencies import reconcile
from proof_atlas.citation_links import citation_link, _fragment
from proof_atlas.premises import review_prefix
from proof_atlas.strata import parse_table, standardize


class FrequencyTest(unittest.TestCase):
    def setUp(self):
        folder = Path(__file__).resolve().parents[1] / "examples/admissions"
        self.raw = (folder / "UCBAdmissions.csv").read_bytes()
        table = json.loads((folder / "plan.json").read_bytes())["statements"][1]
        self.spec = table["frequencies"]
        self.excerpt = table["excerpt"]

    def test_csv_scopes_links_and_reviews(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "article"
            starter.init(root, example="admissions-linked")
            rows = {r["path"]: r["sha256"] for r in project.validate(root)}
            config = json.loads((root / "atlas.config.json").read_bytes())
            pin = rows["annotations.json"]
            self.assertTrue(review_prefix(root, config).endswith("-v2/" + pin + "/"))
            for claim, index, route in [(1, None, None), (2, 0, "type")]:
                link = citation_link(root, 0, claim, index=index, route=route)
                self.assertNotEqual(link, _fragment(rows, 0, claim, index, route))
                self.assertEqual(link, _fragment(rows, 0, claim, index, route, support=pin))
            (root / "datasets" / self.spec["file"]).write_bytes(self.raw.replace(b"512", b"511"))
            with self.assertRaises(ValueError):
                citation_link(root, 0, 2, index=0)

    def test_cells(self):
        audit = reconcile(self.excerpt, self.spec, self.raw)
        self.assertEqual(len(audit["rows"]), 12)
        self.assertEqual(audit["rows"][0], ["A · Male", "512 + 313 = 825", "1, 2"])
        self.assertEqual(audit["rows"][-1], ["F · Female", "24 + 317 = 341", "23, 24"])

    def test_reject_renewed_pin(self):
        lines = self.raw.splitlines(keepends=True)
        for raw in [
            self.raw.replace(b"512", b"511"),
            self.raw + lines[1],
            b"".join(lines[:-1]),
            self.raw + lines[1].replace(b",A,", b",G,"),
            self.raw.replace(b"512", b"1.0"),
            self.raw.replace(b"rownames", b"Freq"),
        ]:
            with self.assertRaises(ValueError):
                reconcile(self.excerpt, self.spec | dict(sha256=hashlib.sha256(raw).hexdigest()), raw)

    def test_rates(self):
        _, rows = parse_table(self.excerpt)
        self.assertEqual([sum(col) for col in zip(*(values for _, values in rows))], [1198, 2691, 557, 1835])
        weights, values, sign, _ = standardize(rows)
        self.assertEqual(weights, [933, 585, 918, 792, 584, 714])
        self.assertEqual(sign, "<")
        self.assertEqual([round(x * 10000) for x in values], [3873, 4300])
        for i in [0, 1]:
            self.assertEqual(
                values[i],
                sum(
                    Fraction(row[2 * i], row[2 * i + 1]) * Fraction(w, 4526)
                    for w, (_, row) in zip(weights, rows)
                ),
            )

    def test_stale_download(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "data"
            starter.init(root, example="admissions")
            csv = root / "datasets/UCBAdmissions.csv"
            csv.write_bytes(self.raw.replace(b"512", b"511"))
            with self.assertRaisesRegex(ValueError, "Changed frequency CSV"):
                project.validate(root)
