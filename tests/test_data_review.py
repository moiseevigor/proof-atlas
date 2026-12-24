from pathlib import Path
import tempfile
import unittest
from proof_atlas import starter, project
from proof_atlas.data_review import compare_data, check_summary, summary_fields, compare_rows


class ReviewTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "project"
        starter.init(self.root, example="admissions")
        self.raw = (self.root / "datasets/UCBAdmissions.csv").read_bytes()
        self.file = Path(tmp.name) / "candidate.csv"

    def review(self, raw):
        self.file.write_bytes(raw)
        return compare_data(self.root, self.file)

    def test_reorder(self):
        self.assertEqual(self.review(self.raw)["status"], "identical")
        lines = self.raw.splitlines(keepends=True)
        report = self.review(lines[0] + b"".join(reversed(lines[1:])))
        self.assertEqual(report["status"], "same-counts")
        self.assertEqual(report["tables"][0]["moved_records"], 24)
        self.assertFalse(report["review"])
        self.assertFalse(report["comparisons"][0]["source_changed"])

    def test_threshold(self):
        before = project.validate(self.root)
        for n in [66, 67]:
            raw = self.raw.replace(b",A,89", f",A,{n}".encode()).replace(b",A,19", f",A,{108-n}".encode())
            report = self.review(raw)
            self.assertFalse(report["compiled"])
            self.assertEqual(report["review"][-1]["paths"], [["limits", "rates", "counts"]])
            self.assertEqual(len(report["tables"][0]["changed_cells"]), 2)
            result = report["comparisons"][0]
            self.assertEqual([x["order_changed"] for x in result["differences"]], [True, False, n == 66])
            self.assertFalse(result["weights_changed"])
            self.assertTrue(result["exact_rates_changed"])
        self.assertEqual(before, project.validate(self.root))

    def test_invalid(self):
        for raw in [
            self.raw.replace(b",A,89", b",G,89"),
            self.raw.replace(b",A,89", b",A,0").replace(b",A,19", b",A,0"),
            self.raw + self.raw.splitlines()[1],
        ]:
            with self.assertRaises(ValueError):
                self.review(raw)

    def test_rounding(self):
        from proof_atlas.strata import derive, parse_table, standardize
        from proof_atlas.data_review import rate_note

        old = "|Row|A|B|\n|---|---|---|\n|X|1000/100000|1/10|\n|Y|1/10|1/2|"
        new = old.replace("1000/", "1001/")
        values = []
        for text in [old, new]:
            fields, _ = derive(
                dict(id="rates", strata="table", standardize=True), {"table": {"excerpt": text}}, 1
            )
            values.append((fields["table"]["rows"][-1], list(map(str, standardize(parse_table(text)[1])[1]))))
        self.assertEqual(values[0][0], values[1][0])
        self.assertIn("changed from", rate_note(values[0][1], values[1][1]))

    def test_summary(self):
        def row(sign):
            return dict(
                strata="table",
                table=dict(columns=["Name", "X", "Y", "Order"], rows=[["A", "1/2", "1/3", sign]]),
            )

        a, b = row(">"), row("<")
        statement = summary_fields(compare_rows(a, b), ["X", "Y"], "rates", ["a", "b"])
        statement["data_review"] = "rates"
        check_summary(statement, dict(a=a, b=b))
        statement["text"] = "No change"
        with self.assertRaisesRegex(ValueError, "Changed data review"):
            check_summary(statement, dict(a=a, b=b))
