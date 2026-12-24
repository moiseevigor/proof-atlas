import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import helpers, project, replay, starter


class HelperTest(unittest.TestCase):
    def test_scoped_name_matches(self):
        packet = dict(
            type=0,
            value=2,
            kind=[4, 4, 5],
            children=[[], [], [0, 1]],
            payloads=[dict(name="shared"), dict(name="indexed"), {}],
        )
        catalog = dict(shared=[("Z", "axiom"), ("A", "theorem")], indexed=[("A", "theorem")])
        rows = helpers.matches(packet, catalog, {"indexed"})
        self.assertEqual([r["route"] for r in rows], ["type", "value/fn"])
        self.assertEqual([r["module"] for r in rows[0]["candidates"]], ["A", "Z"])
        self.assertEqual(helpers.checked(packet, rows, {"A", "Z"}, {"indexed"}), rows)
        with self.assertRaises(ValueError):
            helpers.checked(packet, rows, {"A"}, {"indexed"})

    def test_report_and_older_reports(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "article"
            starter.init(root, example="weighing-modules")
            manifest = project.validate(root)
            terms = json.loads((root / "atlas.json").read_bytes())
            jobs, axioms = replay.source_jobs(root, terms)
            rows = []
            for i, t, source, saved in jobs:
                rows.append(
                    dict(
                        index=i,
                        name=t["name"],
                        packet=t["sha"],
                        source=replay.sha(source),
                        spans=len(saved["trace"]["spans"]),
                        axioms=axioms[t["name"]],
                        archived_object=t["hash"],
                        fresh_object=t["hash"],
                        object_identical=True,
                    )
                )

            def report():
                return replay.report_data("source", "Lean (version 4.33.1, test)", manifest, terms, rows)

            replay.checked_report(root, manifest, report())
            for i, t, _, packet in jobs:
                rows[i]["helpers"] = helpers.matches(packet, {"widthLimit": [("Width", "theorem")]}, set())
            (hit,) = [h for row in rows for h in row["helpers"]]
            self.assertEqual(hit["route"], "value/body/arg/value")
            replay.checked_report(root, manifest, report())
            for field, value in [("route", "value"), ("name", "symmetricLoss"), ("candidates", [])]:
                old = hit[field]
                hit[field] = value
                with self.assertRaises(ValueError):
                    replay.checked_report(root, manifest, report())
                hit[field] = old

    def test_source_spelling(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            line = "theorem π_limit : True := trivial"
            (root / "lean" / "Bounds.lean").write_text("-- λ\n" + line + "\n")
            hit = dict(
                name="_private.Bounds.0.Motion.π_limit",
                candidates=[dict(module="Lib.Bounds", kind="theorem")],
            )
            item = dict(statement="True", module="Lib.Bounds", selection=[2, 8, 2, 15], internal=False)
            self.assertEqual(
                helpers.details(root, hit, item)["source"], dict(file="Bounds.lean", line=2, text=line)
            )
            for coords in [None, [2, 9, 2, 15], [2, 8, 2, 80], [4, 8, 4, 15]]:
                self.assertIsNone(helpers.details(root, hit, dict(item, selection=coords))["source"])
            outside = helpers.details(root, hit, dict(item, module="Other.Bounds"))
            self.assertTrue(outside["outside_scan"])
            self.assertIsNone(outside["source"])
            for edit in [
                dict(module="../Other"),
                dict(internal=1),
                dict(selection=[0, 8, 0, 15]),
                dict(selection=[2, 15, 2, 8]),
                dict(statement=""),
            ]:
                with self.assertRaises(ValueError):
                    helpers.details(root, hit, item | edit)

    def test_bad_helper_metadata(self):
        rows = [dict(helpers=[], helper_details=[])]
        with self.assertRaisesRegex(ValueError, "Missing helper"):
            replay.report_data("source", "test", [], [], rows)
