from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import starter
from proof_atlas.reading_guides import check_guide
from proof_atlas.replay import canonical, sha


class StepTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "balance"
        starter.init(self.root, example="weighing-modules")
        self.config = json.loads((self.root / "atlas.config.json").read_bytes())
        self.guide = json.loads(
            (Path(__file__).resolve().parents[1] / "examples/guides/steps/balance.json").read_bytes()
        )
        self.step = self.guide["steps"][0]
        self.ref = self.step["references"][0]
        self.detail = dict(module="Width", internal=False, source=dict(line=1))
        self.report = dict(
            classifier_sha256="fixture",
            helper_details_sha256="fixture",
            results=[{} for _ in range(4)]
            + [
                dict(
                    helpers=[dict(name="widthLimit", route="value/body/arg/value")],
                    helper_details=[self.detail],
                )
            ],
        )
        self.guide["report"] = sha(canonical(self.report))

    def test_editorial_only(self):
        self.assertEqual(check_guide(self.root, self.config, self.report, self.guide), {})
        self.guide["steps"].append(deepcopy(self.step))
        with self.assertRaisesRegex(ValueError, "Duplicate worked"):
            check_guide(self.root, self.config, self.report, self.guide)

    def test_wrong_edition_and_references(self):
        for target, change in [
            (self.guide, dict(report="other")),
            (self.step, dict(statement="possibleChange")),
            (self.step, dict(references=[])),
            (self.step, dict(answer=" ")),
            (self.ref, dict(name="other")),
            (self.ref, dict(route="type")),
            (self.ref, dict(module="Loss")),
            (self.ref, dict(extra=True)),
        ]:
            with self.subTest(change=change):
                old = target.copy()
                target.update(change)
                with self.assertRaises(ValueError):
                    check_guide(self.root, self.config, self.report, self.guide)
                target.clear()
                target.update(old)

    def test_unlocated_or_outside(self):
        for edit in [dict(source=None), dict(internal=True), dict(outside_scan=True)]:
            old = self.detail.copy()
            self.detail.update(edit)
            self.guide["report"] = sha(canonical(self.report))
            with self.assertRaisesRegex(ValueError, "matching source"):
                check_guide(self.root, self.config, self.report, self.guide)
            self.detail.clear()
            self.detail.update(old)

    def test_bundled_guide(self):
        from proof_atlas.project import validate

        root = self.root.parent / "guided"
        starter.init(root, example="weighing-guided")
        path = root / "atlas.config.json"
        config = json.loads(path.read_bytes())
        ev = config["replayEvidence"]
        guide = json.loads(ev["guide"])
        self.assertEqual(guide["steps"], self.guide["steps"])
        guide["steps"][0]["references"][0]["route"] = "value"
        ev["guide"] = canonical(guide).decode()
        ev["guide_sha256"] = sha(ev["guide"].encode())
        path.write_text(json.dumps(config))
        with self.assertRaisesRegex(ValueError, "proof route"):
            validate(root)
