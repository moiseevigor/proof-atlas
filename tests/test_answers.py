from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from proof_atlas import answers, resolve_grid, starter
from proof_atlas.project import validate


class AnswerTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        starter.init(self.root, example="models")
        validate(self.root, packets=True)
        ev = json.loads((self.root / "atlas.config.json").read_bytes())["replayEvidence"]
        self.guide = json.loads(ev["guide"])
        self.a, self.b = self.guide["answers"]

    def test_pair(self):
        g = self.guide["grid"]
        self.assertEqual(len(g["results"]), 72)
        for k in range(0, 72, 6):

            def truth(i):
                return [c["holds"] for c in g["results"][k + i]["cells"]]

            self.assertEqual(truth(3), truth(5))
        for item, initial, final in [(self.a, "open", "proved"), (self.b, "refuted", "refuted")]:
            result = resolve_grid.check(self.root, dict(item["selection"], answer=item["digest"]))
            self.assertFalse(result["compiled"])
            self.assertEqual(result["rule"]["status"], initial)
            self.assertEqual(result["archived_answer"]["status"], final)
            self.assertEqual(len(result["result"]["yes"]), 4)
            self.assertEqual(result["result"]["no"], [])

    def test_detach(self):
        for changed in [dict(required=[0, 1]), dict(known=[None, None, None, 5])]:
            req = dict(self.a["selection"], **changed)
            with self.assertRaisesRegex(ValueError, "Saved answer"):
                resolve_grid.check(self.root, dict(req, answer=self.a["digest"]))

    def test_integrity(self):
        for key in ["explanation", "source", "custom", "title", "statement", "status"]:
            guide = deepcopy(self.guide)
            guide["answers"][0][key] += " changed"
            with self.assertRaises(ValueError):
                answers.validate(guide)
        self.guide["answers"].append(self.a)
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            answers.validate(self.guide)

    def test_replay(self):
        with patch.object(resolve_grid, "run_comparison") as compile_script:
            request = self.a["selection"]
            with self.assertRaises(ValueError):
                resolve_grid.check(self.root, request, replay_answer=True)
            compile_script.assert_not_called()
            grid = self.guide["grid"]
            compile_script.return_value = dict(
                rows=grid["results"] + grid["probes"], statement="other", axioms=self.a["axioms"]
            )
            with self.assertRaisesRegex(ValueError, "Fresh Lean answer"):
                resolve_grid.check(self.root, request, True, replay_answer=True)
            self.assertEqual(compile_script.call_args.args[-2], self.a["source"])
