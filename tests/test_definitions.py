import copy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas.citation_links import citation_link, _fragment
from proof_atlas.citation_review import Index, compare_link
from proof_atlas.definition_review import changes, reachable
from proof_atlas.starter import init


def name(value):
    return dict(name=value, nameParts=[dict(str=value)])


def definition(key, ref):
    return dict(
        **name(key),
        universes=[],
        kind=[4, 4],
        children=[[], []],
        payloads=[name("Nat"), name(ref)],
        type=0,
        value=1,
    )


class Definitions(unittest.TestCase):
    def test_follow_cycles_exclude_proof_and_unused(self):
        statement = definition("claim", "unused")
        statement["payloads"][0] = name("first")
        catalog = {
            k: definition(k, v) for k, v in [("first", "second"), ("second", "first"), ("unused", "Nat")]
        }
        routes, other = reachable(statement, catalog)
        self.assertEqual(list(routes), ["first", "second"])
        self.assertEqual([row["route"] for row in routes["second"]], ["type", "value"])
        self.assertEqual(other, ["Nat"])
        catalog["first"]["nameParts"] = [dict(num="1")]
        with self.assertRaisesRegex(ValueError, "collision"):
            reachable(statement, catalog)

    def test_definition_change(self):
        old = {"first": definition("first", "second"), "second": definition("second", "old")}
        new = copy.deepcopy(old)
        new["second"]["payloads"][1] = name("new")
        before, after = changes(old, new)
        self.assertEqual(before["status"], "matched")
        self.assertEqual(after["differences"]["value"]["route"], "value")
        self.assertEqual(changes({}, new)[0]["status"], "added")
        self.assertEqual(changes(old, {})[0]["status"], "removed")

    def test_legacy_support_link_refused(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp) / "paper"
            init(root, example="weighing-modules")
            original = _fragment(Index(root).rows, 0, 4, 4, "type")
            pinned = citation_link(root, 0, 4, index=4)
            self.assertNotEqual(original, pinned)
            with self.assertRaisesRegex(ValueError, "original edition"):
                compare_link(root, root, original)
            support = next(iter(json.loads((root / "annotations.json").read_bytes())["lean_support"]))
            (root / "lean" / (support + ".lean")).write_text("changed")
            with self.assertRaisesRegex(ValueError, "support module"):
                citation_link(root, 0, 4, index=4)
