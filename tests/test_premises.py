"""Synthetic selection checks. No independent reviews are represented."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas.premise_map import premise_map
from proof_atlas.premises import check_premises
from proof_atlas.project import validate
from proof_atlas.replay import canonical, report_data, sha
from proof_atlas.starter import init
from proof_atlas.study import read_plan
from proof_atlas.roles import checked_roles, domains
import gzip


class PremiseTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name)
        root = base / "project"
        self.root = root
        init(root, example="replay")
        book = json.loads((root / "books.json").read_bytes())[0]
        self.items = book["claims"] + book["passages"]
        terms = json.loads((root / "atlas.json").read_bytes())
        packet = json.loads(gzip.decompress((root / "terms/0.gz").read_bytes()))
        obj = read_plan("replay")["reports"][0]
        row = obj["results"][0]
        inputs = [dict(**d, display="test", proposition=i >= 2) for i, d in enumerate(domains(packet))]
        row["inputs"] = checked_roles(packet, inputs, None, None)
        report = report_data("objects", obj["lean"], validate(root), terms, [row])
        self.report = base / "report.json"
        self.report.write_bytes(canonical(report))
        self.files = [base / "a.json", base / "b.json"]
        claim = next(i for i, item in enumerate(self.items) if 0 in item["ids"])
        self.context = dict(
            kind="premise",
            book=0,
            claim=claim,
            termIndex=0,
            route=inputs[2]["route"],
            article=book["file"],
            manuscript=book["sha"],
            statement=self.items[claim]["id"],
            declaration=terms[0]["name"],
            packet=terms[0]["sha"],
            report=sha(canonical(report)),
            domain="test",
            passage=-1,
            passageId=None,
            start=None,
            end=None,
            quote="",
        )
        self.prefix = "atlas-" + json.loads((root / "atlas.config.json").read_bytes())["key"] + "-v1/premise/"

    def note(self, context, status="No passage located", identifier="a"):
        key = self.prefix + sha(
            json.dumps(list(context.values()), ensure_ascii=False, separators=(",", ":")).encode()
        )
        return dict(
            **context,
            key=key,
            reviewer="Synthetic",
            status=status,
            id=identifier,
            date="test",
            reason="control",
        )

    def test_guide_is_separate_from_judgments(self):
        item = self.items[0]
        lines = (self.root / self.context["article"]).read_text().splitlines()
        entry = {k: self.context[k] for k in ("article", "statement", "declaration", "route", "domain")}
        entry.update(
            source=item["id"],
            start=item["line"],
            end=item["end"],
            quote="\n".join(lines[item["line"] - 1 : item["end"]]),
            explanation="Example",
            question="Why?",
        )

        def load(entries, report=self.context["report"]):
            self.files[0].write_text(json.dumps(dict(report=report, entries=entries)))
            return premise_map(self.root, report_file=self.report, guide=self.files[0])

        result = load([entry])
        self.assertEqual(result["counts"]["guided"], 1)
        self.assertEqual(result["counts"]["guided_inputs"], 1)
        self.assertEqual(result["counts"]["guided_ranges"], 1)
        self.assertEqual(result["counts"]["guided_elsewhere"], int(item["id"] != entry["statement"]))
        self.assertEqual(result["counts"]["unreviewed"], result["counts"]["placements"])
        for field in (
            "article",
            "statement",
            "declaration",
            "route",
            "domain",
            "source",
            "quote",
            "start",
            "end",
            "question",
        ):
            with self.subTest(field=field), self.assertRaises(ValueError):
                load([{**entry, field: "" if field == "question" else "changed"}])
        with self.assertRaises(ValueError):
            load([entry, entry])
        with self.assertRaises(ValueError):
            load([entry], "stale")

    def test_portable_guide(self):
        from zipfile import ZipFile
        from proof_atlas.project import pack, build

        item = self.items[0]
        lines = (self.root / self.context["article"]).read_text().splitlines()
        entry = {k: self.context[k] for k in ("article", "statement", "declaration", "route", "domain")}
        entry.update(
            source=item["id"],
            start=item["line"],
            end=item["end"],
            quote="\n".join(lines[item["line"] - 1 : item["end"]]),
            explanation="Example",
            question="Why?",
        )
        notes = dict(report=self.context["report"], entries=[entry])
        path = self.files[0]
        path.write_bytes(canonical(notes))
        base = self.root.parent
        with self.assertRaisesRegex(ValueError, "classified replay"):
            pack(self.root, base / "no.zip", guide=path)
        pack(self.root, base / "data.zip", report=self.report, guide=path)
        with ZipFile(base / "data.zip") as archive:
            archive.extractall(base / "attached")
        build(self.root, base / "site", report=self.report, guide=path)
        self.assertEqual(premise_map(base / "site"), premise_map(base / "attached"))
        self.assertEqual(premise_map(base / "site")["counts"]["guided"], 1)
        pack(base / "attached", base / "copy.zip", report=self.report)
        self.assertEqual((base / "data.zip").read_bytes(), (base / "copy.zip").read_bytes())
        with self.assertRaisesRegex(ValueError, "attached guide"):
            premise_map(base / "attached", guide=path)
        entry["reviewer"] = "synthetic"
        path.write_bytes(canonical(notes))
        with self.assertRaisesRegex(ValueError, "Unexpected guide fields"):
            pack(base / "attached", base / "private.zip", guide=path)
        del entry["reviewer"]
        entry["quote"] = "invented"
        config = base / "attached" / "atlas.config.json"
        data = json.loads(config.read_bytes())
        evidence = data["replayEvidence"]
        evidence["guide"] = canonical(notes).decode()
        config.write_bytes(canonical(data))
        with self.assertRaisesRegex(ValueError, "digest"):
            validate(base / "attached")
        evidence["guide_sha256"] = sha(canonical(notes))
        config.write_bytes(canonical(data))
        with self.assertRaisesRegex(ValueError, "mismatched guide"):
            validate(base / "attached")

    def test_missing_and_duplicate(self):
        note = self.note(self.context)
        self.files[0].write_text(json.dumps([note, dict(kind="article-evidence")]))
        result = check_premises(self.root, self.files[:1], self.report)
        self.assertEqual(result["skipped"], 1)
        self.assertFalse(result["selections"][0]["disagreement"])
        with self.assertRaisesRegex(ValueError, "Repeated"):
            check_premises(self.root, [self.files[0]] * 2, self.report)

    def test_recomputed_key_cannot_supply_a_different_origin(self):
        for change in (
            dict(termIndex=False),
            dict(route="type/domain"),
            dict(quote="invented"),
            dict(packet="new"),
            dict(manuscript="old"),
            dict(report="stale"),
        ):
            self.files[0].write_text(json.dumps([self.note(self.context | change)]))
            with self.assertRaises(ValueError):
                check_premises(self.root, self.files[:1], self.report)

    def test_coverage(self):
        empty = premise_map(self.root, report_file=self.report)
        self.assertGreater(empty["counts"]["placements"], 0)
        self.assertEqual(empty["counts"]["placements"], empty["counts"]["unreviewed"])
        item = self.items[0]
        lines = (self.root / self.context["article"]).read_text().splitlines()
        selections = [self.note(self.context)]
        for i in [0, 1]:
            x = self.items[i]
            context = self.context | dict(
                passage=i,
                passageId=x["id"],
                start=x["line"],
                end=x["end"],
                quote="\n".join(lines[x["line"] - 1 : x["end"]]),
            )
            selections.append(self.note(context, "Conflict", str(i)))
        self.files[0].write_text(json.dumps(selections))
        site = self.root.parent / "map"
        result = premise_map(self.root, self.files[:1], self.report, site)
        self.assertEqual(result["counts"]["unreviewed"], empty["counts"]["placements"] - 1)
        self.assertEqual(result["counts"]["different_excerpts"], 1)
        self.assertEqual(result["counts"]["missing_search"], 1)
        self.assertEqual(result["counts"]["disagreement"], 0)
        self.assertTrue((site / "reader/index.html").exists())
        with self.assertRaises(ValueError):
            premise_map(self.root, site=site, report_file=self.report)

    def test_multiple_exports(self):
        item = self.items[0]
        lines = (self.root / self.context["article"]).read_text().splitlines()
        context = self.context | dict(
            passage=0,
            passageId=item["id"],
            start=item["line"],
            end=item["end"],
            quote="\n".join(lines[item["line"] - 1 : item["end"]]),
        )
        for file, status in zip(self.files, ["Conflict", "Partial match"]):
            file.write_text(json.dumps([self.note(context, status, file.name)]))
        result = check_premises(self.root, self.files, self.report)
        self.assertTrue(result["selections"][0]["disagreement"])
        self.assertEqual(len(result["selections"][0]["notes"]), 2)
