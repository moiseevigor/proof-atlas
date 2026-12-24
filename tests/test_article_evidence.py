import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import manuscript, project, starter


class ArticleEvidenceTest(unittest.TestCase):
    def test_shared_source_edition(self):
        examples = Path(__file__).resolve().parents[1] / "examples"
        with tempfile.TemporaryDirectory() as directory:
            generated = Path(directory) / "generated"
            installed = Path(directory) / "installed"
            manuscript.annotate(examples / "echo.md", examples / "echo.json", generated)
            starter.init(installed, example="echo")
            self.assertEqual(project.validate(generated), project.validate(installed))
            book, = json.loads((installed / "books.json").read_text())
            self.assertEqual([list(c["cites"]) for c in book["claims"]], [[], ["0"], ["0"], ["1", "2"]])
            self.assertTrue(all(c["ids"] == [] for c in book["claims"]))
