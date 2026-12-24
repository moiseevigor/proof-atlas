"""Exercise the local consent boundary without a key or network."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch

import suggest


class SuggestionTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        plan = Path(directory.name) / "plan.json"
        plan.write_text(json.dumps({"statements": [
            {"title": "first", "excerpt": "excluded"},
            {"title": "second", "excerpt": "selected"},
        ]}))
        self.output = plan.with_name("review.json")
        self.provider = Mock()
        self.provider.OpenAI.return_value.responses.create.return_value.output_text = "review"
        for context in (
            patch("sys.argv", ["suggest.py", str(plan), str(self.output)]),
            patch.dict("sys.modules", {"openai": self.provider}),
            patch("builtins.print"),
        ):
            context.start()
            self.addCleanup(context.stop)

    def test_cancel_before_key_prompt(self):
        with patch("builtins.input", side_effect=["2", "model", "no"]), patch("getpass.getpass") as key:
            suggest.main()
        key.assert_not_called()
        self.provider.OpenAI.assert_not_called()
        self.assertFalse(self.output.exists())

    def test_send_only_selected_text(self):
        with patch("builtins.input", side_effect=["2", "model", "SEND"]), patch("getpass.getpass", return_value="placeholder"):
            suggest.main()
        request = self.provider.OpenAI.return_value.responses.create.call_args.kwargs
        self.assertEqual(json.loads(request["input"]), ["selected"])
        self.assertIs(request["store"], False)
        result = self.output.read_text()
        self.assertEqual(json.loads(result)["status"], "unverified suggestions")
        self.assertNotIn("placeholder", result)
        self.assertNotIn("excluded", result)


if __name__ == "__main__":
    unittest.main()
