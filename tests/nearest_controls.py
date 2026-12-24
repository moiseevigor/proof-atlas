"""Check tie winners and failures against the actual rule in the archived edition."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from proof_atlas.starter import init


def main():
    with TemporaryDirectory() as tmp:
        folder = Path(tmp) / "article"
        init(folder, example="nearest")
        root = folder / "lean"
        source = (root / "Interval0.lean").read_text()
        examples = [
            ("0.5", "11/20", True, False, False),
            ("0.6", "11/20", True, False, True),
            ("0.5", "9/20", True, False, False),
            ("0.4", "9/20", True, False, True),
            ("0.5", "11/20", False, False, True),
            ("0.50", "101/200", True, False, True),
            ("-0.5", "-(11/20)", True, False, False),
            ("-0.6", "-(11/20)", True, False, True),
            ("0.0", "-(1/100)", True, False, True),
            ("0.0", "-(1/100)", True, True, False),
            ("-0.0", "0", True, True, True),
            ("-1", "-1", True, True, False),
            ("bad", "0", False, False, False),
        ]
        for text, x, even, width, ok in examples:
            test = f'Printed.reported "{text}" {str(even).lower()} {str(width).lower()} ({x} : Rat)'
            parsed = (
                "none"
                if text == "bad"
                else f"some ({str(text.startswith('-') and int(text.replace('.','')) != 0).lower()},{int(text.replace('.','').lstrip('-'))},{10**len(text.partition('.')[2])})"
            )
            source += f"\nexample : {'' if ok else '¬ '}{test} := by\n  rw [← reportingRule]\n  simp [Printed.band, show Printed.parse \"{text}\" = {parsed} by rfl] <;> decide +kernel\n"

        (root / "Controls.lean").write_text(source)
        result = subprocess.run(
            ["lean", "Controls.lean"], cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
        )
        if result.returncode:
            raise ValueError(result.stdout[:1000])
        print(len(examples), "rational controls passed")


if __name__ == "__main__":
    main()
