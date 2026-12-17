import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class RepositoryChecks(unittest.TestCase):
    def test_documentation_integrity(self):
        result = subprocess.run([sys.executable, str(ROOT / "scripts" / "check_docs.py")],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_no_dollar_math_in_prose(self):
        for name in ("README.md", "CHARTER.md", "MATHEMATICAL_SETTING.md", "ROADMAP.md"):
            text = (ROOT / name).read_text(encoding="utf-8")
            self.assertNotIn("$$", text, name)


if __name__ == "__main__":
    unittest.main()
