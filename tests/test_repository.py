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

    def test_no_build_artifacts_are_tracked(self):
        result = subprocess.run(["git", "-C", str(ROOT), "ls-files", "--stage"],
                                capture_output=True, text=True, check=True)
        for line in result.stdout.splitlines():
            meta, path = line.split("\t", 1)
            self.assertFalse(meta.startswith("160000"), f"embedded repository tracked: {path}")
            parts = path.split("/")
            self.assertNotIn(".lake", parts, path)
            self.assertNotEqual(parts[-1], ".DS_Store", path)


if __name__ == "__main__":
    unittest.main()
