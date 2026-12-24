import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import build_site  # noqa: E402


class Site(unittest.TestCase):
    def test_committed_site_matches_the_data(self):
        for name, text in build_site.build().items():
            self.assertEqual((ROOT / "docs" / name).read_text(encoding="utf-8"), text, name)
