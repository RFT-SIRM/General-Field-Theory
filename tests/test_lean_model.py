"""The exported Lean graph model agrees with the pinned Python graph builder.

Needs the pinned Evgeny-Theorem checkout in external/Evgeny-Theorem and the
export computational/data/lean_model.json; skipped without them.
"""
import importlib.util
import json
import os
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
UPSTREAM = os.environ.get("ET_PATH", os.path.join(ROOT, "external", "Evgeny-Theorem"))
DATA = os.path.join(ROOT, "computational", "data", "lean_model.json")
SCRIPT = os.path.join(ROOT, "computational", "check_lean_model.py")


@unittest.skipUnless(
    os.path.isdir(UPSTREAM) and os.path.isfile(DATA),
    "pinned Evgeny-Theorem checkout or the Lean export is not present",
)
class LeanModelAgreement(unittest.TestCase):
    def test_export_matches_python_builder(self):
        os.environ["ET_PATH"] = UPSTREAM
        spec = importlib.util.spec_from_file_location("check_lean_model", SCRIPT)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        build = module.load_builder()
        with open(DATA, encoding="utf-8") as handle:
            data = json.load(handle)
        self.assertGreaterEqual(len(data), 1)
        for entry in data:
            self.assertEqual(module.compare_level(entry, build), [], msg=f"level {entry['m']}")


if __name__ == "__main__":
    unittest.main()
