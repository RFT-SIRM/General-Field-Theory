"""Negative and positive controls for computational/arithion_verify.py.

Skipped when ARITHION or the pinned Evgeny-Theorem checkout is absent.
"""
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "computational"))

try:
    import arithion_verify as V
    BUILD = V.load_builder()
except (ImportError, FileNotFoundError):
    V = BUILD = None


@unittest.skipIf(V is None, "ARITHION or the Evgeny-Theorem checkout is not available")
class ArithionVerification(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.stored = json.loads(V.STORED.read_text(encoding="utf-8"))["polynomials"]
        cls.graph = V.graph_of(2, BUILD)
        cls.point = V.POINTS[0]
        cls.values = V.defects(V.ball_types(*cls.graph), cls.point)

    def test_fast_method_equals_dense_arithion_matrices(self):
        dense = V.dense_defects(*self.graph, self.point, 6)
        self.assertEqual(dense, {k: self.values[k] for k in dense})

    def test_stored_polynomial_is_accepted(self):
        poly = V.parse_polynomial(self.stored["2"]["4"])
        self.assertEqual(len(V.certificate(poly, self.point, self.values[4])), 64)

    def test_changed_coefficient_is_rejected(self):
        poly = V.parse_polynomial(self.stored["2"]["20"])
        key = max(poly)
        poly[key] += 1
        with self.assertRaises(ValueError):
            V.certificate(poly, self.point, self.values[20])

    def test_face_order_orientation_gives_another_defect(self):
        verts, edges, flux = self.graph
        faces = BUILD(2)[2]
        by_face = [(f[0], f[1]) for f in faces]
        self.assertNotEqual(by_face, flux)
        other = V.defects(V.ball_types(verts, edges, by_face), self.point)
        self.assertNotEqual(other[4], self.values[4])

    def test_parser_rejects_foreign_text(self):
        for text in ("4*x^2", "s^2", "4*s^2 + 1/2", "__import__('os')"):
            with self.assertRaises(ValueError):
                V.parse_polynomial(text)


if __name__ == "__main__":
    unittest.main()
