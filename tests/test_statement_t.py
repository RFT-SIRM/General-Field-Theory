"""Geometric check behind Statement T (LOW_ORDER_DEFECTS.md, Theorem 3).

Needs the pinned Evgeny-Theorem checkout in external/Evgeny-Theorem and is
skipped without it.
"""
import collections
import itertools
import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
UPSTREAM = os.path.join(ROOT, "external", "Evgeny-Theorem")
TOL = 1e-8


def direction(p, q, h):
    dx = (q[0] - p[0]) / h
    dy = (q[1] - p[1]) / h
    ix, iy = round(dx), round(dy)
    assert abs(dx - ix) < TOL and abs(dy - iy) < TOL, "edge is not a lattice step"
    if (ix, iy) in ((1, 0), (-1, 0)):
        return "H"
    if (ix, iy) in ((0, 1), (0, -1)):
        return "V"
    if (ix, iy) in ((1, -1), (-1, 1)):
        return "D"
    raise AssertionError(f"unexpected edge vector {(ix, iy)}")


@unittest.skipUnless(os.path.isdir(UPSTREAM), "pinned Evgeny-Theorem checkout is not present")
class StatementTGeometry(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, UPSTREAM)
        from src.graph.sg_graph import sg_tree_graph_with_faces

        cls.build = staticmethod(sg_tree_graph_with_faces)

    @classmethod
    def tearDownClass(cls):
        sys.path.remove(UPSTREAM)

    def test_flux_edges_are_the_horizontal_edges(self):
        for m in range(1, 6):
            vertices, edges, faces = self.build(m)
            h = 2.0 ** (-m)
            flux = {tuple(sorted(f[:2])) for f in faces}
            horizontal = {
                tuple(sorted(e))
                for e in edges
                if direction(vertices[e[0]], vertices[e[1]], h) == "H"
            }
            self.assertEqual(flux, horizontal)
            self.assertEqual(len(flux), 3 ** m)

    def test_every_triangle_has_one_edge_per_direction(self):
        for m in range(1, 6):
            vertices, edges, _faces = self.build(m)
            h = 2.0 ** (-m)
            adjacent = collections.defaultdict(set)
            for a, b in edges:
                adjacent[a].add(b)
                adjacent[b].add(a)
            triangles = {
                frozenset((a, b, c)) for a, b in edges for c in adjacent[a] & adjacent[b]
            }
            self.assertEqual(len(triangles), 3 ** m + 3 ** (m - 1))
            for t in triangles:
                kinds = sorted(
                    direction(vertices[x], vertices[y], h)
                    for x, y in itertools.combinations(sorted(t), 2)
                )
                self.assertEqual(kinds, ["D", "H", "V"])


if __name__ == "__main__":
    unittest.main()
