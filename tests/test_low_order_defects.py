"""Theorem 1 of LOW_ORDER_DEFECTS.md on random graphs and random unitary connections."""
import itertools
import unittest

import numpy as np


def random_unitary(rng):
    q, _ = np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)))
    return q


def rotation(phi, axis):
    sig = [np.array([[0, 1], [1, 0]], dtype=complex),
           np.array([[0, -1j], [1j, 0]], dtype=complex),
           np.array([[1, 0], [0, -1]], dtype=complex)]
    return np.cos(phi) * np.eye(2) - 1j * np.sin(phi) * sig[axis]


def block_matrix(n, edges, link):
    a = np.zeros((2 * n, 2 * n), dtype=complex)
    for (u, v) in edges:
        a[2 * u:2 * u + 2, 2 * v:2 * v + 2] = link[(u, v)]
        a[2 * v:2 * v + 2, 2 * u:2 * u + 2] = link[(u, v)].conj().T
    return a


def build(n, edges, link, degrees_or_d):
    d = np.kron(np.diag(degrees_or_d), np.eye(2))
    return d - block_matrix(n, edges, link), block_matrix(n, edges, link)


def trace_power(m, k):
    return np.trace(np.linalg.matrix_power(m, k)).real


class LowOrderDefects(unittest.TestCase):
    def setUp(self):
        self.rng = np.random.default_rng(7)
        self.n = 7
        pairs = list(itertools.combinations(range(self.n), 2))
        keep = self.rng.random(len(pairs)) < 0.6
        self.edges = [p for p, k in zip(pairs, keep) if k]

    def random_link(self):
        return {e: random_unitary(self.rng) for e in self.edges}

    def test_first_two_defects_vanish_for_any_unitary_connections(self):
        d = self.rng.normal(size=self.n)
        h1, _ = build(self.n, self.edges, self.random_link(), d)
        h2, _ = build(self.n, self.edges, self.random_link(), d)
        self.assertLess(abs(trace_power(h1, 1) - trace_power(h2, 1)), 1e-10)
        self.assertLess(abs(trace_power(h1, 2) - trace_power(h2, 2)), 1e-10)

    def test_third_defect_equals_minus_the_difference_of_tr_a_cubed(self):
        d = self.rng.normal(size=self.n)
        h1, a1 = build(self.n, self.edges, self.random_link(), d)
        h2, a2 = build(self.n, self.edges, self.random_link(), d)
        delta3 = trace_power(h1, 3) - trace_power(h2, 3)
        self.assertAlmostEqual(delta3, -(trace_power(a1, 3) - trace_power(a2, 3)), places=9)

    def test_tr_a_cubed_is_six_times_the_sum_over_triangles(self):
        link = self.random_link()
        _, a = build(self.n, self.edges, link, np.zeros(self.n))

        def u(x, y):
            return link[(x, y)] if (x, y) in link else link[(y, x)].conj().T

        edge_set = set(self.edges) | {(y, x) for x, y in self.edges}
        total = 0.0
        for x, y, z in itertools.combinations(range(self.n), 3):
            if {(x, y), (y, z), (z, x)} <= edge_set:
                total += np.trace(u(x, y) @ u(y, z) @ u(z, x)).real
        self.assertAlmostEqual(trace_power(a, 3), 6 * total, places=9)

    def test_one_rotation_per_triangle_gives_zero_third_defect(self):
        phi = 0.9
        edges = [(0, 1), (1, 2), (0, 2)]
        d = np.array([0.3, 1.1, -0.4])
        results = []
        for axis in range(3):
            link = {(0, 1): rotation(phi, axis), (1, 2): np.eye(2, dtype=complex), (0, 2): np.eye(2, dtype=complex)}
            h, _ = build(3, edges, link, d)
            results.append(trace_power(h, 3))
        self.assertAlmostEqual(results[0], results[1], places=10)
        self.assertAlmostEqual(results[0], results[2], places=10)

    def test_two_rotations_per_triangle_can_give_nonzero_third_defect(self):
        phi = 0.9
        edges = [(0, 1), (1, 2), (0, 2)]
        d = np.zeros(3)
        same = {(0, 1): rotation(phi, 2), (1, 2): rotation(phi, 2), (0, 2): np.eye(2, dtype=complex)}
        different = {(0, 1): rotation(phi, 0), (1, 2): rotation(phi, 2), (0, 2): np.eye(2, dtype=complex)}
        h1, _ = build(3, edges, same, d)
        h2, _ = build(3, edges, different, d)
        self.assertGreater(abs(trace_power(h1, 3) - trace_power(h2, 3)), 1e-3)


if __name__ == "__main__":
    unittest.main()
