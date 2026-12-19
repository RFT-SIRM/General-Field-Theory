#!/usr/bin/env python3
"""Exact defect polynomials: Delta_k(m) as polynomials in s = sin(theta/2), c = cos(theta/2).

Delta_k(m) = Tr H^k - Tr H_C^k is, for each level m, a polynomial of degree <= k in (c, s) with
integer coefficients; modulo c^2 + s^2 = 1 it is a combination of s^j and c s^j. The traces are
computed exactly at rational points (c, s) = (a/n, b/n) of the unit circle, with integer
arithmetic modulo several primes p = 1 (mod 4) (i is a square root of -1 modulo p) and the
Chinese remainder theorem; the polynomial is then solved for over the rationals from more
points than unknowns, so that the solution is checked for consistency.
"""
import itertools
import os
import sys
from fractions import Fraction
from math import prod
from pathlib import Path

import numpy as np
import sympy

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = Path(os.environ.get("ET_PATH", ROOT / "external" / "Evgeny-Theorem"))
sys.path[:0] = [str(UPSTREAM / "src"), str(UPSTREAM)]
from graph.sg_graph import sg_tree_graph_with_faces  # noqa: E402

TRIPLES = ((3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29))
S, C = sympy.symbols("s c")


def circle_points(n_triples):
    pts = []
    for a, b, n in TRIPLES[:n_triples]:
        for x, y in ((a, b), (b, a)):
            for sx, sy in itertools.product((1, -1), repeat=2):
                pts.append((sx * x, sy * y, n))  # (c, s) = (x / n, y / n)
    return pts


def primes_1_mod_4(count, start=1 << 20):
    out, p = [], start
    while len(out) < count:
        p = sympy.prevprime(p)
        if p % 4 == 1:
            out.append(p)
    return out


def sqrt_minus_one(p):
    for g in range(2, 100):
        r = pow(g, (p - 1) // 4, p)
        if r * r % p == p - 1:
            return r
    raise RuntimeError("no square root of -1")


def edge_matrix(axis, a, b):
    """n * (c I - i s sigma_axis) as 2 x 2 array of (re, im) pairs; (c, s) = (a, b) / n."""
    if axis == 0:
        return [[(a, 0), (0, -b)], [(0, -b), (a, 0)]]
    if axis == 1:
        return [[(a, 0), (-b, 0)], [(b, 0), (a, 0)]]
    return [[(a, -b), (0, 0)], [(0, 0), (a, b)]]


def adjoint(u):
    return [[(u[k][j][0], -u[k][j][1]) for k in range(2)] for j in range(2)]


def build_modular(graph, a, b, n, commuting, p, imag):
    vertices, edges, faces = graph
    nv = len(vertices)
    deg = [0] * nv
    for x, y in edges:
        deg[x] += 1
        deg[y] += 1
    ident = [[(n, 0), (0, 0)], [(0, 0), (n, 0)]]
    u_of = {tuple(sorted(e)): ident for e in edges}
    for i, (x, y, _z) in enumerate(faces):
        u_of[tuple(sorted((x, y)))] = edge_matrix(2 if commuting else i % 3, a, b)
    h = np.zeros((2 * nv, 2 * nv), dtype=np.int64)

    def put(r0, c0, mat, sign):
        for j in range(2):
            for k in range(2):
                re, im = mat[j][k]
                h[r0 + j, c0 + k] = (h[r0 + j, c0 + k] + sign * (re + im * imag)) % p

    for x in range(nv):
        put(2 * x, 2 * x, [[(n * deg[x], 0), (0, 0)], [(0, 0), (n * deg[x], 0)]], 1)
    for (x, y), u in u_of.items():
        put(2 * x, 2 * y, u, -1)
        put(2 * y, 2 * x, adjoint(u), -1)
    return h


def traces_mod(h, p, kmax):
    # Entries are integers below p < 2^20 held in float64: every product sum below 2^53 is exact
    # as long as the dimension is at most 2190, so BLAS can be used.
    assert h.shape[0] <= 2190
    half = (kmax + 1) // 2
    hf = h.astype(np.float64)
    powers = [None, hf]
    for _ in range(2, half + 1):
        powers.append(np.fmod(powers[-1] @ hf, p))
    out = {}
    for k in range(1, kmax + 1):
        i, j = (k + 1) // 2, k // 2
        if j == 0:
            out[k] = int(np.fmod(np.trace(powers[i]), p))
        else:
            prod_ = np.fmod(powers[i] * powers[j].T, p)
            out[k] = int(prod_.astype(np.int64).sum() % p)
    return out


def crt_symmetric(residues, moduli):
    mod = prod(moduli)
    x = 0
    for r, q in zip(residues, moduli):
        m = mod // q
        x += r * m * pow(m, -1, q)
    x %= mod
    return x - mod if x > mod // 2 else x


def defect_values(level, kmax, points):
    """Exact values n^k * Delta_k(level) at every point, for k = 1..kmax."""
    graph = sg_tree_graph_with_faces(level)
    dim = 2 * len(graph[0])
    n_max = max(n for _a, _b, n in points)
    bound = 4 * dim * (8 * n_max) ** kmax
    count = 1
    while (1 << 20) ** count < 2 * bound:
        count += 1
    primes = primes_1_mod_4(count)
    values = {pt: {} for pt in points}
    for p in primes:
        imag = sqrt_minus_one(p)
        for pt in points:
            a, b, n = pt
            t = traces_mod(build_modular(graph, a, b, n, False, p, imag), p, kmax)
            tc = traces_mod(build_modular(graph, a, b, n, True, p, imag), p, kmax)
            for k in range(1, kmax + 1):
                values[pt].setdefault(k, []).append((t[k] - tc[k]) % p)
    return {pt: {k: crt_symmetric(values[pt][k], primes) for k in range(1, kmax + 1)} for pt in points}


def solve_polynomial(k, exact_values, points):
    """Delta_k = s^2 Q with Q in the span of s^j (j <= k - 2) and c s^j (j <= k - 3): solve for Q."""
    monomials = [(0, j) for j in range(0, k - 1)] + [(1, j) for j in range(0, k - 2)]
    if not monomials:
        assert all(exact_values[pt][k] == 0 for pt in points), "a defect of order 1 is not zero"
        return sympy.Integer(0)
    rows, rhs = [], []
    for pt in points:
        a, b, n = pt
        cval, sval = Fraction(a, n), Fraction(b, n)
        rows.append([sympy.Rational((cval ** e * sval ** j).numerator, (cval ** e * sval ** j).denominator)
                     for e, j in monomials])
        rhs.append(sympy.Rational(exact_values[pt][k], n ** k) / sympy.Rational(sval.numerator, sval.denominator) ** 2)
    matrix = sympy.Matrix(rows)
    solution, params = matrix.gauss_jordan_solve(sympy.Matrix(rhs))
    assert params.shape[0] == 0, "polynomial is not determined by the points"
    poly = S ** 2 * sum(coef * C ** e * S ** j for coef, (e, j) in zip(solution, monomials))
    return sympy.expand(poly)


def defect_polynomials(level, kmax, n_triples=None):
    if n_triples is None:
        n_triples = 3 if kmax <= 8 else (4 if kmax <= 12 else 5)
    points = circle_points(n_triples)
    values = defect_values(level, kmax, points)
    return {k: solve_polynomial(k, values, points) for k in range(1, kmax + 1)}


def reduce_circle(expr):
    """Normal form modulo c^2 + s^2 = 1: powers of c at most 1."""
    expr = sympy.expand(expr)
    return sympy.expand(sympy.rem(sympy.Poly(expr, C), sympy.Poly(C ** 2 - 1 + S ** 2, C)).as_expr())


if __name__ == "__main__":
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    levels = [int(x) for x in sys.argv[2:]] or [1, 2, 3, 4]
    for m in levels:
        polys = defect_polynomials(m, kmax)
        for k in range(1, kmax + 1):
            print(f"m={m} k={k}: Delta = {sympy.factor(polys[k])}", flush=True)
