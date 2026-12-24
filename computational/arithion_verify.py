#!/usr/bin/env python3
"""Second, independent verification of the stored defect polynomials, built on ARITHION.

For every level m and order k the stored polynomial P_{m,k}(c, s), c = cos(theta/2),
s = sin(theta/2), is compared with Delta_k(m) = Tr H^k - Tr H_C^k computed at 41 rational
points of the unit circle.

Why 41 points prove the equality.  Every entry of the operator is affine in (c, s), so for
k <= 20 both Delta_k(m) and P_{m,k} are trigonometric polynomials in theta/2 of degree at most
20.  A non-zero one has at most 40 zeros in a period.  Agreement at 41 distinct points of the
circle therefore gives equality at every angle.  (certify_closed_forms.py obtains the
polynomials by solving a linear system modulo primes; this script uses neither.)

Orientation.  On a flux edge the rotation U = c I - i s sigma_axis is the transport from the
endpoint with the lower vertex index to the one with the higher index, as in operators.py.  This
matters: from level 2 on, some faces list their flux edge in the opposite order, and following
the face order instead changes Delta_4.

What is taken from ARITHION (pinned revision, Apache-2.0):
  * every link matrix is an exact SU2Element over Q(i) (unitarity and determinant one are
    checked by ARITHION);
  * for each (level, order, point) the equality P(c, s) = Delta is written as a proof object of
    the Q-equality kernel v0.2, accepted by the primary checker and by the independent
    Fraction-based verifier; the SHA-256 digests are collected in a manifest.
The kernel certifies the arithmetic identity "P evaluated at the point equals this number".
It does not certify the computation of the trace, which is the Python code below.

Trace computation.  With n the common denominator of the point, n H has Gaussian-integer
entries, so everything is integer arithmetic.  Tr H^k = sum over vertices v of the diagonal
block of H^k at v.  H has quaternionic 2x2 blocks, so that block is a real multiple of the
identity and one spin column suffices: the block trace is 2 <H^a e, H^b e> with a + b = k.
The column H^a e_v only sees the ball of radius 10 around v; vertices with the same labelled
ball (same relative coordinates, degrees, link labels) are computed once.  The script compares
this method with dense ARITHION block matrices at the levels 1 and 2.
"""
import argparse
import hashlib
import importlib.util
import json
import os
import re
import sys
from fractions import Fraction
from pathlib import Path

from arithion.core import independent_proof_verifier_v2 as independent
from arithion.core import proof_kernel_v2 as kernel
from arithion.core.proof_object_v2 import dumps_proof, loads_proof
from arithion.domains.gaussian import GaussianRational as G
from arithion.domains.matrix import BlockMatrix, Matrix
from arithion.gauge.su2 import SU2Element

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = Path(os.environ.get("ET_PATH", ROOT / "external" / "Evgeny-Theorem"))
STORED = ROOT / "computational" / "data" / "exact_defect_polynomials.json"
LEAN_MODEL = ROOT / "computational" / "data" / "lean_model.json"
MANIFEST = ROOT / "computational" / "data" / "arithion_certificate.json"
ARITHION_REVISION = "57f6454d4caecd32f795beae703561c881d8bdf8"  # release v0.2.1
KMAX = 20
RADIUS = KMAX // 2
TRIPLES = ((3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29), (9, 40, 41))
# 41 distinct points (c, s) = (a / n, b / n); the signs and the swap give 8 points per triple.
POINTS = [(sx * x, sy * y, n) for a, b, n in TRIPLES for x, y in ((a, b), (b, a))
          for sx in (1, -1) for sy in (1, -1)][:2 * KMAX + 1]


def load_builder():
    spec = importlib.util.spec_from_file_location("sg_graph", UPSTREAM / "src" / "graph" / "sg_graph.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.sg_tree_graph_with_faces


def graph_of(level, build):
    """Integer-lattice vertices, edges and ordered flux edges; equal to the Lean export for m <= 5."""
    vertices, edges, faces = build(level)
    scale = 2 ** level
    verts = []
    for x, y in vertices:
        ix, iy = round(x * scale), round(y * scale)
        if ix != x * scale or iy != y * scale:
            raise AssertionError("vertex off the dyadic lattice")
        verts.append((ix, iy))
    # Orientation convention of operators.py: U sits on (lower index -> higher index).
    flux = [tuple(sorted((f[0], f[1]))) for f in faces]
    for entry in json.loads(LEAN_MODEL.read_text(encoding="utf-8")):
        if entry["m"] != level:
            continue
        lean_edges = {frozenset((tuple(a), tuple(b))) for a, b in entry["edges"]}
        lean_flux = [frozenset((tuple(a), tuple(b))) for a, b in entry["flux"]]
        if verts != [tuple(p) for p in entry["vertices"]]:
            raise AssertionError("vertex order differs from the Lean model")
        if {frozenset((verts[i], verts[j])) for i, j in edges} != lean_edges:
            raise AssertionError("edge set differs from the Lean model")
        if [frozenset((verts[i], verts[j])) for i, j in flux] != lean_flux:
            raise AssertionError("flux edges differ from the Lean model")
    return verts, edges, flux


def link_element(axis, c, s):
    """c I - i s sigma_axis as an ARITHION SU2Element."""
    if axis == 0:
        rows = ((G(c), G(0, -s)), (G(0, -s), G(c)))
    elif axis == 1:
        rows = ((G(c), G(-s)), (G(s), G(c)))
    else:
        rows = ((G(c, -s), G(0)), (G(0), G(c, s)))
    return SU2Element(Matrix(rows))


def scaled(value, n):
    re_, im_ = value.real * n, value.imag * n
    if re_.denominator != 1 or im_.denominator != 1:
        raise AssertionError("n * entry is not a Gaussian integer")
    return int(re_), int(im_)


def link_table(a, b, n, commuting):
    """code -> (u00, u01, u10, u11) of n U (code > 0) or n U^dagger (code < 0); code 0 is n I."""
    def flat(m):
        return tuple(scaled(m[i][j], n) for i in range(2) for j in range(2))
    table = {0: flat(SU2Element.identity().matrix)}
    for axis in range(3):
        u = link_element(2 if commuting else axis, Fraction(a, n), Fraction(b, n))
        table[axis + 1] = flat(u.matrix)
        table[-axis - 1] = flat(u.inverse().matrix)
    return table


def ball_types(verts, edges, flux):
    """Group the vertices by their labelled ball of radius RADIUS; return {type: multiplicity}."""
    adj = [dict() for _ in verts]
    for x, y in edges:
        adj[x][y] = adj[y][x] = 0
    for i, (x, y) in enumerate(flux):
        adj[x][y], adj[y][x] = i % 3 + 1, -(i % 3 + 1)
    types = {}
    for v, (vx, vy) in enumerate(verts):
        dist, order = {v: 0}, [v]
        for x in order:
            if dist[x] < RADIUS:
                for y in adj[x]:
                    if y not in dist:
                        dist[y] = dist[x] + 1
                        order.append(y)
        # canonical order: by distance, then by relative position
        order.sort(key=lambda x: (dist[x], verts[x][0] - vx, verts[x][1] - vy))
        index = {x: i for i, x in enumerate(order)}
        key = tuple(
            (dist[x], verts[x][0] - vx, verts[x][1] - vy, len(adj[x]),
             tuple(sorted((index[y], code) for y, code in adj[x].items() if y in index)))
            for x in order
        )
        types[key] = types.get(key, 0) + 1
    return types


def diagonal_blocks(key, table, n):
    """Block traces of (n H)^k at the centre of a ball, k = 1..KMAX."""
    zero = (0, 0, 0, 0)  # (re0, im0, re1, im1)
    degrees = [row[3] for row in key]
    rows = [[(y, table[code]) for y, code in row[4]] for row in key]
    size = len(key)
    reach = [sum(1 for row in key if row[0] <= r) for r in range(RADIUS + 1)]
    vector = [zero] * size
    vector[0] = (1, 0, 0, 0)
    columns = [vector]
    for step in range(1, RADIUS + 1):
        new = [zero] * size
        for x in range(reach[step]):
            d = n * degrees[x]
            r0, i0, r1, i1 = vector[x]
            r0, i0, r1, i1 = d * r0, d * i0, d * r1, d * i1
            for y, ((ar, ai), (br, bi), (cr, ci), (er, ei)) in rows[x]:
                p, q, r, t = vector[y]
                if p or q or r or t:
                    r0 -= ar * p - ai * q + br * r - bi * t
                    i0 -= ar * q + ai * p + br * t + bi * r
                    r1 -= cr * p - ci * q + er * r - ei * t
                    i1 -= cr * q + ci * p + er * t + ei * r
            new[x] = (r0, i0, r1, i1)
        vector = new
        columns.append(vector)
    out = {}
    for k in range(1, KMAX + 1):
        left, right = columns[(k + 1) // 2], columns[k // 2]
        out[k] = 2 * sum(u[0] * w[0] + u[1] * w[1] + u[2] * w[2] + u[3] * w[3]
                         for u, w in zip(left, right))
    return out


def defects(types, point):
    """Exact Delta_k at the point for k = 1..KMAX, as Fractions."""
    a, b, n = point
    total = {k: 0 for k in range(1, KMAX + 1)}
    for commuting, sign in ((False, 1), (True, -1)):
        table = link_table(a, b, n, commuting)
        for key, count in types.items():
            for k, value in diagonal_blocks(key, table, n).items():
                total[k] += sign * count * value
    return {k: Fraction(v, n ** k) for k, v in total.items()}


def dense_defects(verts, edges, flux, point, kmax):
    """Reference computation with dense ARITHION block matrices over Q(i) (small levels only)."""
    a, b, n = point
    c, s = Fraction(a, n), Fraction(b, n)
    size = len(verts)

    def traces(commuting):
        zero = Matrix(((G(0), G(0)), (G(0), G(0))))
        blocks = [[zero] * size for _ in range(size)]
        degree = [0] * size
        links = {}
        for x, y in edges:
            degree[x] += 1
            degree[y] += 1
            links[frozenset((x, y))] = (x, y, SU2Element.identity())
        for i, (x, y) in enumerate(flux):
            links[frozenset((x, y))] = (x, y, link_element(2 if commuting else i % 3, c, s))
        for x in range(size):
            blocks[x][x] = Matrix(((G(degree[x]), G(0)), (G(0), G(degree[x]))))
        for x, y, u in links.values():
            blocks[x][y] = Matrix([[-v for v in row] for row in u.matrix.data])
            blocks[y][x] = Matrix([[-v for v in row] for row in u.inverse().matrix.data])
        h = BlockMatrix(blocks).flatten()
        power, out = h, {}
        for k in range(1, kmax + 1):
            trace = power.trace()
            if trace.imag != 0:
                raise AssertionError("trace is not real")
            out[k] = trace.real
            if k < kmax:
                power = power @ h
        return out

    left, right = traces(False), traces(True)
    return {k: left[k] - right[k] for k in left}


TERM = re.compile(r"([+-])(\d+)((?:\*[cs](?:\^\d+)?)*)")


def parse_polynomial(text):
    """'256*c*s^3 - 4*s^2' -> {(power of c, power of s): coefficient}; rejects anything else."""
    compact = text.replace(" ", "")
    if compact == "0":
        return {}
    if not compact.startswith("-"):
        compact = "+" + compact
    poly, position = {}, 0
    for match in TERM.finditer(compact):
        if match.start() != position:
            break
        position = match.end()
        sign, coefficient, factors = match.groups()
        power = {"c": 0, "s": 0}
        for name, exponent in re.findall(r"([cs])(?:\^(\d+))?", factors):
            power[name] += int(exponent or 1)
        key = (power["c"], power["s"])
        poly[key] = poly.get(key, 0) + int(sign + coefficient)
    if position != len(compact):
        raise ValueError(f"unreadable polynomial near: {compact[position:position + 40]!r}")
    return poly


def certificate(poly, point, value):
    """Proof object for P(c, s) = value; returns its SHA-256 digest or raises."""
    a, b, n = point

    def const(x):
        return kernel.QConst(kernel.Rational(x.numerator, x.denominator))

    c, s = const(Fraction(a, n)), const(Fraction(b, n))

    def horner(c_power):
        acc = const(Fraction(0))
        for j in range(max((j for _, j in poly), default=0), -1, -1):
            acc = kernel.QAdd(kernel.QMul(acc, s), const(Fraction(poly.get((c_power, j), 0))))
        return acc

    if any(e > 1 or e + j > KMAX for e, j in poly):
        raise ValueError("stored polynomial is outside the degree bound of the argument")
    expression = kernel.QAdd(horner(0), kernel.QMul(c, horner(1)))
    normal = kernel.Rational(value.numerator, value.denominator)
    data = dumps_proof(kernel.ProofContext((), ()),
                       kernel.Normalize(expression, kernel.QConst(normal), normal))
    first = loads_proof(data)
    second = independent.verify_proof_bytes(data)
    if first.is_conditional or second.is_conditional or first.digest_sha256 != second.digest_sha256:
        raise AssertionError("the two verifiers disagree")
    return first.digest_sha256


def verify_level(level, stored, build):
    verts, edges, flux = graph_of(level, build)
    types = ball_types(verts, edges, flux)
    if level <= 2:  # the fast method against dense ARITHION matrices
        point, order = POINTS[0], 8 if level == 1 else 6
        dense = dense_defects(verts, edges, flux, point, order)
        fast = defects(types, point)
        if any(dense[k] != fast[k] for k in dense):
            raise AssertionError("fast and dense computations differ")
    polys = {k: parse_polynomial(stored[str(level)][str(k)]) for k in range(4, KMAX + 1)}
    digests = {k: [] for k in polys}
    for point in POINTS:
        values = defects(types, point)
        if any(values[k] != 0 for k in (1, 2, 3)):
            raise AssertionError("a defect of order 1, 2 or 3 is not zero")
        for k, poly in polys.items():
            digests[k].append(certificate(poly, point, values[k]))
    print(f"m={level}: {len(verts)} vertices, {len(types)} ball types; "
          f"k=4..{KMAX} equal at {len(POINTS)} points; {17 * len(POINTS)} proof objects accepted",
          flush=True)
    return {str(k): hashlib.sha256("".join(v).encode("ascii")).hexdigest() for k, v in digests.items()}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("levels", nargs="*", type=int, default=[1, 2, 3, 4, 5, 6])
    parser.add_argument("--write", action="store_true", help="write the manifest (all six levels)")
    args = parser.parse_args()
    if not set(args.levels) <= set(range(1, 7)):
        parser.error("levels are 1..6")
    if args.write and sorted(args.levels) != [1, 2, 3, 4, 5, 6]:
        parser.error("--write needs all six levels")
    if len({(Fraction(a, n), Fraction(b, n)) for a, b, n in POINTS}) != 2 * KMAX + 1 or any(
            a * a + b * b != n * n for a, b, n in POINTS):
        raise AssertionError("bad set of points")
    stored = json.loads(STORED.read_text(encoding="utf-8"))["polynomials"]
    build = load_builder()
    result = {str(m): verify_level(m, stored, build) for m in args.levels}
    if args.write:
        document = {
            "description": "SHA-256 over the concatenated proof-object digests, per level and order, "
                           "in the order of the points. Regenerate with computational/arithion_verify.py.",
            "arithion_revision": ARITHION_REVISION,
            "points": [list(p) for p in POINTS],
            "levels": result,
        }
        MANIFEST.write_text(json.dumps(document, indent=1) + "\n", encoding="utf-8")
        print("manifest written")
    else:
        recorded = json.loads(MANIFEST.read_text(encoding="utf-8"))["levels"]
        if any(recorded[m] != value for m, value in result.items()):
            print("MISMATCH with the recorded manifest")
            return 1
        print("manifest digests reproduced")
    return 0


if __name__ == "__main__":
    sys.exit(main())
