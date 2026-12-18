#!/usr/bin/env python3
"""Check the locality argument behind the level recurrence (LEVEL_RECURRENCE.md).

For r = floor(k / 2) and a vertex x, the diagonal block (H^k)_xx depends only on the
decorated ball of radius r around x. This script verifies, for k = 4..12 and two angles:

  (a) locality: if x is a vertex of SG(m) at distance > r from the three corners, its defect
      delta_k(x) = tr(H^k)_xx - tr(H_C^k)_xx is the same in each of the three copies of SG(m)
      inside SG(m + 1), although one flux edge of the third copy has the opposite orientation;
  (b) the identity D_k(m + 1) - 3 D_k(m) = R - 3 N, where N is the sum of delta_k over the
      vertices of SG(m) within distance r of a corner, and R the sum over the vertices of
      SG(m + 1) outside the images of the far vertices;
  (c) stability: for 2^m > 2r the differences D_k(m + 1) - 3 D_k(m) do not depend on m (m + 1 <= 6).
"""
import collections
import os
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = Path(os.environ.get("ET_PATH", ROOT / "external" / "Evgeny-Theorem"))
sys.path[:0] = [str(UPSTREAM / "src"), str(UPSTREAM), str(ROOT / "computational")]
from graph.sg_graph import sg_tree_graph_with_faces  # noqa: E402
from operators.operators import build_su2_bundle  # noqa: E402
from check_copy_structure import copy_maps  # noqa: E402

ANGLES = (0.7, 2.0)
KMIN, KMAX = 4, 12
LOCAL_LEVELS = 5  # per-vertex defects for m <= 5
TOTAL_LEVELS = 6  # totals through eigenvalues for m <= 6
CORNERS = ((0.0, 0.0), (1.0, 0.0), (0.0, 1.0))


def vertex_defects(m, theta):
    h, n = build_su2_bundle(m, theta, commuting=False)
    hc, _ = build_su2_bundle(m, theta, commuting=True)
    ph = np.eye(len(h), dtype=complex)
    pc = ph.copy()
    out = np.zeros((KMAX + 1, n))
    for k in range(1, KMAX + 1):
        ph, pc = ph @ h, pc @ hc
        out[k] = np.real(np.diagonal(ph)).reshape(n, 2).sum(1) - np.real(np.diagonal(pc)).reshape(n, 2).sum(1)
    return out


def total_defects(m, theta):
    h, _ = build_su2_bundle(m, theta, commuting=False)
    hc, _ = build_su2_bundle(m, theta, commuting=True)
    ev, evc = np.linalg.eigvalsh(h), np.linalg.eigvalsh(hc)
    return {k: float(np.sum(ev ** k) - np.sum(evc ** k)) for k in range(KMIN, KMAX + 1)}


def distances(n, edges, sources):
    adj = collections.defaultdict(list)
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    dist = [10 ** 9] * n
    queue = collections.deque(sources)
    for s in sources:
        dist[s] = 0
    while queue:
        u = queue.popleft()
        for w in adj[u]:
            if dist[w] > dist[u] + 1:
                dist[w] = dist[u] + 1
                queue.append(w)
    return dist


def close(a, b, scale):
    return abs(a - b) <= 1e-8 * max(1.0, scale)


def main() -> int:
    graphs = {m: sg_tree_graph_with_faces(m) for m in range(1, LOCAL_LEVELS + 1)}
    for theta in ANGLES:
        local = {m: vertex_defects(m, theta) for m in range(1, LOCAL_LEVELS + 1)}
        total = {m: total_defects(m, theta) for m in range(1, TOTAL_LEVELS + 1)}
        for k in range(KMIN, KMAX + 1):
            r = k // 2
            near_sums = {}
            for m in range(1, LOCAL_LEVELS + 1):
                vs, es, _ = graphs[m]
                corners = [i for i, p in enumerate(vs) if p in CORNERS]
                dist = distances(len(vs), es, corners)
                near_sums[m] = sum(local[m][k][x] for x in range(len(vs)) if dist[x] <= r)
            for m in range(1, LOCAL_LEVELS):
                vs, es, _ = graphs[m]
                vb, _eb, _ = graphs[m + 1]
                corners = [i for i, p in enumerate(vs) if p in CORNERS]
                dist = distances(len(vs), es, corners)
                far = [x for x in range(len(vs)) if dist[x] > r]
                maps = copy_maps(vs, vb)
                scale = max(abs(total[m + 1][k]), 1.0)
                for mp in maps:
                    for x in far:
                        assert close(local[m + 1][k][mp[x]], local[m][k][x], scale), (theta, k, m, x)
                far_big = {mp[x] for mp in maps for x in far}
                big_rest = sum(local[m + 1][k][y] for y in range(len(vb)) if y not in far_big)
                lhs = total[m + 1][k] - 3 * total[m][k]
                assert close(lhs, big_rest - 3 * near_sums[m], scale), (theta, k, m)
            m1 = next(m for m in range(1, 10) if 2 ** m > 2 * r)
            steps = [total[m + 1][k] - 3 * total[m][k] for m in range(m1, TOTAL_LEVELS)]
            assert len(steps) >= 1
            assert all(close(s, steps[0], abs(steps[0])) for s in steps), (theta, k, steps)
            if m1 + 1 <= LOCAL_LEVELS:
                assert close(near_sums[m1], near_sums[m1 + 1], abs(near_sums[m1])), (theta, k)
            print(f"theta={theta} k={k}: sufficient level m1={m1}, constant C_k = {steps[0]:.6f} "
                  f"on m = {m1}..{TOTAL_LEVELS - 1}")
    print("Locality decomposition and level recurrence verified for k = 4..12.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
