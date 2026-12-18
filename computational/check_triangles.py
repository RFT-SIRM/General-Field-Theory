#!/usr/bin/env python3
"""Statement T of LOW_ORDER_DEFECTS.md: every triangle of the gasket graph has exactly one flux edge."""
import collections
import itertools
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = Path(os.environ.get("ET_PATH", ROOT / "external" / "Evgeny-Theorem"))
sys.path[:0] = [str(UPSTREAM / "src"), str(UPSTREAM)]
from graph.sg_graph import sg_tree_graph_with_faces  # noqa: E402


def main() -> int:
    for m in range(1, 7):
        _vertices, edges, faces = sg_tree_graph_with_faces(m)
        adjacent = collections.defaultdict(set)
        for a, b in edges:
            adjacent[a].add(b)
            adjacent[b].add(a)
        triangles = {frozenset((a, b, c)) for a, b in edges for c in adjacent[a] & adjacent[b]}
        flux = {tuple(sorted(f[:2])) for f in faces}
        face_sets = {frozenset(f) for f in faces}
        counts = [sum(1 for e in itertools.combinations(sorted(t), 2) if e in flux) for t in triangles]
        non_face = sum(1 for t in triangles if t not in face_sets)
        print(f"m={m}: {len(triangles)} triangles, {non_face} not faces, flux edges per triangle {sorted(set(counts))}")
        assert len(triangles) == 3 ** m + 3 ** (m - 1)
        assert non_face == 3 ** (m - 1)
        assert set(counts) == {1}
    print("Statement T holds for m = 1..6.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
