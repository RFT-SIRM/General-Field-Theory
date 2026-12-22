#!/usr/bin/env python3
"""Cross-check of the Lean graph model against the pinned Python graph builder.

The Lean formalization works with the vertex numbering `vertexOrder`, the edge
relation `EdgeB` and the flux edges `fluxEdges` on integer coordinates. This
script compares an export of these objects (computational/data/lean_model.json,
produced by scripts/export_lean_model.lean) with the output of
`sg_tree_graph_with_faces` of the pinned Evgeny-Theorem checkout, level by
level: the order of the vertices, the set of edges and the ordered list of
flux edges (the first two vertices of each face, in face order).

This is a finite check for the exported levels; it is not a proof for all levels.
"""
import json
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = Path(os.environ.get("ET_PATH", ROOT / "external" / "Evgeny-Theorem"))
DATA = Path(os.environ.get("LEAN_MODEL_JSON", ROOT / "computational" / "data" / "lean_model.json"))
TOL = 1e-6


def load_builder():
    sys.path[:0] = [str(UPSTREAM / "src"), str(UPSTREAM)]
    from graph.sg_graph import sg_tree_graph_with_faces  # noqa: E402

    return sg_tree_graph_with_faces


def compare_level(entry, build):
    """Return the list of discrepancies between one exported level and the builder."""
    m = entry["m"]
    vertices, edges, faces = build(m)
    scale = 2 ** m
    verts = []
    for x, y in vertices:
        ix, iy = round(x * scale), round(y * scale)
        if abs(x * scale - ix) > TOL or abs(y * scale - iy) > TOL:
            return [f"m={m}: a Python vertex is not on the integer lattice"]
        verts.append((ix, iy))

    errors = []
    lean_verts = [tuple(p) for p in entry["vertices"]]
    if verts != lean_verts:
        errors.append(f"m={m}: the vertex order differs")

    py_edges = {frozenset((verts[i], verts[j])) for i, j in edges}
    lean_edges = {frozenset((tuple(a), tuple(b))) for a, b in entry["edges"]}
    if py_edges != lean_edges:
        errors.append(
            f"m={m}: the edge sets differ "
            f"({len(py_edges)} in Python, {len(lean_edges)} in Lean)"
        )

    py_flux = [tuple(sorted((verts[f[0]], verts[f[1]]))) for f in faces]
    lean_flux = [tuple(sorted((tuple(a), tuple(b)))) for a, b in entry["flux"]]
    if py_flux != lean_flux:
        errors.append(f"m={m}: the ordered flux edges differ")
    return errors


def main() -> int:
    if not UPSTREAM.is_dir():
        print(f"Evgeny-Theorem checkout not found at {UPSTREAM} (set ET_PATH).")
        return 2
    build = load_builder()
    data = json.loads(DATA.read_text(encoding="utf-8"))
    failed = False
    for entry in data:
        errors = compare_level(entry, build)
        if errors:
            failed = True
            for message in errors:
                print("MISMATCH:", message)
        else:
            print(
                f"m={entry['m']}: {len(entry['vertices'])} vertices, "
                f"{len(entry['edges']) // 2} edges, {len(entry['flux'])} flux edges agree"
            )
    if failed:
        return 1
    print("The Lean graph model agrees with the Python builder for the exported levels.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
