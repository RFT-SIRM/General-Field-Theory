"""Check that SG(m + 1) is three glued copies of SG(m), with the same flux placement.

Uses the pinned Evgeny-Theorem checkout in external/Evgeny-Theorem.
"""
import itertools
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
UPSTREAM = os.environ.get("ET_PATH", os.path.join(ROOT, "external", "Evgeny-Theorem"))
sys.path.insert(0, os.path.join(UPSTREAM, "src"))

from graph.sg_graph import sg_tree_graph_with_faces  # noqa: E402

OFFSETS = [(0.0, 0.0), (0.5, 0.0), (0.0, 0.5)]


def copy_maps(v_small, v_big):
    index = {tuple(p): i for i, p in enumerate(v_big)}
    maps = []
    for ox, oy in OFFSETS:
        mp = {}
        for i, (x, y) in enumerate(v_small):
            mp[i] = index[(round(x * 0.5 + ox, 10), round(y * 0.5 + oy, 10))]
        assert len(set(mp.values())) == len(v_small)
        maps.append(mp)
    return maps


def main() -> int:
    for m in range(1, 6):
        vs, es, fs = sg_tree_graph_with_faces(m)
        vb, eb, fb = sg_tree_graph_with_faces(m + 1)
        maps = copy_maps(vs, vb)
        big_edges = {tuple(sorted(e)) for e in eb}
        images = []
        for mp in maps:
            img = {tuple(sorted((mp[a], mp[b]))) for a, b in es}
            assert img <= big_edges
            images.append(img)
        for x, y in itertools.combinations(range(3), 2):
            assert not (images[x] & images[y]), "copies share an edge"
        assert set().union(*images) == big_edges, "copies do not cover all edges"
        n_faces = len(fs)
        assert n_faces % 3 == 0
        for j, mp in enumerate(maps):
            for i, f in enumerate(fs):
                assert fb[j * n_faces + i] == tuple(mp[v] for v in f)
        glue = []
        for x, y in itertools.combinations(range(3), 2):
            common = set(maps[x].values()) & set(maps[y].values())
            assert len(common) == 1, "two copies must share exactly one vertex"
            glue.append(next(iter(common)))
        assert len(vb) == 3 * len(vs) - 3
        print(f"m={m}: three copies, edge-disjoint, face order j*3^m+i, "
              f"glue vertices {sorted(glue)}, faces per copy {n_faces} (divisible by 3)")
    print("Copy structure holds for m = 1..5.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
