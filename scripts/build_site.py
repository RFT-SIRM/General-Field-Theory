#!/usr/bin/env python3
"""Build docs/gasket.svg and docs/index.html from the repository data (stdlib only)."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "computational" / "data"
COLORS = ("#ff7a6b", "#ffd166", "#5cd0f2")


def level_data(entry):
    size = 2 ** entry["m"]

    def xy(p):
        return [round((p[0] + p[1] / 2) / size * 1000, 2), round(866 - p[1] / size * 866, 2)]

    edges = sorted({tuple(sorted((tuple(a), tuple(b)))) for a, b in entry["edges"]})
    return {"e": [xy(a) + xy(b) for a, b in edges],
            "f": [xy(a) + xy(b) for a, b in entry["flux"]]}


def svg(level):
    def line(q, color, width):
        return (f'<line x1="{q[0]}" y1="{q[1]}" x2="{q[2]}" y2="{q[3]}" '
                f'stroke="{color}" stroke-width="{width}" stroke-linecap="round"/>')

    body = [line(q, "#587099", 2) for q in level["e"]]
    body += [line(q, COLORS[i % 3], 7) for i, q in enumerate(level["f"])]
    for i, axis in enumerate("xyz"):
        body.append(f'<rect x="20" y="{20 + 40 * i}" width="34" height="10" rx="5" fill="{COLORS[i]}"/>'
                    f'<text x="66" y="{32 + 40 * i}" fill="#e8eefc" font-family="Georgia,serif" '
                    f'font-size="24">rotation about {axis}</text>')
    return ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="-30 -30 1060 930" role="img" '
            'aria-label="Sierpinski gasket of level 4 with one SU(2) flux edge in every small triangle">'
            '<rect x="-30" y="-30" width="1060" height="930" rx="24" fill="#132547"/>'
            + "".join(body) + "</svg>\n")


def build():
    levels = {e["m"]: level_data(e) for e in json.loads((DATA / "lean_model.json").read_text("utf-8"))}
    polys = json.loads((DATA / "exact_defect_polynomials.json").read_text("utf-8"))["polynomials"]
    page = (ROOT / "scripts" / "site_template.html").read_text("utf-8")
    page = page.replace("/*LEVELS*/null", json.dumps(levels, separators=(",", ":")))
    page = page.replace("/*POLYS*/null", json.dumps(polys, separators=(",", ":")))
    return {"gasket.svg": svg(levels[4]), "index.html": page}


if __name__ == "__main__":
    for name, text in build().items():
        (ROOT / "docs" / name).write_text(text, encoding="utf-8")
        print("wrote docs/" + name)
