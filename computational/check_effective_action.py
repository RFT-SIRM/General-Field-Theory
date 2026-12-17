#!/usr/bin/env python3
"""Numerical checks for Proposition 4.1. They are evidence, not a proof."""
import math
import os
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = Path(os.environ.get("ET_PATH", ROOT / "external" / "Evgeny-Theorem"))
sys.path[:0] = [str(UPSTREAM / "src"), str(UPSTREAM)]
from operators.operators import build_su2_bundle  # noqa: E402

THETA = 0.7
LEVELS = (1, 2, 3, 4)


def main() -> int:
    s2 = math.sin(THETA / 2) ** 2
    for m in LEVELS:
        h, _ = build_su2_bundle(m, THETA, commuting=False)
        hc, _ = build_su2_bundle(m, THETA, commuting=True)
        defects = [
            np.trace(np.linalg.matrix_power(h, k)).real
            - np.trace(np.linalg.matrix_power(hc, k)).real
            for k in (1, 2, 3, 4)
        ]
        expected = -16 * (3 ** (m - 1) + 1) * s2
        lowest = min(np.linalg.eigvalsh(h).min(), np.linalg.eigvalsh(hc).min())
        highest = max(np.linalg.eigvalsh(h).max(), np.linalg.eigvalsh(hc).max())
        print(f"m={m}: defects k=1..3 {defects[:3]}, k=4 {defects[3]:.6f} (expected {expected:.6f}), "
              f"spectrum in [{lowest:.3e}, {highest:.3f}]")
        assert max(abs(x) for x in defects[:3]) < 1e-8
        assert abs(defects[3] - expected) < 1e-8 * max(1.0, abs(expected))
        assert lowest > 0.0
        assert highest < 8.0
    print("All checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
