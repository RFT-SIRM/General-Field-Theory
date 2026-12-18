#!/usr/bin/env python3
"""Level behaviour of the defects D_k = Tr H^k - Tr H_C^k, k = 4..8. Numerical evidence, not a proof.

Observed for theta in {0.7, 2.0} and levels m = 1..5:
  * D_k is negative for k = 4..8;
  * D_k(m+1) - 3 D_k(m) is constant for m >= 1 when k = 4, 5 and for m >= 2 when k = 6, 7, 8.
"""
import os
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = Path(os.environ.get("ET_PATH", ROOT / "external" / "Evgeny-Theorem"))
sys.path[:0] = [str(UPSTREAM / "src"), str(UPSTREAM)]
from operators.operators import build_su2_bundle  # noqa: E402

ANGLES = (0.7, 2.0)
LEVELS = (1, 2, 3, 4, 5)
FIRST_CONSTANT_LEVEL = {4: 1, 5: 1, 6: 2, 7: 2, 8: 2}


def defects(m, theta):
    h, _ = build_su2_bundle(m, theta, commuting=False)
    hc, _ = build_su2_bundle(m, theta, commuting=True)
    ph = np.eye(len(h), dtype=complex)
    pc = ph.copy()
    out = {}
    for k in range(1, 9):
        ph, pc = ph @ h, pc @ hc
        out[k] = np.trace(ph).real - np.trace(pc).real
    return out


def main() -> int:
    for theta in ANGLES:
        table = {m: defects(m, theta) for m in LEVELS}
        print(f"theta = {theta}")
        for k, start in FIRST_CONSTANT_LEVEL.items():
            values = [table[m][k] for m in LEVELS]
            steps = [values[i + 1] - 3 * values[i] for i in range(len(values) - 1)]
            print(f"  k={k}: D_k(m+1)-3D_k(m) for m=1..4: " + " ".join(f"{x:.6f}" for x in steps))
            assert all(v < 0 for v in values)
            tail = steps[start - 1:]
            assert max(tail) - min(tail) < 1e-6 * max(1.0, abs(tail[0])), (theta, k)
    print("Level recurrence observed for k = 4..8.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
