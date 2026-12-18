#!/usr/bin/env python3
"""Closed forms of the normalized limits I_k(theta) = lim Delta_k / N_m, k = 4..8.

The forms were reconstructed from exact-looking rational coefficients of numerical fits. This check
compares them with the limits implied by the level recurrence at angles that were not used for the
fit. It is numerical evidence, not a proof.
"""
import math
import os
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = Path(os.environ.get("ET_PATH", ROOT / "external" / "Evgeny-Theorem"))
sys.path[:0] = [str(UPSTREAM / "src"), str(UPSTREAM)]
from operators.operators import build_su2_bundle  # noqa: E402

ANGLES = (1.1, 2.7, 4.4, 5.5, 9.266, 10.566)
FIRST_LEVEL = {4: 1, 5: 1, 6: 2, 7: 2, 8: 2}


def limit_formula(k, theta):
    c, s = math.cos(theta / 2), math.sin(theta / 2)
    if k == 4:
        return -16 / 9 * s ** 2
    if k == 5:
        return -20 / 9 * s ** 2 * (16 - c)
    if k == 6:
        return -16 / 9 * s ** 2 * (257 - 30 * c)
    if k == 7:
        return s ** 2 * (-130368 + 22260 * c + 56 * s) / 27
    if k == 8:
        return s ** 2 * (-1236736 + 282240 * c - 2016 * c ** 2 + s * (1792 - 192 * c)) / 27
    raise ValueError(k)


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
        table = {m: defects(m, theta) for m in (1, 2, 3)}
        for k, m0 in FIRST_LEVEL.items():
            step = table[m0 + 1][k] - 3 * table[m0][k]
            a = (table[m0][k] + step / 2) / 3 ** m0  # Delta_k(m) = a * 3^m - step / 2
            implied = a / 3
            formula = limit_formula(k, theta)
            print(f"theta={theta}: k={k} implied {implied:.6f} formula {formula:.6f}")
            assert abs(implied - formula) < 1e-7 * max(1.0, abs(formula)), (theta, k)
    print("The closed forms agree with the level recurrence at all test angles.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
