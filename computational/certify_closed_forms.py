#!/usr/bin/env python3
"""Certify the closed forms of the level recurrence and of the normalized limits, k = 4..15.

Recomputes Delta_k(m) = Tr H^k - Tr H_C^k exactly as a polynomial in s = sin(theta/2) and
c = cos(theta/2) for the levels m = 1..5 (exact_defect_polynomials.py), and checks:

  * Delta_1 = Delta_2 = Delta_3 = 0 at every level;
  * the step Delta_k(m + 1) - 3 Delta_k(m) is the same polynomial C_k for m0(k) <= m <= 4 and
    differs from it at m0(k) - 1 (so m0(k) is the sharp starting level);
  * C_k and the limit I_k = (Delta_k(4) + C_k / 2) / 3^5 agree with the closed forms below;
  * negativity: for every k, Delta_k(m) / s^2 for m = 1..5 and I_k / s^2 are polynomials in (c, s)
    whose constant term is negative and larger in absolute value than the sum of the absolute
    values of all other coefficients, so they are negative for all |c|, |s| <= 1 (see
    LEVEL_RECURRENCE.md, Theorem 7).

Theorem 4 of LEVEL_RECURRENCE.md extends the constancy of the step to every m >= 4 (m1(k) <= 4
for k <= 15), and Lemma 1 of NORMALIZED_LIMITS.md turns it into the limit I_k, so the closed forms
are theorems, with the exact finite computation as their certificate.
"""
import sys
from pathlib import Path

import sympy

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exact_defect_polynomials as E  # noqa: E402

S, C = E.S, E.C
LOCALS = {"s": S, "c": C}

# k: (sharp starting level m0, C_k, I_k)
EXPECTED = {
    4: (1, "32*s**2",
        "-16*s**2/9"),
    5: (1, "40*s**2*(s + 12)",
        "20*s**2*(c - 16)/9"),
    6: (2, "96*s**2*(2*c + 8*s + 47)",
        "16*s**2*(30*c - 257)/9"),
    7: (2, "56*s**2*(86*c + 161*s + 590)",
        "28*s**2*(795*c + 2*s - 4656)/27"),
    8: (2, "64*s**2*(-8*c*s + 1184*c + 3*s**2 + 1308*s + 3025)",
        "32*s**2*(-6*c*s + 8820*c + 63*s**2 + 56*s - 38711)/27"),
    9: (2, "-72*s**2*(-2*c*s**2 + 212*c*s - 13450*c + 2*s**3 - 164*s**2 - 9371*s - 10750)",
        "4*s**2*(-42*c*s**2 - 192*c*s + 88624*c + 2*s**3 + 2016*s**2 + 943*s - 306912)/3"),
    10: (2, "80*s**2*(4*c*s**3 + 24*c*s**2 - 3274*c*s + 137960*c + 8*s**4 - 40*s**3 + 4137*s**2 + 61592*s - 9353)",
        "-80*s**2*(5*c*s**3 + 756*c*s**2 + 1818*c*s - 417888*c + 8*s**4 - 36*s**3 - 19150*s**2 - 6222*s + 1184372)/27"),
    11: (3, "88*s**2*(-4*c*s**4 + 112*c*s**3 - 424*c*s**2 - 38536*c*s + 1331860*c + 8*s**5 + 288*s**4 - 358*s**3 + 73376*s**2 + 377955*s - 713180)",
        "-44*s**2*(-4*c*s**4 + 400*c*s**3 + 32458*c*s**2 + 53280*c*s - 7541825*c + 8*s**5 + 640*s**4 - 1320*s**3 - 564320*s**2 - 142270*s + 18014272)/27"),
    12: (3, "64*s**2*(-6*c*s**5 - 240*c*s**4 + 2478*c*s**3 - 32658*c*s**2 - 573726*c*s + 18545742*c + 6*s**6 + 456*s**5 + 8840*s**4 - 294*s**3 + 1594803*s**2 + 3259506*s - 14770716)",
        "32*s**2*(6*c*s**5 + 264*c*s**4 - 13488*c*s**3 - 811668*c*s**2 - 1003467*c*s + 98845890*c + 6*s**6 - 528*s**5 - 23772*s**4 + 23760*s**3 + 10705366*s**2 + 2223804*s - 204009288)/27"),
    13: (3, "208*s**2*(-80*c*s**5 - 1890*c*s**4 + 7536*c*s**3 - 255148*c*s**2 - 1681850*c*s + 55846019*c + 96*s**6 + 3260*s**5 + 44176*s**4 + 26018*s**3 + 6764368*s**2 + 5789609*s - 52603255)",
        "104*s**2*(288*c*s**5 + 7914*c*s**4 - 225024*c*s**3 - 11596472*c*s**2 - 11366928*c*s + 842966682*c + 288*s**6 - 13320*s**5 - 465216*s**4 + 182200*s**3 + 122309664*s**2 + 21753601*s - 1536316800)/81"),
    14: (3, "112*s**2*(-3688*c*s**5 - 67616*c*s**4 + 49208*c*s**3 - 8996664*c*s**2 - 26913700*c*s + 988888628*c + 4928*s**6 + 102976*s**5 + 1053016*s**4 + 1123248*s**3 + 157408853*s**2 + 55132196*s - 1009148330)",
        "56*s**2*(16400*c*s**5 + 383760*c*s**4 - 6207874*c*s**3 - 298227904*c*s**2 - 239401906*c*s + 14112702864*c + 16744*s**6 - 506688*s**5 - 15635532*s**4 + 498368*s**3 + 2600940620*s**2 + 407007848*s - 23147940617)/81"),
    15: (3, "-80*s**2*(48*c*s**6 + 95184*c*s**5 + 1493892*c*s**4 + 1909704*c*s**3 + 202012203*c*s**2 + 297835476*c*s - 12929410047*c + 244*s**7 - 136512*s**6 - 1978746*s**5 - 15108600*s**4 - 25111821*s**3 - 2575008288*s**2 - 312998199*s + 13702540320)",
        "20*s**2*(-680*c*s**6 + 359296*c*s**5 + 7875172*c*s**4 - 74798192*c*s**3 - 3550281152*c*s**2 - 2388683504*c*s + 116443093385*c + 976*s**7 + 378560*s**6 - 8064752*s**5 - 234856608*s**4 - 41800560*s**3 + 26226010272*s**2 + 3686294947*s - 174767737336)/27"),
}

LEVELS = 5
KMAX = 15


def main() -> int:
    polys = {m: E.defect_polynomials(m, KMAX) for m in range(1, LEVELS + 1)}
    for m in range(1, LEVELS + 1):
        for k in (1, 2, 3):
            assert polys[m][k] == 0, (m, k)
    for k in range(4, KMAX + 1):
        m0, ck_text, ik_text = EXPECTED[k]
        steps = {m: E.reduce_circle(polys[m + 1][k] - 3 * polys[m][k]) for m in range(1, LEVELS)}
        ck = sympy.sympify(ck_text, locals=LOCALS)
        for m in range(m0, LEVELS):
            assert sympy.expand(steps[m] - ck) == 0, ("step", k, m)
        if m0 > 1:
            assert sympy.expand(steps[m0 - 1] - ck) != 0, ("starting level is not sharp", k)
        limit = E.reduce_circle((polys[4][k] + ck / 2) / 3 ** 5)
        assert sympy.expand(limit - sympy.sympify(ik_text, locals=LOCALS)) == 0, ("limit", k)
        for name, expr in [(f"Delta_{k}({m})", polys[m][k]) for m in range(1, LEVELS + 1)] + [(f"I_{k}", limit)]:
            q = sympy.Poly(sympy.cancel(expr / S ** 2), C, S)
            const = q.coeff_monomial(1)
            rest = sum(abs(v) for mon, v in q.terms() if mon != (0, 0))
            assert const < 0 and -const > rest, ("negativity", name, const, rest)
        print(f"k={k}: starting level m0={m0}, C_k, I_k and negativity confirmed")
    print("Closed forms of C_k and I_k and negativity of the defects confirmed for k = 4..15.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
