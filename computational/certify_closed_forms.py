#!/usr/bin/env python3
"""Certify the closed forms of the level recurrence and of the normalized limits, k = 4..20.

The exact polynomials Delta_k(m) = Tr H^k - Tr H_C^k in s = sin(theta/2) and c = cos(theta/2),
for the levels m = 1..6 and k = 4..20, are stored in data/exact_defect_polynomials.json. They were
computed by exact_defect_polynomials.py (integer arithmetic modulo primes, Chinese remainder
theorem, rational solve from more points than unknowns). This script checks:

  1. Recomputation: the polynomials for k <= 15 and the levels 1..5 are recomputed from scratch and
     equal the stored ones.
  2. Floating-point cross-check: the traces of the stored polynomials equal the traces computed from
     eigenvalues at theta = 0.7, for all stored levels and orders (an independent method).
  3. Recurrence data: for every k the steps Delta_k(m + 1) - 3 Delta_k(m) are equal to the constant
     C_k from the sharp starting level m0(k) up to m = 5 and differ from it at m0(k) - 1; C_k and the
     limit I_k = (Delta_k(5) + C_k / 2) / 3^6 equal the closed forms below.
  4. Negativity: for every k, Delta_k(m) / s^2 for m = 1..5 and I_k / s^2 are negative at every point
     (c, s) of the unit circle, by exact real-root counting (Sturm) after the substitution
     s = 2t / (1 + t^2), c = (1 - t^2) / (1 + t^2).

Theorem 4 of LEVEL_RECURRENCE.md gives the constancy of the step for m >= m1(k), and m1(k) <= 5 for
k <= 31, so the closed forms are theorems, with the exact finite computation as their certificate.
"""
import json
import sys
from pathlib import Path

import numpy as np
import sympy

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exact_defect_polynomials as E  # noqa: E402
from operators.operators import build_su2_bundle  # noqa: E402

S, C, T = E.S, E.C, sympy.symbols("t")
LOCALS = {"s": S, "c": C}
DATA = Path(__file__).resolve().parent / "data" / "exact_defect_polynomials.json"
KMIN, KMAX, KRECOMP, LEVELS = 4, 20, 15, 6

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
    16: (3, "-128*s**2*(-72*c*s**7 + 2304*c*s**6 + 889396*c*s**5 + 12468864*c*s**4 + 34761144*c*s**3 + 1806095748*c*s**2 + 1355548698*c*s - 74195690616*c + 40*s**8 + 7584*s**7 - 1366470*s**6 - 14267984*s**5 - 70496216*s**4 - 210322388*s**3 - 17834317959*s**2 - 280993032*s + 79852689811)",
        "-64*s**2*(440*c*s**7 + 40800*c*s**6 - 6639556*c*s**5 - 141101424*c*s**4 + 812270284*c*s**3 + 39840182528*c*s**2 + 22873491128*c*s - 950009103900*c + 136*s**8 - 58560*s**7 - 7316590*s**6 + 113199168*s**5 + 3231225756*s**4 + 957584960*s**3 - 253984295071*s**2 - 32596593460*s + 1323709296273)/81"),
    17: (3, "136*s**2*(32*c*s**8 + 3520*c*s**7 - 83360*c*s**6 - 10449824*c*s**5 - 132725228*c*s**4 - 575504720*c*s**3 - 22358562936*c*s**2 - 8504400380*c*s + 632112629398*c + 16*s**9 - 2432*s**8 - 185864*s**7 + 17905200*s**6 + 130982160*s**5 + 155575928*s**4 + 2382146174*s**3 + 178463714632*s**2 - 5737399169*s - 682485305870)",
        "-68*s**2*(-16*c*s**8 + 28160*c*s**7 + 1400616*c*s**6 - 108163328*c*s**5 - 2265678708*c*s**4 + 8097792768*c*s**3 + 426649613828*c*s**2 + 212114275840*c*s - 7682710054911*c + 96*s**9 + 8704*s**8 - 1937072*s**7 - 126835584*s**6 + 1444344320*s**5 + 41419982592*s**4 + 14873911018*s**3 - 2383617656768*s**2 - 283072071714*s + 10062611991616)/81"),
    18: (3, "96*s**2*(2976*c*s**8 + 135120*c*s**7 - 3194144*c*s**6 - 152245392*c*s**5 - 1722155008*c*s**4 - 11701167966*c*s**3 - 390563749188*c*s**2 - 71758592883*c*s + 8008930113876*c + 1152*s**9 - 118476*s**8 - 4577104*s**7 + 323682186*s**6 + 1466868144*s**5 - 8891150971*s**4 + 37676792424*s**3 + 2600671685811*s**2 - 134589637668*s - 8618281676649)",
        "-8*s**2*(-1088*c*s**8 + 1010256*c*s**7 + 36054688*c*s**6 - 1594514848*c*s**5 - 33292163792*c*s**4 + 74853605444*c*s**3 + 4399101139216*c*s**2 + 1917472799842*c*s - 61702532803516*c + 6528*s**9 + 343640*s**8 - 46769856*s**7 - 2026449940*s**6 + 17078257664*s**5 + 501028380518*s**4 + 194482435624*s**3 - 21819907273486*s**2 - 2424211221768*s + 76783317706239)/9"),
    19: (4, "152*s**2*(66000*c*s**8 + 1496480*c*s**7 - 44307512*c*s**6 - 736857296*c*s**5 - 6529623080*c*s**4 - 94054432288*c*s**3 - 2889359094712*c*s**2 - 224848587984*c*s + 44775827058058*c + 18928*s**9 - 1852736*s**8 - 33941632*s**7 + 2505104384*s**6 + 4798032056*s**5 - 146967985920*s**4 + 251046843688*s**3 + 16447757184040*s**2 - 942223013319*s - 47865322167610)",
        "-76*s**2*(-61600*c*s**8 + 26781312*c*s**7 + 771752496*c*s**6 - 21653746944*c*s**5 - 455013493208*c*s**4 + 643441488672*c*s**3 + 43962585162406*c*s**2 + 16980550466448*c*s - 492885613133025*c + 268128*s**9 + 10537152*s**8 - 921297752*s**7 - 30328296864*s**6 + 189599374152*s**5 + 5775671047344*s**4 + 2292736947010*s**3 - 195784479536112*s**2 - 20534701259196*s + 588051087857592)/81"),
    20: (4, "32*s**2*(-1840*c*s**9 + 7852800*c*s**8 + 72881640*c*s**7 - 4059372480*c*s**6 - 9322939640*c*s**5 + 86079645200*c*s**4 - 5234536723280*c*s**3 - 154179884502160*c*s**2 - 3296325833930*c*s + 1866108572203640*c + 1560*s**10 + 1224320*s**9 - 178862544*s**8 - 809556800*s**7 + 145874712010*s**6 - 57856878160*s**5 - 11992462875220*s**4 + 12024294033720*s**3 + 765165249496035*s**2 - 42749780887100*s - 1979085723345015)",
        "16*s**2*(87120*c*s**9 + 13485440*c*s**8 - 2918464400*c*s**7 - 72404646720*c*s**6 + 1372466968200*c*s**5 + 29286874606240*c*s**4 - 25584167088100*c*s**3 - 2140052647351400*c*s**2 - 739345834536240*c*s + 19603363542127740*c + 79440*s**10 - 42353280*s**9 - 1350716264*s**8 + 78502756000*s**7 + 2148004523780*s**6 - 9973179383520*s**5 - 319723694173680*s**4 - 125881636734200*s**3 + 8641895398590180*s**2 + 862108070311440*s - 22595491367426925)/81"),
}


def load_polys():
    raw = json.load(open(DATA, encoding="utf-8"))["polynomials"]
    return {int(m): {int(k): sympy.sympify(v.replace("^", "**"), locals=LOCALS) for k, v in d.items()}
            for m, d in raw.items()}


def negative_on_circle(q):
    """Q(c, s) < 0 at every point of the unit circle (exact)."""
    q = sympy.expand(q)
    deg = sympy.Poly(q, C, S).total_degree()
    sub = q.subs({C: (1 - T ** 2) / (1 + T ** 2), S: 2 * T / (1 + T ** 2)}, simultaneous=True)
    num = sympy.cancel(sympy.together(sub * (1 + T ** 2) ** deg))
    assert sympy.Poly(sympy.denom(num), T).degree() == 0
    poly = sympy.Poly(sympy.numer(num), T)
    return poly.count_roots() == 0 and poly.eval(0) < 0 and q.subs({C: -1, S: 0}) < 0


def traces_float(level, theta, kmax):
    h, _ = build_su2_bundle(level, theta, commuting=False)
    hc, _ = build_su2_bundle(level, theta, commuting=True)
    ev, evc = np.linalg.eigvalsh(h), np.linalg.eigvalsh(hc)
    return {k: (float(np.sum(ev ** k) - np.sum(evc ** k)), float(np.sum(ev ** k))) for k in range(KMIN, kmax + 1)}


def main() -> int:
    stored = load_polys()
    # 1. recomputation for k <= 15, levels 1..5
    for m in range(1, 6):
        fresh = E.defect_polynomials(m, KRECOMP)
        for k in range(KMIN, KRECOMP + 1):
            assert sympy.expand(E.reduce_circle(fresh[k]) - stored[m][k]) == 0, ("recomputation", m, k)
        assert all(fresh[k] == 0 for k in (1, 2, 3)), ("low orders", m)
    print("1. polynomials for k <= 15 and levels 1..5 recomputed and equal to the stored ones")
    # 2. floating-point cross-check at theta = 0.7
    theta = 0.7
    sv, cv = float(np.sin(theta / 2)), float(np.cos(theta / 2))
    for m in range(1, LEVELS + 1):
        tr = traces_float(m, theta, KMAX)
        for k in range(KMIN, KMAX + 1):
            value = float(stored[m][k].subs({S: sv, C: cv}))
            delta, scale = tr[k]
            assert abs(value - delta) <= 1e-8 * abs(scale), ("float", m, k, value, delta)
    print("2. stored polynomials agree with eigenvalue traces at theta = 0.7 (levels 1..6, k = 4..20)")
    # 3. recurrence data and closed forms
    for k in range(KMIN, KMAX + 1):
        m0, ck_text, ik_text = EXPECTED[k]
        steps = {m: E.reduce_circle(stored[m + 1][k] - 3 * stored[m][k]) for m in range(1, LEVELS)}
        ck = sympy.sympify(ck_text, locals=LOCALS)
        for m in range(m0, LEVELS):
            assert sympy.expand(steps[m] - ck) == 0, ("step", k, m)
        if m0 > 1:
            assert sympy.expand(steps[m0 - 1] - ck) != 0, ("starting level is not sharp", k)
        limit = E.reduce_circle((stored[5][k] + ck / 2) / 3 ** 6)
        assert sympy.expand(limit - sympy.sympify(ik_text, locals=LOCALS)) == 0, ("limit", k)
    print("3. starting levels, constants C_k and limits I_k confirmed for k = 4..20")
    # 4. negativity
    for k in range(KMIN, KMAX + 1):
        ck = sympy.sympify(EXPECTED[k][1], locals=LOCALS)
        limit = E.reduce_circle((stored[5][k] + ck / 2) / 3 ** 6)
        for name, expr in [(f"Delta_{k}({m})", stored[m][k]) for m in range(1, 6)] + [(f"I_{k}", limit)]:
            assert negative_on_circle(sympy.cancel(expr / S ** 2)), ("negativity", name)
    print("4. Delta_k(m) < 0 for m = 1..5 and I_k < 0 for k = 4..20 at every angle (Sturm)")
    print("Certificate confirmed for k = 4..20.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
