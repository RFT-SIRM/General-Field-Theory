# Normalized limits of the defects

For k ≥ 1 let Δ_k(m) = Tr H^k − Tr H_C^k on the level-m gasket graph, and let N_m = 3^(m+1) + 3 be the dimension of the Hilbert space. Put

```math
I_k(\theta)=\lim_{m\to\infty}\frac{\Delta_k(m)}{N_m},\qquad s=\sin\frac{\theta}{2},\quad c=\cos\frac{\theta}{2}.
```

## 1. From a recurrence to a limit

**Lemma 1 (elementary).** If Δ_k(m + 1) = 3 Δ_k(m) + C_k for all m ≥ m₀, then Δ_k(m) = A·3^m − C_k/2 with A = (Δ_k(m₀) + C_k/2)/3^(m₀), and

```math
I_k(\theta)=\frac{\Delta_k(m_0)+C_k/2}{3^{m_0+1}} .
```

*Proof.* Induction gives Δ_k(m) + C_k/2 = 3^(m−m₀)(Δ_k(m₀) + C_k/2). Divide by 3^(m+1) + 3 and let m grow. ∎

The recurrence is proved for every k from the level m₁(k) = min{m : 2^m > 2⌊k/2⌋} in [LEVEL_RECURRENCE.md](LEVEL_RECURRENCE.md), Theorem 4; in particular every I_k exists. Numerically (`computational/check_level_recurrence.py`) it holds earlier: for k = 4, 5 from m₀ = 1 and for k = 6, 7, 8 from m₀ = 2, with agreement to rounding error (θ = 0.7 and 2.0, levels up to 5). For k = 4, 6, 8 the recurrences are also theorems or certified results of Evgeny-Theorem, within the ranges stated there.

## 2. Closed forms

For each level m, Δ_k(m) is a polynomial of degree at most k in s = sin(θ/2) and c = cos(θ/2) with integer coefficients, divisible by s², because the entries of H are linear in s and c. `computational/exact_defect_polynomials.py` computes it exactly: the traces are evaluated at rational points of the unit circle with integer arithmetic modulo several primes, reconstructed by the Chinese remainder theorem, and the polynomial is solved for over the rationals from more points than unknowns, which tests consistency. The polynomials for the levels 1 to 6 and k = 4, …, 20 are stored in `computational/data/exact_defect_polynomials.json`. `computational/certify_closed_forms.py` recomputes those with k ≤ 15 and levels ≤ 5 from scratch, compares all of them with eigenvalue traces, and checks, for k = 4, …, 20, the sharp starting level m₀(k), the constant C_k, the limit I_k and the negativity of the defects. Constancy of Δ_k(m + 1) − 3Δ_k(m) for m ≥ 5 is Theorem 4 of LEVEL_RECURRENCE.md (m₁(k) ≤ 5 for k ≤ 31); the range ends at 20 because the level 6 computation was carried out for k ≤ 20 only.

```math
\begin{aligned}
I_4&=-\tfrac{16}{9}\,s^2,\\
I_5&=-\tfrac{20}{9}\,s^2\,(16-c),\\
I_6&=-\tfrac{16}{9}\,s^2\,(257-30c),\\
I_7&=\tfrac{1}{27}\,s^2\,\bigl(-130368+22260\,c+56\,s\bigr),\\
I_8&=\tfrac{1}{27}\,s^2\,\bigl(-1236736+282240\,c-2016\,c^2+s\,(1792-192\,c)\bigr).
\end{aligned}
```

At θ = π (c = 0, s = 1) these are −16/9, −320/9, −4112/9, −130312/27 and −1234944/27, that is about −1.78, −35.56, −456.89, −4826.37 and −45738.67.

The certified constants and limits, as printed by the check (polynomials in s and c, with c² reduced to 1 − s²), are:

```text
k   m0   C_k(theta)
4   1    32 s^2
5   1    40 s^2 (s + 12)
6   2    96 s^2 (2c + 8s + 47)
7   2    56 s^2 (86c + 161s + 590)
8   2    64 s^2 (-8cs + 1184c + 3s^2 + 1308s + 3025)
9   2    -72 s^2 (-2cs^2 + 212cs - 13450c + 2s^3 - 164s^2 - 9371s - 10750)
10  2    80 s^2 (4cs^3 + 24cs^2 - 3274cs + 137960c + 8s^4 - 40s^3 + 4137s^2 + 61592s - 9353)
11  3    88 s^2 (-4cs^4 + 112cs^3 - 424cs^2 - 38536cs + 1331860c + 8s^5 + 288s^4 - 358s^3 + 73376s^2 + 377955s - 713180)
12  3    64 s^2 (-6cs^5 - 240cs^4 + 2478cs^3 - 32658cs^2 - 573726cs + 18545742c + 6s^6 + 456s^5 + 8840s^4 - 294s^3 + 1594803s^2 + 3259506s - 14770716)
13  3    208 s^2 (-80cs^5 - 1890cs^4 + 7536cs^3 - 255148c s^2 - 1681850cs + 55846019c + 96s^6 + 3260s^5 + 44176s^4 + 26018s^3 + 6764368 s^2 + 5789609s - 52603255)
14  3    112 s^2 (-3688cs^5 - 67616cs^4 + 49208cs^3 - 8996664c s^2 - 26913700cs + 988888628c + 4928s^6 + 102976s^5 + 1053016s^4 + 1123248s^3 + 157408853 s^2 + 55132196s - 1009148330)
15  3    -80 s^2 (48cs^6 + 95184cs^5 + 1493892cs^4 + 1909704cs^3 + 202012203c s^2 + 297835476cs - 12929410047c + 244s^7 - 136512s^6 - 1978746s^5 - 15108600s^4 - 25111821s^3 - 2575008288 s^2 - 312998199s + 13702540320)

k   I_k(theta)
4   -16 s^2 / 9
5   20 s^2 (c - 16) / 9
6   16 s^2 (30c - 257) / 9
7   28 s^2 (795c + 2s - 4656) / 27
8   32 s^2 (-6cs + 8820c + 63s^2 + 56s - 38711) / 27
9   4 s^2 (-42cs^2 - 192cs + 88624c + 2s^3 + 2016s^2 + 943s - 306912) / 3
10  -80 s^2 (5cs^3 + 756cs^2 + 1818cs - 417888c + 8s^4 - 36s^3 - 19150s^2 - 6222s + 1184372) / 27
11  -44 s^2 (-4cs^4 + 400cs^3 + 32458cs^2 + 53280cs - 7541825c + 8s^5 + 640s^4 - 1320s^3 - 564320s^2 - 142270s + 18014272) / 27
12  32 s^2 (6cs^5 + 264cs^4 - 13488cs^3 - 811668cs^2 - 1003467cs + 98845890c + 6s^6 - 528s^5 - 23772s^4 + 23760s^3 + 10705366s^2 + 2223804s - 204009288) / 27
13  104 s^2 (288cs^5 + 7914cs^4 - 225024cs^3 - 11596472c s^2 - 11366928cs + 842966682c + 288s^6 - 13320s^5 - 465216s^4 + 182200s^3 + 122309664 s^2 + 21753601s - 1536316800) / 81
14  56 s^2 (16400cs^5 + 383760cs^4 - 6207874cs^3 - 298227904c s^2 - 239401906cs + 14112702864c + 16744s^6 - 506688s^5 - 15635532s^4 + 498368s^3 + 2600940620 s^2 + 407007848s - 23147940617) / 81
15  20 s^2 (-680cs^6 + 359296cs^5 + 7875172cs^4 - 74798192cs^3 - 3550281152c s^2 - 2388683504cs + 116443093385c + 976s^7 + 378560s^6 - 8064752s^5 - 234856608s^4 - 41800560s^3 + 26226010272 s^2 + 3686294947s - 174767737336) / 27
```

The tables stop at k = 15 for length. The constants and limits for k = 16, …, 20 (starting level 3 for k = 16, 17, 18 and 4 for k = 19, 20) come from the same certificate: they are stored as polynomials in `computational/data/exact_defect_polynomials.json` and as closed forms in the table EXPECTED of `computational/certify_closed_forms.py`. The sharp starting levels jump at k = 6, 11 and 19.

The forms for k = 4, …, 8 were first reconstructed from numerical fits; the exact computation confirms them term by term. The level behaviour is Δ_k(m) = A_k·3^m − C_k/2 for m ≥ m₀(k), with I_k = A_k/3.

**Status of each line.**

| k | Status |
|---|---|
| 4 | Imported theorem (Lean-checked upstream); also confirmed by the exact computation. |
| 5, …, 20 | Exact: finite exact computation together with Theorem 4 and Lemma 1. The recurrences of k = 6, 8, 10, 12 are also results of the upstream repositories within the ranges stated there. |

The exact computation is a finite certificate, not a derivation: it does not explain why the coefficients are what they are.

## 3. A term odd in sin(θ/2)

The terms for k = 7 and 8 contain a part that is odd in s = sin(θ/2): 56 s³/27 in I_7 and s³(1792 − 192c)/27 in I_8, and the later limits contain odd parts too. It is absent from I_k for k ≤ 6. The defects Δ_k(m) themselves already have an odd term from k = 5 (for k = 5 it is −20 s³ at every level, and it cancels in the limit). Under θ → −θ it changes sign, so the effective action is not symmetric under reversal of the flux.

A possible origin, not verified here: for U_n = c·I − i s (n·σ), tr(U_x U_y U_z) = 2c³ − 2s³, whereas the reversed order gives 2c³ + 2s³. A cycle that carries rotations about three different axes in the cyclic order x, y, z of the connection is not equivalent to its mirror image. The first such cycles may appear at length 7, which would explain why the term starts at k = 7. This remains to be checked.

## 4. The effective action per degree of freedom

For μ above the norm bound, the series of Proposition 4.1 converges uniformly in m, because |Δ_k| ≤ 2·8^k·N_m, so after division by N_m the terms are bounded by 2(8/μ)^k/k. Hence the limit may be taken termwise:

```math
\lim_{m\to\infty}\frac{\Gamma_m-\Gamma_m^{\mathrm C}}{N_m}
=\sum_{k\ge4}\frac{(-1)^{k+1}}{k\,\mu^{k}}\,I_k(\theta),
```

provided each I_k exists. With the closed forms above, the first seventeen terms (k = 4, …, 20) are known exactly. All higher terms are open.

## 5. What remains

1. The sharp starting level m₀(k) for every k, and the next jump after k = 11.
2. A derivation of the closed forms, for example from an exact count of cycles by length, flux-edge content and axis sequence, instead of a finite certificate.
3. The general structure of I_k for k ≥ 13, including the order in which new angular terms appear.
