# Claims and evidence

## Status vocabulary

| Label | Meaning |
|---|---|
| LEAN-CHECKED (imported) | Proved in Lean in the cited upstream repository; not re-proved here |
| EXACT | An exact identity or computation with a written proof or reproducible code |
| NUMERICALLY REPRODUCED | A computation at finite parameters; not a proof |
| OPEN | A precisely stated question without an answer |
| NOT ESTABLISHED | No derivation or proof available |

## Ledger

| Claim | Status | Boundary |
|---|---|---|
| Δ_4 = −16 (3^(m−1) + 1) sin²(θ/2) on the gasket | LEAN-CHECKED (imported) | Evgeny-Theorem, pinned revision; specified operators |
| H is positive semidefinite | EXACT | Unitary edge matrices, degree matrix as D |
| Δ_1 = Δ_2 = 0 for any two unitary connections on a simple graph | EXACT | LOW_ORDER_DEFECTS.md, Theorem 1; tested on random graphs |
| Δ_3 reduces to the holonomy traces of triangles | EXACT | LOW_ORDER_DEFECTS.md, Theorem 1(b) |
| Statement T: every triangle of the gasket graph contains exactly one flux edge | EXACT | LOW_ORDER_DEFECTS.md, Theorem 3; flux placement as in sg_graph.py of the pinned Evgeny-Theorem; also checked for m ≤ 6 |
| Δ_3 = 0 on the gasket for every level | EXACT | Theorem 1(b), Corollary 2 and Theorem 3; same flux placement |
| Large-μ expansion of the effective action difference | EXACT | Standard series; convergence for μ above the norm |
| Normalized limits of the even moments up to order 12 | LEAN-CHECKED (imported) | RFT-Cosmology-Genesis; starting levels and boundaries as recorded there |
| Δ_k(m + 1) − 3Δ_k(m) = C_k(θ) for all m ≥ m₁(k) = min{m : 2^m > 2⌊k/2⌋}, for every k and every real θ | EXACT | LEVEL_RECURRENCE.md, Theorem 4; flux placement and numbering of the pinned sg_graph.py and operators.py; locality decomposition also checked numerically for k = 4, …, 12 |
| The recurrence starts exactly at m₀ = 1 for k = 4, 5, at m₀ = 2 for k = 6, …, 10, at m₀ = 3 for k = 11, …, 15 (the data fit m₀(k) = ⌈k/5⌉ for k ≤ 15) | EXACT | `computational/certify_closed_forms.py`: exact polynomials in sin(θ/2), cos(θ/2) for levels 1 to 5, with the step at m₀ − 1 different; constancy beyond level 4 by Theorem 4 of LEVEL_RECURRENCE.md. The law m₀ = ⌈k/5⌉ is an observation only and cannot hold beyond k = 25, since m₀ ≤ m₁(k) ≤ 5 for k ≤ 31 |
| The limits I_k(θ) exist for every k; for μ > 8 the limit of (Γ_m − Γ_m^C)/N_m exists and equals the series of the I_k | EXACT | LEVEL_RECURRENCE.md, Corollaries 5 and 6; the values of I_k for k ≥ 13 and the sum of the series are not obtained |
| Closed forms of the constants C_k(θ) and of the normalized limits I_k(θ) for k = 4, …, 15 (NORMALIZED_LIMITS.md) | EXACT | Exact finite computation (integer arithmetic modulo primes, Chinese remainder theorem, rational solve from more points than unknowns) of Δ_k(m) for m ≤ 5, combined with Theorem 4 and Lemma 1; `computational/certify_closed_forms.py`. For k = 4 this is the imported theorem |
| A term odd in sin(θ/2) first appears in I_7 (and then in I_8, …, I_15); Δ_k(m) itself has an odd term from k = 5 | EXACT | Same certificate. The explanation in NORMALIZED_LIMITS.md is a heuristic |
| Δ_k(m) < 0 for k = 4, …, 15, every m ≥ 1 and every θ not a multiple of 2π; I_k < 0 for these k | EXACT | LEVEL_RECURRENCE.md, Theorem 7; the constant term of each certified polynomial dominates the sum of the absolute values of the others |
| λ_max(H) < λ_max(H_C) for θ not a multiple of 2π (which would give Δ_k < 0 for large k at every level) | NUMERICALLY REPRODUCED | Levels 1 to 5, eight angles; no proof |
| Normalized limits for k ≥ 16; Δ_k < 0 for k ≥ 16 | OPEN | |
| A field theory with physical content | NOT ESTABLISHED | |
| Link between the SU(2) and signed-flux operators | NOT ESTABLISHED | |
