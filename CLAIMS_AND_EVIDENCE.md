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
| Δ_k < 0 for k = 5, …, 10 | NUMERICALLY REPRODUCED | Levels 1 to 3, θ = 0.7 and 2.0; no proof |
| Δ_k(m + 1) − 3Δ_k(m) = C_k(θ) for all m ≥ m₁(k) = min{m : 2^m > 2⌊k/2⌋}, for every k and every real θ | EXACT | LEVEL_RECURRENCE.md, Theorem 4; flux placement and numbering of the pinned sg_graph.py and operators.py; locality decomposition also checked numerically for k = 4, …, 12 |
| The recurrence starts at m = 1 for k = 4, 5, at m = 2 for k = 6, …, 10, at m = 3 for k = 11, 12 | NUMERICALLY REPRODUCED | θ = 0.7 and 2.0, levels up to 5 (and 6 for k ≤ 12); the theorem gives only the larger sufficient level m₁(k); sharp values not proved |
| The limits I_k(θ) exist for every k; for μ > 8 the limit of (Γ_m − Γ_m^C)/N_m exists and equals the series of the I_k | EXACT | LEVEL_RECURRENCE.md, Corollaries 5 and 6; the values of I_k for k ≥ 9 and the sum of the series are not obtained |
| Closed forms of the normalized limits I_k(θ) for k = 5, …, 8 (NORMALIZED_LIMITS.md) | NUMERICALLY REPRODUCED | Reconstructed from fits; checked at four independent angles to 10⁻⁷; k = 4 is the imported theorem; the recurrence behind them is proved (LEVEL_RECURRENCE.md), the closed forms for k = 5, …, 8 are not |
| A term odd in sin(θ/2) appears in I_7 and I_8 | NUMERICALLY REPRODUCED | Same checks; the explanation in NORMALIZED_LIMITS.md is a heuristic |
| Normalized limits for k ≥ 9 | OPEN | |
| A field theory with physical content | NOT ESTABLISHED | |
| Link between the SU(2) and signed-flux operators | NOT ESTABLISHED | |
