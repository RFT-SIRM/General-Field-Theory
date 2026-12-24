# Claims and evidence

## Status vocabulary

| Label | Meaning |
|---|---|
| LEAN-CHECKED (local) | Proved and built by Lean in this repository; source dependencies are pinned |
| LEAN-CHECKED (imported) | Proved in Lean in the cited upstream repository; used through a pinned dependency and not re-proved here |
| EXACT | An exact identity or computation with a written proof or reproducible code |
| NUMERICALLY REPRODUCED | A computation at finite parameters; not a proof |
| OPEN | A precisely stated question without an answer |
| NOT ESTABLISHED | No derivation or proof available |

## Ledger

| Claim | Status | Boundary |
|---|---|---|
| Δ_4 = −16 (3^(m−1) + 1) sin²(θ/2) on the gasket | LEAN-CHECKED (imported) | Evgeny-Theorem, pinned revision; specified operators |
| H is positive semidefinite | EXACT | Unitary edge matrices, degree matrix as D |
| Δ_1 = Δ_2 = 0 for finite block connections with common diagonal and unitary reverse-edge transports | LEAN-CHECKED (local) | `UnitaryMoments.first_two_moment_defects_eq_zero`; symmetric adjacency, reverse transports are adjoints, off-edge blocks vanish, and edge transports are unitary |
| First and second trace defects of the concrete `HC` and `HCprime` operators vanish for every level and angle | LEAN-CHECKED (local) | `ConcreteMoments.connectionOperatorWithAxis_first_trace_eq` and `connectionOperatorWithAxis_second_trace_eq`; graph/operator definitions are imported from pinned Evgeny-Theorem sources |
| Δ_3 reduces to the holonomy traces of triangles | EXACT | LOW_ORDER_DEFECTS.md, Theorem 1(b); the block-matrix version is LEAN-CHECKED (local) in `ThirdMoments.blockConnection_thirdMoment_eq_of_reverseProducts_and_triangleHolonomies` |
| No triangle of the gasket graph contains two flux edges | LEAN-CHECKED (local) | `GasketTriangleGeometry.no_two_flux_pairs_in_triangle`; graph and flux edges (`EdgeB`, `fluxEdges`) from the pinned Evgeny-Theorem Lean sources; together with `StatementT.triangle_has_flux_pair` it gives Statement T in the next row |
| Statement T for the Lean graph model: every triangle contains exactly one flux edge, at every level | LEAN-CHECKED (local) | `StatementT.statementT_exactly_one`, from `StatementT.EdgeB_direction`, `StatementT.horizontal_edge_flux`, `StatementT.triangle_has_flux_pair` and `GasketTriangleGeometry.no_two_flux_pairs_in_triangle`; the identification of the Lean model with the Python builder is cross-checked for m ≤ 5, not proved |
| The third trace defect of the concrete `HC` and `HCprime` operators vanishes for every level and angle | LEAN-CHECKED (local) | `ConcreteThirdMoment.concreteThirdMomentDefect_eq_zero`; same Lean graph model; the identification of this model with the Python builder `sg_graph.py` is cross-checked by exported data for m ≤ 5 (`computational/check_lean_model.py`), not proved in Lean |
| Statement T: every triangle of the gasket graph contains exactly one flux edge | EXACT | LOW_ORDER_DEFECTS.md, Theorem 3; flux placement as in sg_graph.py of the pinned Evgeny-Theorem; also checked for m ≤ 6 |
| The graph model of the Lean sources (vertex numbering `vertexOrder`, edge relation `EdgeB`, flux edges `fluxEdges`) coincides with the output of `sg_tree_graph_with_faces` of the pinned Evgeny-Theorem for m = 1, …, 5: the order of the vertices, the set of edges and the ordered list of flux edges | NUMERICALLY REPRODUCED | `computational/check_lean_model.py` and `tests/test_lean_model.py` on the export `computational/data/lean_model.json` produced by `scripts/export_lean_model.lean`; a finite comparison of discrete data, not a proof for all levels |
| Δ_3 = 0 on the gasket for every level | EXACT | Theorem 1(b), Corollary 2 and Theorem 3; same flux placement |
| Large-μ expansion of the effective action difference | EXACT | Standard series; convergence for μ above the norm |
| Normalized limits of the even moments up to order 12 | LEAN-CHECKED (imported) | RFT-Cosmology-Genesis; starting levels and boundaries as recorded there |
| Δ_k(m + 1) − 3Δ_k(m) = C_k(θ) for all m ≥ m₁(k) = min{m : 2^m > 2⌊k/2⌋}, for every k and every real θ | EXACT | LEVEL_RECURRENCE.md, Theorem 4; flux placement and numbering of the pinned sg_graph.py and operators.py; locality decomposition also checked numerically for k = 4, …, 12 |
| Locality of diagonal blocks of matrix powers: the diagonal entry at x of the k-th power depends only on the entries within distance ⌊k/2⌋ of x, for matrices that move a distance function by at most one step | LEAN-CHECKED (local) | `MatrixLocality.pow_diag_eq_of_agree_on_ball`; with embeddings of balls `TransferLocality.pow_diag_eq_of_embedding` |
| Local defects at vertices more than r steps from the glue points agree between SG(m) and each of the three copies in SG(m+1), for k ≤ 2r+1 and m ≥ 1 | LEAN-CHECKED (local) | `CopyABall.localDefect_copyA`, `CopyB.localDefect_copyB`, `CopyC.localDefect_copyC`; graph model from the pinned Evgeny-Theorem Lean sources |
| Δ_k(m+1) − 3Δ_k(m) equals the difference of the near-corner sums of the local defects, for m ≥ 1 and k ≤ 2r+1 | LEAN-CHECKED (local) | `LevelRecurrence.defect_recurrence_identity` |
| For every k and every real θ there are a level m₁ and a constant C with Δ_k(m+1) = 3Δ_k(m) + C for all m ≥ m₁, for every m₁ ≥ 2 with 2^(m₁) > 2⌊k/2⌋, for the Lean graph model | LEAN-CHECKED (local) | `RemainderSum.levelDefect_recurrence_log`, assembled from `RemainderSum.remainderSum_succ_eq` and `RecurrenceReduction.levelDefect_succ_eq_of_stable`; graph, flux placement and vertex numbering are those of the pinned Evgeny-Theorem Lean sources; for k ≥ 2 the threshold is m₁(k) of Theorem 4, the sharp levels m₀(k) are not proved in Lean, the constants are not identified, and the identification of the Lean model with the Python builder is cross-checked by exported data for m ≤ 5, not proved |
| The recurrence starts exactly at m₀ = 1 for k = 4, 5, at m₀ = 2 for k = 6, …, 10, at m₀ = 3 for k = 11, …, 18, at m₀ = 4 for k = 19, 20 (jumps at k = 6, 11, 19) | EXACT | `computational/certify_closed_forms.py`: exact polynomials in sin(θ/2), cos(θ/2) for levels 1 to 6 (stored, with recomputation for k ≤ 15), with the step at m₀ − 1 different; constancy from level 5 by Theorem 4 of LEVEL_RECURRENCE.md. The earlier pattern m₀ = ⌈k/5⌉ fails from k = 16; no law for the jumps and no value for k ≥ 21 |
| The stored polynomials Δ_k(m), m = 1, …, 6 and k = 4, …, 20, equal Tr H^k − Tr H_C^k at every angle | EXACT | Second computation, `computational/arithion_verify.py`: links validated as ARITHION `SU2Element`, integer traces without primes or floating point, equality at 41 points of the circle (two trigonometric polynomials of degree at most 20). For each value an ARITHION Q-equality v0.2 proof object is accepted by both verifiers; the kernel certifies the evaluation of the polynomial, not the trace computation. It does not re-check C_k, the starting levels, I_k or negativity, and it is not a Lean proof |
| The limits I_k(θ) exist for every k; for μ > 8 the limit of (Γ_m − Γ_m^C)/N_m exists and equals the series of the I_k | EXACT | LEVEL_RECURRENCE.md, Corollaries 5 and 6; the values of I_k for k ≥ 13 and the sum of the series are not obtained |
| Closed forms of the constants C_k(θ) and of the normalized limits I_k(θ) for k = 4, …, 20 (NORMALIZED_LIMITS.md; k = 16, …, 20 in the data file and the certificate script) | EXACT | Exact finite computation (integer arithmetic modulo primes, Chinese remainder theorem, rational solve from more points than unknowns) of Δ_k(m) for m ≤ 6, combined with Theorem 4 and Lemma 1; `computational/certify_closed_forms.py` recomputes k ≤ 15 and cross-checks all stored polynomials by eigenvalues. For k = 4 this is the imported theorem |
| A term odd in sin(θ/2) first appears in I_7 (and then in I_8, …, I_20); Δ_k(m) itself has an odd term from k = 5 | EXACT | Same certificate. The explanation in NORMALIZED_LIMITS.md is a heuristic |
| Δ_k(m) < 0 for k = 4, …, 20, every m ≥ 1 and every θ not a multiple of 2π; I_k < 0 for these k | EXACT | LEVEL_RECURRENCE.md, Theorem 7; exact real-root counting (Sturm) for each certified polynomial |
| λ_max(H) < λ_max(H_C) for θ not a multiple of 2π (which would give Δ_k < 0 for large k at every level) | NUMERICALLY REPRODUCED | Levels 1 to 5, eight angles; no proof |
| Normalized limits for k ≥ 21; Δ_k < 0 for k ≥ 21; sharp starting levels for k ≥ 21 | OPEN | |
| A field theory with physical content | NOT ESTABLISHED | |
| Link between the SU(2) and signed-flux operators | NOT ESTABLISHED | |
