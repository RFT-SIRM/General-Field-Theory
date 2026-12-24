# Roadmap

Each phase has acceptance criteria. A phase is finished when all of them are met and recorded in the claim ledger.

## Phase 0 — foundation (done)

- Charter, definitions, ledger, pinned sources.
- Acceptance: the documentation check and the numerical check run in CI.

## Phase 1 — the effective action at finite level

- Proposition 4.1 and Theorem 3: Δ_1 = Δ_2 = Δ_3 = 0 proved for every level of the gasket (Statement T proved).
- Level recurrence: proved for every k from the explicit level m₁(k) (LEVEL_RECURRENCE.md, Theorem 4). The constants C_k and the sharp starting levels are exact for k ≤ 20 (`computational/certify_closed_forms.py`), and Δ_k < 0 is proved for k = 4, …, 20 (Theorem 7). Next: the starting levels and the constants for k ≥ 21, and the sign of Δ_k for every k.
- Acceptance: a written proof or a counterexample for each k, with reproducible computations.
- Status: the recurrence is proved for every k; the constants, the sharp starting levels and the sign of the defects are settled for k ≤ 20 only. Phase 1 stays open for k ≥ 21.

## Phase 2 — the limit per degree of freedom

- Study the normalized difference Γ_m − Γ_m^C divided by N_m as m grows, at fixed μ above the norm bound.
- Combine the limits of the moments into the expansion of the limit. The closed forms of I_k are exact for k = 4, …, 20 (NORMALIZED_LIMITS.md); the existence of every limit I_k and of the limit of the series for μ above the norm bound is proved (Corollaries 5 and 6); the closed forms for k ≥ 21 remain.
- Acceptance: a precise statement of convergence, with the dependence on μ and θ, and its status.
- Status: convergence for μ above the norm bound is proved; the sum of the series and the closed forms for k ≥ 21 are open.

## Phase 3 — smaller mass

- Understand the effective action for μ below the norm bound, where the series diverges: spectral zeta function and heat kernel on the graphs.
- Acceptance: at least one exact statement or a documented failure.
- Status: not started.

## Phase 4 — other fields and the second operator family

- Treat the signed-flux operators of Phi-Genesis as a separate theory. No transfer from Phase 1 to 3.
- Acceptance: separate definitions and a separate ledger.
- Status: not started.

## Phase 5 — dynamics and coupling

- Only after Phases 1 to 3: a derivation, or a rejection, of a coupling to the cosmological models of RFT-Cosmology-Genesis.
- Acceptance: a derivation from an action; otherwise the coupling remains an ansatz.
- Status: not started; the coupling remains an ansatz.


## Lean formalization track

### F0 — first and second trace moments (completed)

- Generic finite-block theorems for connection-independent first and second traces.
- A flattening equivalence between block matrices and ordinary matrices on the product index, preserving multiplication, powers and trace.
- Concrete first- and second-trace equality for the pinned non-commuting SU(2) gasket operator and its commuting control.
- Acceptance: the complete `GeneralFieldTheory` Lean target builds with Lean 4.33.1 and pinned dependencies. This stage is complete at the current code commit; both CI workflows passed there.

### F1 — third moment (completed for the Lean graph model)

- Done: the graph-independent reduction of the third trace defect to triangle holonomies (`ThirdMoments.lean`).
- Done: no triangle of the pinned Lean gasket graph contains two flux edges (`GasketTriangleGeometry.lean`), and the third defect of the concrete operators vanishes for every level and angle (`ConcreteThirdMoment.lean`).
- Done: Statement T for the Lean graph model, every triangle contains exactly one flux edge (`StatementT.lean`).
- Still open inside F1: the formal correspondence between the Lean graph model and the Python builder; it is cross-checked by exported data for the levels 1 to 5 (`computational/check_lean_model.py`) but not proved. Keep this correspondence explicit; finite tests are not a proof for all levels.

### F2 — level recurrence (completed for the Lean graph model)

- Done: locality of diagonal blocks of matrix powers (`MatrixLocality`, `BlockLocality`, `TransferLocality`, `BallReach`), the decomposition of the concrete defect into local vertex contributions (`ConcreteLocalDefect`), the comparison with the three copies away from the glue points (`CopyA`, `CopyABall`, `CopyB`, `CopyC`) and the far/near identity for `Δ_k(m + 1) − 3 Δ_k(m)` (`LevelRecurrence`).
- Done: level independence of the near-corner sum (`CornerDistance`, `NearCorners`), of the local defects near the three glue vertices (`GlueSplit`, `GlueAB*`, `GlueAC*`, `GlueBC*`, with the flipped flux edge in `FlipCompat`), the assembly of the remainder sum (`RemainderSet`, `RemainderSum`) and the reduction (`RecurrenceReduction`): `RemainderSum.levelDefect_recurrence` states that for every `k` and `θ` the relation `Δ_k(m + 1) = 3 Δ_k(m) + C` holds for all `m ≥ k + 3`; `RemainderSum.levelDefect_recurrence_log` improves this to every starting level `m₁ ≥ 2` with `2^m₁ > 2⌊k/2⌋`, which for `k ≥ 2` is `m₁(k)` of Theorem 4.
- Open: the sharp starting levels `m₀(k)` and the identification of the constants (finite certificates, F3); the formal correspondence between the Lean graph model and the Python builder.
- Separate the theorem for all orders from finite-level computations of the constants and sharp starting levels.

### F3 — finite certificates and higher orders (open)

- Give the exact certificates for orders 4 through 20 a machine-checkable representation, or provide a proof-producing certificate checker with an explicit soundness theorem.
- Extend beyond order 20 only when the representation and verification method are justified; numerical agreement alone is not a proof.

**Acceptance rule for every formalization stage:** state the exact assumptions, cite exact upstream revisions and declaration names, build the complete Lean target, and record which links to the geometric/Python model are proved in Lean versus checked only by tests. No result is promoted from written-proof or numerical status merely because adjacent lemmas compile.