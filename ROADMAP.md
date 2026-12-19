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
