# Open problems

**FT-1.** *Solved.* Statement T (every triangle of the gasket graph contains exactly one flux edge) is proved for every level in LOW_ORDER_DEFECTS.md, Theorem 3, and therefore Δ_1 = Δ_2 = Δ_3 = 0 for every level. The item is kept so that the numbering of the problems does not change.

**FT-2.** *Partly solved.* The level recurrence Δ_k(m + 1) = 3Δ_k(m) + C_k(θ) holds for every k from m₁(k) = min{m : 2^m > 2⌊k/2⌋} (LEVEL_RECURRENCE.md, Theorem 4). For k ≤ 15 the constants C_k(θ), the functions Δ_k(m) = A_k 3^m − C_k/2 and the sharp starting levels (m₀ = 1 for k = 4, 5; 2 for k = 6, …, 10; 3 for k = 11, …, 15) are exact (NORMALIZED_LIMITS.md, `computational/certify_closed_forms.py`), and Δ_k < 0 is proved for k = 4, …, 15 (LEVEL_RECURRENCE.md, Theorem 7). Open: the sharp starting level m₀(k) for k ≥ 16; the data fit m₀(k) = ⌈k/5⌉ for k ≤ 15, which predicts m₀ = 4 from k = 16 on, but the law cannot continue linearly beyond k = 25 because m₀ ≤ m₁(k) ≤ 5 for k ≤ 31; the reason for the jumps; closed forms of C_k(θ) for every k; and the sign of Δ_k for every k, which would follow for large k at each level from λ_max(H) < λ_max(H_C) (numerically true, unproved).

**FT-3.** *Partly solved.* For μ above the norm bound the limit of (Γ_m − Γ_m^C)/N_m exists and equals the series of the I_k(θ) (LEVEL_RECURRENCE.md, Corollary 6), and the closed forms of I_k are exact for k = 4, …, 15. Open: closed forms of I_k for k ≥ 16, the sum of the series, and the dependence on μ beyond the series.

**FT-7.** *Partly solved.* The closed forms of I_k are exact for k = 4, …, 15 (NORMALIZED_LIMITS.md). Open: a derivation that explains them, for example from an exact count of cycles by length, flux-edge content and axis sequence; the general structure of I_k for k ≥ 16, including the order in which new angular terms appear; and an explanation of the term odd in sin(θ/2), which first appears in I_7.

**FT-4.** What replaces the large-μ expansion at small μ? A characterization through the spectral zeta function or the heat kernel.

**FT-5.** The refinement index m is a graph index, not a time. Is there a field-theoretic mechanism that attaches a physical meaning to it? This question is inherited from RFT-Cosmology-Genesis and is open.

**FT-6.** A precise map between the SU(2) operators and the signed-flux operators of Phi-Genesis that preserves a stated quantity (inherited open problem of the programme).
