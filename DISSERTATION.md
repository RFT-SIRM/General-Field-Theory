# General Field Theory on the Sierpiński-Gasket Graphs of the RFT-SIRM Programme

## Research dissertation

**Author:** Evgeny Zaprudnov  
**Research group:** RFT-SIRM  
**Version:** 1.0  
**Date:** 19 December 2026

## Abstract

This dissertation studies a Gaussian field with two complex components on the Sierpiński-gasket graphs SG(m) and its dependence on an SU(2) connection. The quadratic action is given by the operator H = D − A of the repository Evgeny-Theorem, and the object of study is the effective action Γ_m = log det(H + μ) for a mass μ above the norm bound, compared with the effective action of a commuting control. The difference of the two effective actions is a series in the trace defects Δ_k = Tr H^k − Tr H_C^k.

The results are the following. The defects of orders 1 and 2 vanish for any two unitary connections on any simple graph, and the defect of order 3 reduces to holonomy traces of triangles. On the gasket, every triangle contains exactly one flux edge, for every level; hence the defect of order 3 vanishes at every level. For every order k and every angle, the defects satisfy a level recurrence Δ_k(m + 1) = 3Δ_k(m) + C_k(θ) from an explicit level on. As a consequence, the normalized limits I_k = lim Δ_k/N_m exist for every k, and the normalized effective action has a limit for μ above the norm bound. An exact finite computation, with integer arithmetic modulo primes and the Chinese remainder theorem, determines the sharp starting levels, the constants C_k and the closed forms of I_k for k = 4, …, 20, and shows that Δ_k is negative for these k.

The geometric and recurrence arguments are written proofs accompanied by reproducible checks. The accompanying Lean 4.33.1 project locally checks the generic first-, second- and third-block trace-moment identities and their specialization to the pinned non-commuting SU(2) gasket operator and commuting control; for the third moment it proves Statement T for the pinned Lean graph model: every triangle has exactly one flux edge (at most one by an argument on the edge structure, at least one because every triangle has a horizontal edge and every horizontal edge is a flux edge). For the level recurrence it checks the locality of diagonal blocks of matrix powers, the agreement of local defects at vertices far from the glue points between SG(m) and each of the three copies in SG(m+1), the level independence of the local defects near the corners and near the three glue vertices (including the flipped flux edge at the corner of the third copy), and the resulting theorem that for every k and θ, from every level m₁ ≥ 2 with 2^(m₁) > 4⌊k/2⌋ on, Δ_k(m+1) = 3Δ_k(m) + C with a constant C. This is checked for the Lean graph model of the pinned Evgeny-Theorem sources, with a threshold that for k ≥ 2 is one level above the m₁(k) of Theorem 4. It does not locally formalize the link between the Lean graph model and the Python builder (cross-checked by exported data for the levels 1 to 5, not proved), the sharp starting level m₁(k) and the values of the constants, or the finite certificates for orders 4 through 20. The fourth-moment identity remains an imported Lean theorem from Evgeny-Theorem, not a new proof of that theorem here. The closed forms are exact certificates of values and do not explain the coefficients. No physical content of the field theory is established, and no bridge to the signed-flux operators of Phi-Genesis is claimed.

**Keywords:** effective action; Gaussian field; Sierpiński gasket; SU(2) connection; trace moments; level recurrence; Chinese remainder theorem.

## 1. Scope and vocabulary

The repository General-Field-Theory belongs to the RFT-SIRM programme, which consists of Evgeny-Theorem (operators and trace defects), Phi-Genesis (signed gasket Laplacians), RFT-Cosmology-Genesis (a scalar invariant and reduced cosmology models), the synthesis Evgeny-s-Theory-of-Everything, and this repository. A result of one repository does not carry over to another without a proof.

Each statement carries one status.

| Status | Meaning |
|---|---|
| LEAN-CHECKED (local) | Proved and built by Lean in this repository; source dependencies are pinned |
| LEAN-CHECKED (imported) | Proved in Lean in an upstream repository; used through a pinned dependency and not re-proved here |
| EXACT | A written proof, or an exact finite computation, with reproducible code |
| NUMERICALLY REPRODUCED | A computation at finite parameters; not a proof |
| OPEN | A precisely stated question without an answer |
| NOT ESTABLISHED | No derivation or proof available |

## 2. Setting

**Graphs.** SG(m) is the standard Sierpiński-gasket approximation graph of `src/graph/sg_graph.py` in Evgeny-Theorem, with |V_m| = (3^(m+1) + 3)/2 vertices, 3^(m+1) edges and 3^m elementary faces. The graph SG(m + 1) is the union of three copies of SG(m), scaled by 1/2 and shifted by (0,0), (1/2,0), (0,1/2); two copies share one vertex.

**Operators.** The Hilbert space is ℂ^(V_m) ⊗ ℂ², of dimension N_m = 3^(m+1) + 3. An edge {a, b} with a < b carries a matrix U(a, b) in SU(2) and U(b, a) = U(a, b)†. One edge per face carries a non-trivial matrix, the flux edge, which is the edge between the first two vertices of the face. All other edges carry the identity. The matrix on the flux edge of the face with index i is the rotation exp(−i θ σ_n/2) about the axis n = x, y, z for i mod 3 = 0, 1, 2 (the non-commuting connection), or about z for every face (the commuting control). With the degree matrix D and the block adjacency matrix A, H = D − A and H_C = D − A_C.

**Positivity and gauge invariance.** For unit-norm edge matrices, ⟨ψ, Hψ⟩ = Σ_{{a,b}} ‖ψ_a − U(a, b) ψ_b‖², so H is positive semidefinite. A vertex gauge transformation conjugates H by a block-diagonal unitary and changes no trace.

**Effective action.** For the action S[ψ] = ⟨ψ, (H + μ)ψ⟩ with μ > 0, the Gaussian integral gives Z = π^(N_m)/det(H + μ), and Γ_m = log det(H + μ). Since ‖H‖ ≤ 8, for μ > 8,

```math
\Gamma_m-\Gamma_m^{\mathrm C}=\sum_{k\ge1}\frac{(-1)^{k+1}}{k\,\mu^{k}}\,\Delta_k ,\qquad \Delta_k=\mathrm{Tr}\,H^k-\mathrm{Tr}\,H_C^k .
```

*Status:* definitions and standard facts.

## 3. The defects of low order

**Theorem 1 (EXACT).** Let G be a finite simple graph with unitary matrices on its oriented edges, U(b, a) = U(a, b)†, and let H' be built in the same way from another unitary connection on the same graph and with the same diagonal D. Then Δ₁ = Δ₂ = 0, and Δ₃ = −(Tr A³ − Tr A'³) with

```math
\mathrm{Tr}\,A^3 = 6\sum_{T}\mathrm{Re}\,\mathrm{tr}\bigl(U_{ab}U_{bc}U_{ca}\bigr),
```

the sum over the triangles T = {a, b, c} of G, each with one orientation.

*Proof.* A has zero diagonal blocks, so Tr(D^p A) = 0 and Tr H = Tr D. For k = 2, Tr H² = Tr D² + Σ_a Σ_{b∼a} tr(U_ab U_ba) = Tr D² + 2 Σ_a deg(a), independent of the connection because U_ab U_ba = I. For k = 3, Tr H³ = Tr D³ − 3 Tr(D²A) + 3 Tr(DA²) − Tr A³; the first two terms do not depend on the connection, and so Δ₃ = −(Tr A³ − Tr A'³). Finally Tr A³ sums tr(U_ab U_bc U_ca) over the ordered triples of mutually adjacent vertices, that is over the triangles, six ordered triples per triangle, with the real part because Tr A³ is real. ∎

**Corollary 2.** If every triangle carries exactly one flux edge in each connection, with the same rotation angle, then Δ₃ = 0, because tr(c·I − i s n·σ) = 2c does not depend on the axis n. If a triangle carries two rotations, the trace depends on the axes (tr(U_x U_z) = 2cos²φ against tr(U_z U_z) = 2cos 2φ), so Δ₃ = 0 is a property of the placement of the flux edges.

**Theorem 3 (Statement T, EXACT).** For every m ≥ 1, every triangle of SG(m) contains exactly one flux edge. Consequently Δ₃ = 0 on the gasket at every level.

*Proof.* Let h = 2^(−m). (i) The three maps of the construction halve lengths and preserve directions, so every edge of SG(m) has length h and its vector is ±h(1,0), ±h(0,1) or ±h(1,−1); call these edges horizontal, vertical and diagonal. (ii) The faces of level 1 are the images of the base triangle with the vertex order (m[0], m[1], m[2]), and the faces of level m + 1 are images of faces of level m with their order kept; by induction every face is (p, p + (h,0), p + (0,h)), so its flux edge is its horizontal edge. Every edge lies in a face, hence the flux edges are exactly the horizontal edges. (iii) Let a = (1,0), b = (0,1), c = a − b. If three vectors from {±a, ±b, ±c} add up to zero, one is ±a, one is ±b and one is ±c: with α, β, γ the sums of signs of the vectors of each type, αa + βb + γc = (α + γ, β − γ) = 0 gives α = −γ and β = γ; if γ = 0 all counts are even and cannot add up to 3, so each type occurs exactly once. (iv) The three sides of a triangle of SG(m) are edge vectors adding up to zero, so by (iii) exactly one is horizontal, and by (ii) exactly one is a flux edge. By Corollary 2, Δ₃ = 0. ∎

The proof concerns the flux placement of the pinned builder. Another placement needs its own argument. The statement was also verified by exhaustive enumeration for m ≤ 6 (`computational/check_triangles.py`).

## 4. The level recurrence

Put r = ⌊k/2⌋ and m₁(k) = min{m ≥ 1 : 2^m > 2r}, so that m₁ = 3 for k = 4, …, 7 and m₁ = 4 for k = 8, …, 15.

**Theorem 4 (EXACT).** For every k ≥ 1 and every real θ there is C_k(θ) such that Δ_k(m + 1) = 3Δ_k(m) + C_k(θ) for all m ≥ m₁(k).

The proof rests on three lemmas.

**Lemma 1 (locality).** (H^k)_xx depends only on the vertices at distance at most r from x, the edge matrices between them and their degrees. *Proof.* It is a sum over sequences x = v₀, …, v_k = x in which each step stays (factor d_v) or moves along an edge (factor −U); the distance from x to v_i is at most min(i, k − i) ≤ r. ∎

**Lemma 2 (three copies).** For m ≥ 1, the three copies of SG(m) in SG(m + 1) are edge-disjoint and cover all edges; the face i of copy j is the face j·3^m + i, whose axis is i mod 3 because 3 divides 3^m. The vertices are numbered by first appearance; the copies 0 and 1 preserve the order of the vertex indices, and copy 2 preserves it except possibly for pairs containing the image of the corner (1,0). Hence the matrix on every edge of a copy is that of SG(m), except possibly on the flux edge at the corner (1,0) of copy 2, where it may be replaced by its adjoint. Numerically this reversal occurs, and makes copy 2 not unitarily equivalent to SG(m): the spectra differ by about 10⁻². *Proof.* The construction gives the first two statements. For the order, vertex 0 is the corner (0,0) with the smallest index; the vertex shared by copy 1 with copy 0 precedes all new vertices; the vertices shared by copy 2 with copies 0 and 1 precede all new vertices of copy 2, which are numbered increasingly. Only pairs containing the image of (1,0) can be reversed, and of the two edges at (1,0) only the horizontal one carries a non-trivial matrix. ∎

**Lemma 3 (corner balls).** The graph distance between two corners of SG(m) is at least 2^m. For ρ ≤ 2^m − 1, the ball of radius ρ around a corner c of SG(m + 1) lies in the copy containing c, and it is isomorphic, with degrees and edge matrices, to the ball of radius ρ around c in SG(m). *Proof.* Edges have length 2^(−m) and corners are at distance 1. The ball excludes the other corners of its copy, hence the vertices whose degree changes, and the reversed edge of Lemma 2. ∎

*Proof of Theorem 4.* Let δ_k(x) = tr(H^k)_xx − tr(H_C^k)_xx, so that Δ_k = Σ_x δ_k(x). In SG(m) call a vertex near if its distance to a corner is at most r, and far otherwise; let N_m and F_m be the sums of δ_k over the near and far vertices. For a far vertex x and its image y in a copy, the ball of radius r around y lies in the copy, does not contain a corner of the copy, and does not contain the reversed edge, so by Lemma 1 δ_k(y) = δ_k(x). The images of the far sets of the three copies are disjoint, so with R_{m+1} the sum of δ_k over the other vertices of SG(m + 1),

```math
\Delta_k(m+1)-3\Delta_k(m)=R_{m+1}-3N_m .
```

For 2^m > 2r, the near regions of the three corners are disjoint, and δ_k at a near vertex depends on the ball of radius 2r around the corner, so N_{m+1} = N_m by Lemma 3. The other vertices of SG(m + 1) form the near regions of its three corners and of its three glue vertices; the ball around a glue vertex consists of two corner balls of two copies joined at the glue vertex, with the degree 4 there and, in copy 2, the reversed edge. By Lemma 3 the same description holds at the next level, so R_{m+2} = R_{m+1}. Hence the difference does not depend on m. ∎

**Corollary 5.** For every k the limit I_k(θ) = lim Δ_k/N_m exists: if Δ_k(m + 1) = 3Δ_k(m) + C_k from m₀ on, then Δ_k(m) + C_k/2 = 3^(m−m₀)(Δ_k(m₀) + C_k/2) and I_k = (Δ_k(m₀) + C_k/2)/3^(m₀+1).

**Corollary 6.** For μ > 8 the limit of (Γ_m − Γ_m^C)/N_m exists and equals Σ_{k≥4} (−1)^(k+1) I_k(θ)/(k μ^k): since |Δ_k| ≤ 2·8^k·N_m the series converges uniformly in m after division by N_m, and each term has a limit.

The numerical checks of the decomposition are in `computational/check_locality_recurrence.py` and `computational/check_copy_structure.py`.

## 5. Exact closed forms for orders 4 to 20

For each level m, Δ_k(m) is a polynomial of degree at most k in s = sin(θ/2) and c = cos(θ/2) with integer coefficients, because the entries of H are linear in s and c. Modulo c² + s² = 1 it is a combination of s^j and c·s^j. `computational/exact_defect_polynomials.py` evaluates the traces at rational points (c, s) = (a/n, b/n) of the unit circle, with integer arithmetic modulo several primes p ≡ 1 (mod 4) (so that i is a square root of −1 modulo p) and the Chinese remainder theorem, and solves for the polynomial over the rationals from more points than unknowns, which tests consistency. The polynomials for the levels m = 1, …, 6 and k = 4, …, 20 are stored in `computational/data/exact_defect_polynomials.json`. `computational/certify_closed_forms.py` recomputes those with k ≤ 15 and levels ≤ 5 from scratch, compares all of them with eigenvalue traces, and checks, for k = 4, …, 20, the sharp starting level m₀(k), the constant C_k, the limit I_k and the negativity of the defects. A second program, `computational/arithion_verify.py`, confirms the stored polynomials without primes, the Chinese remainder theorem, numpy or sympy: it computes the traces in integers, with link matrices validated as ARITHION `SU2Element` over ℚ(i), at 41 rational points of the unit circle. Two trigonometric polynomials in θ/2 of degree at most 20 that agree at 41 distinct points are equal. Each comparison is also recorded as an ARITHION proof object; that kernel checks the evaluation of the polynomial, not the trace computation. Constancy of the step from level 5 on is Theorem 4 (m₁(k) ≤ 5 for k ≤ 31), and Corollary 5 gives the limit.

**Result (EXACT).** The recurrence starts at m₀ = 1 for k = 4, 5, at m₀ = 2 for k = 6, …, 10 and at m₀ = 3 for k = 11, …, 18 and at m₀ = 4 for k = 19, 20 (jumps at k = 6, 11 and 19), and these levels are sharp: the step at m₀ − 1 is a different polynomial. For k = 4, …, 8,

```math
\begin{aligned}
C_4&=32\,s^2,\qquad C_5=40\,s^2(s+12),\qquad C_6=96\,s^2(2c+8s+47),\\
I_4&=-\tfrac{16}{9}\,s^2,\qquad I_5=-\tfrac{20}{9}\,s^2\,(16-c),\qquad I_6=-\tfrac{16}{9}\,s^2\,(257-30c),\\
I_7&=\tfrac{1}{27}\,s^2\,\bigl(-130368+22260\,c+56\,s\bigr),\\
I_8&=\tfrac{1}{27}\,s^2\,\bigl(-1236736+282240\,c-2016\,c^2+s\,(1792-192\,c)\bigr),
\end{aligned}
```

and the constants and limits for k = 7, …, 15 are listed in NORMALIZED_LIMITS.md, Section 2; those for k = 16, …, 20 are stored in the data file and in the table EXPECTED of the certificate script. For k = 4 the value is the upstream theorem Δ₄ = −16(3^(m−1) + 1) s². The forms for k = 5, …, 8 had first been reconstructed from numerical fits; the exact computation confirms them term by term.

Two structural observations belong to the certificate. The defects Δ_k(m) have an odd part in s from k = 5 (for k = 5 it is −20 s³ at every level) which cancels in the limit; the first odd part in I_k appears at k = 7, with the term 56 s³/27. The heuristic explanation through tr(U_x U_y U_z) = 2c³ − 2s³ is not verified.

**Theorem 7 (EXACT, finite certificate).** For k = 4, …, 20, every m ≥ 1 and every θ that is not a multiple of 2π, Δ_k(m) < 0 and I_k(θ) < 0. *Proof.* For m = 1, …, 5 the polynomials Δ_k(m)/s² and I_k/s² are negative at every point of the unit circle: after the substitution s = 2t/(1 + t²), c = (1 − t²)/(1 + t²) the numerator of each is a polynomial in t with no real root (exact real-root counting by Sturm sequences) and a negative value at t = 0, and the point (c, s) = (−1, 0) is checked directly. For m ≥ 5, Δ_k(m) = Δ_k(5) + (3^(m−5) − 1)(Δ_k(5) + C_k/2) with Δ_k(5) + C_k/2 = 3^6 I_k < 0, so Δ_k(m) ≤ Δ_k(5) < 0. ∎

For large k at a fixed level the sign of Δ_k is that of λ_max(H) − λ_max(H_C). In every computed case (levels 1 to 5, eight angles) the largest eigenvalue of H is smaller than that of the control, by between 10⁻³ and 0.15. This is a numerical observation.

The sharp starting levels jump at k = 6, 11 and 19. A pattern m₀(k) = ⌈k/5⌉ fits k ≤ 15 but fails from k = 16 (m₀ = 3 for k = 16, 17, 18). Since m₀(k) ≤ m₁(k) ≤ 5 for k ≤ 31, the values for k ≥ 21 are at most 5; they, the reason for the jumps and any law for their positions are not known.

## 6. Limitations

- All proofs concern the flux placement and the vertex numbering of the pinned Evgeny-Theorem builder. The vertex numbering enters Lemma 2.
- The proof of Theorem 4 gives the starting level m₁(k), which is not sharp. The sharp level is known only for k ≤ 20, by the exact computation.
- The closed forms are certified values, not a derivation. They do not explain the coefficients, and nothing is known for k ≥ 13.
- Nothing is proved for μ below the norm bound, where the series diverges.
- The refinement index m is a graph index, not a time. No physical meaning is attached to it, and no continuum limit, gravity or Standard Model content is claimed.
- No bridge between the SU(2) operators and the signed-flux operators of Phi-Genesis is claimed.
- Local Lean coverage is limited to the generic first-, second- and third-block trace moments and their concrete specialization, including Statement T (exactly one flux edge in every triangle), and to the level recurrence for the Lean graph model (locality, the three-copy comparison, the glue neighbourhoods, and the existence of a starting level and a constant for every k and θ). The correspondence between the Lean graph model and the Python builder, the sharp starting levels and the values of the constants, and the finite certificates for orders 4 through 20 remain outside the Lean kernel in this repository.

## 7. Open problems

1. The sharp starting level of the recurrence for k ≥ 21, the reason for its jumps at k = 6, 11 and 19, and a proof that Δ_k < 0 for every k (proved for k ≤ 20; for large k it would follow from λ_max(H) < λ_max(H_C), which is numerically true).
2. Closed forms of C_k and I_k for every k, and a derivation of the coefficients, for example from an exact count of cycles by length, flux-edge content and axis sequence.
3. An explanation of the term odd in sin(θ/2).
4. The sum of the series, and its dependence on μ.
5. The effective action for small μ through the spectral zeta function or the heat kernel.
6. A field-theoretic meaning of the level index, and a precise map between the SU(2) operators and the signed-flux operators.

## 8. Reproduction

The Lean build uses the toolchain and dependency revisions in `lean-toolchain` and `lake-manifest.json`:

```bash
lake exe cache get
lake build GeneralFieldTheory
```

The following commands reproduce the Python and numerical checks using the separately pinned graph-builder revision:

```bash
git clone https://github.com/RFT-SIRM/Evgeny-Theorem external/Evgeny-Theorem
git -C external/Evgeny-Theorem checkout 7763e6101351876400d062036f69cc4bc56f0a07
pip install numpy sympy
python scripts/check_docs.py
python computational/check_effective_action.py
python computational/check_triangles.py
python computational/check_copy_structure.py
python computational/check_locality_recurrence.py
python computational/check_level_recurrence.py
python computational/certify_closed_forms.py
git clone https://github.com/RFT-SIRM/ARITHION external/ARITHION
git -C external/ARITHION checkout 57f6454d4caecd32f795beae703561c881d8bdf8
pip install ./external/ARITHION
python computational/arithion_verify.py
python -m unittest discover -s tests
```

The stored polynomials for k up to 20 and the levels 1 to 6 were produced with `exact_defect_polynomials.defect_polynomials(level, 20)`; level 6 takes about an hour on one core, the other levels a few minutes.

## Appendix A. Claim-status table

| Claim | Status | Boundary |
|---|---|---|
| H is positive semidefinite; traces are gauge invariant | EXACT | Positivity identity and unitary gauge conjugation |
| Δ₁ = Δ₂ = 0 for finite block connections with common diagonal and unitary reverse-edge transports | LEAN-CHECKED (local) | `UnitaryMoments.first_two_moment_defects_eq_zero`; symmetric adjacency, reverse transports are adjoints, off-edge blocks vanish, and edge transports are unitary |
| First and second trace defects of the concrete `HC` and `HCprime` operators vanish for every level and angle | LEAN-CHECKED (local) | `ConcreteMoments.connectionOperatorWithAxis_first_trace_eq` and `connectionOperatorWithAxis_second_trace_eq`; graph/operator definitions are imported from pinned Evgeny-Theorem sources |
| Δ₃ reduces to triangle holonomies | EXACT | LOW_ORDER_DEFECTS.md, Theorem 1(b); written proof, not locally formalized |
| Every triangle of the gasket graph has exactly one flux edge; Δ₃ = 0 at every level | EXACT (flux placement of the pinned builder) | LOW_ORDER_DEFECTS.md, Theorem 3; geometric proof for the pinned graph and flux placement |
| Δ₄ = −16(3^(m−1) + 1) sin²(θ/2) | LEAN-CHECKED (imported) | Evgeny-Theorem, pinned Lean dependency; imported theorem, not re-proved here |
| Δ_k(m + 1) = 3Δ_k(m) + C_k(θ) for m ≥ m₁(k), every k and θ | EXACT | LEVEL_RECURRENCE.md, Theorem 4; written proof with reproducible locality and copy-structure checks |
| The limits I_k exist; the normalized effective action has a limit for μ > 8 | EXACT | LEVEL_RECURRENCE.md, Corollaries 5 and 6 |
| Sharp starting levels, C_k and I_k for k = 4, …, 20 | EXACT (finite certificate with Theorem 4) | NORMALIZED_LIMITS.md and `computational/certify_closed_forms.py`; finite exact certificates |
| Δ_k(m) < 0 for k = 4, …, 20, all m ≥ 1, θ not a multiple of 2π; I_k < 0 | EXACT (finite certificate) | LEVEL_RECURRENCE.md, Theorem 7; exact real-root counting by Sturm sequences |
| λ_max(H) < λ_max(H_C) | NUMERICALLY REPRODUCED | Levels 1 to 5 and eight angles; no proof |
| Closed forms for k ≥ 21; sharp starting levels and the sign of Δ_k for k ≥ 21 | OPEN | No general certificate or proof is established |
| A field theory with physical content | NOT ESTABLISHED | No physical derivation or phenomenological validation is claimed |
| Link between the SU(2) and signed-flux operators | NOT ESTABLISHED | No proved correspondence between these operator families is claimed |

## References and research artifacts

- Evgeny-Theorem, revision f3f0442c2070d938d72a7487260d1a50784ab687: the Lean dependency used by the local formalization.
- Evgeny-Theorem, revision 7763e6101351876400d062036f69cc4bc56f0a07: the Python graph builder and numerical checks; this revision is one upstream commit later and changes only the upstream README.
- Phi-Genesis and RFT-Cosmology-Genesis: the signed-flux operators and the scalar invariant.
- Evgeny-s-Theory-of-Everything: the synthesis of the programme.
- This repository: LOW_ORDER_DEFECTS.md, LEVEL_RECURRENCE.md, NORMALIZED_LIMITS.md, CLAIMS_AND_EVIDENCE.md, OPEN_PROBLEMS.md and the checks in `computational/`.

