# The level recurrence of the defects

This note proves that the defects Δ_k(m) = Tr H^k − Tr H_C^k of the gasket satisfy an affine recurrence in the level m, for every order k and every angle θ, and gives an explicit sufficient starting level. It does not determine the constants or the sharp starting level. For the Lean graph model the recurrence from m₁(k), k ≥ 2, is also checked in Lean (`RemainderSum.levelDefect_recurrence_log`).

## 1. Setting and statement

SG(m), its vertex numbering, its faces and the operators H (axis x, y, z by face index mod 3) and H_C (axis z) are those of `src/graph/sg_graph.py` and `src/operators/operators.py` in the pinned Evgeny-Theorem. The matrix of a flux edge is placed on the pair of its vertices in increasing index order: the block (a, b) with a < b is −U and the block (b, a) is −U†. All other edges carry the identity.

For k ≥ 1 put r = ⌊k/2⌋ and

```math
m_1(k)=\min\{m\ge 1:\ 2^m>2r\}.
```

**Theorem 4.** For every k ≥ 1 and every real θ there is a number C_k(θ) such that

```math
\Delta_k(m+1)=3\,\Delta_k(m)+C_k(\theta)\qquad\text{for all } m\ge m_1(k).
```

Here m₁(k) = 3 for 2 ≤ r ≤ 3, that is k = 4, …, 7, and m₁(k) = 4 for 4 ≤ r ≤ 7, that is k = 8, …, 15. The level m₁(k) is only sufficient: numerically the recurrence starts earlier (Section 5).

**Corollary 5.** For every k the limit I_k(θ) = lim Δ_k(m)/N_m exists, and I_k(θ) = (Δ_k(m₁) + C_k/2)/3^(m₁+1) (Lemma 1 of NORMALIZED_LIMITS.md).

**Corollary 6.** For μ larger than the norm bound 8, the limit of (Γ_m − Γ_m^C)/N_m exists and equals Σ_{k≥4} (−1)^(k+1) I_k(θ)/(k μ^k). Indeed |Δ_k| ≤ 2·8^k·N_m, so the series converges uniformly in m after division by N_m (NORMALIZED_LIMITS.md, Section 4), and each term has a limit by Corollary 5. The values of I_k for k ≥ 9 and the sum of the series are not obtained here.

## 2. Locality

**Lemma 1.** For a vertex x of a graph with the operator H = D − A, the diagonal block (H^k)_xx depends only on the vertices at distance at most r = ⌊k/2⌋ from x, the edge matrices between them and their degrees.

*Proof.* (H^k)_xx is the sum over sequences x = v₀, v₁, …, v_k = x of products of factors in which every step either stays at the vertex (factor d_v) or moves along an edge (factor −U). The distance from x to v_i is at most min(i, k − i) ≤ r. ∎

Put δ_k(x) = tr(H^k)_xx − tr(H_C^k)_xx, so that Δ_k = Σ_x δ_k(x). By Lemma 1, δ_k(x) depends only on the decorated ball of radius r around x.

## 3. Three copies

Let c₀ = (0,0), c₁ = (1,0), c₂ = (0,1) be the corners of SG(m). The graph SG(m + 1) is the union of the three images φ_j(SG(m)), φ_j(p) = p/2 + o_j with o₀ = (0,0), o₁ = (1/2,0), o₂ = (0,1/2), where vertices with equal coordinates are identified.

**Lemma 2.** For m ≥ 1:

1. The three copies are edge-disjoint and cover all edges; two copies share exactly one vertex (a glue vertex), which is a corner of both; the three remaining corners are the corners of SG(m + 1).
2. The face i of copy j is the face j·3^m + i of SG(m + 1). Since 3 divides 3^m, its axis is i mod 3, the same as in SG(m). The same holds for H_C.
3. The numbering of the vertices is by first appearance, copy by copy. Consequently φ₀ and φ₁ preserve the order of the vertex indices, and φ₂ preserves it except possibly for pairs containing the vertex φ₂(c₁). Hence, for every edge of a copy, the matrix is that of SG(m), except possibly on the flux edge at the corner c₁ of copy 2, where it may be replaced by its adjoint.

*Proof.* Parts 1 and 2 follow from the construction of `sg_graph.py` (and are checked for m ≤ 5 by `computational/check_copy_structure.py`). For part 3: vertex 0 of SG(m) is c₀ and has the smallest index. In φ₁ the only vertex that is not new is φ₁(c₀), which was created in copy 0 and therefore precedes all new vertices; the new vertices are numbered in increasing order of their preimages. So φ₁ preserves the order. In φ₂ the vertices φ₂(c₀) (created in copy 0) and φ₂(c₁) (created in copy 1) are old, all others are new and numbered increasingly. The pair (c₀, x) keeps its order, because φ₂(c₀) precedes φ₂(c₁) and all new vertices. A pair (c₁, x) with x new may be reversed. The vertex c₁ has degree 2; one of its edges is the diagonal edge of the corner face, which carries the identity, and the other is the horizontal flux edge of that face. Only the second can change. ∎

Numerically, the reversal does occur, exactly on the flux edge at c₁ of copy 2 (the face (3^m − 1)/2), for m = 1, …, 4. It makes copy 2 not unitarily equivalent to SG(m): the spectra differ by between 10⁻² and 6·10⁻² (θ = 0.7, m = 1, 2, 3). This is why the argument below treats the corners separately.

## 4. Proof of Theorem 4

Fix k, r = ⌊k/2⌋ and m ≥ 1. In SG(m) let N_m be the sum of δ_k(x) over the vertices at distance at most r from a corner (the near set), and F_m the sum over the other vertices (the far set), so Δ_k(m) = F_m + N_m.

**Step 1 (far vertices).** Let x be a far vertex of SG(m) and y = φ_j(x). The ball of radius r around y in SG(m + 1) lies inside copy j, because a path leaving the copy passes through one of its corners, and these are at distance more than r from x. The degrees of the vertices of the ball are those of SG(m), since only the corners of a copy change their degree. The flipped edge of Lemma 2 contains the vertex φ₂(c₁), a corner of copy 2, which is not in the ball. By Lemma 1, δ_k(y) = δ_k(x). The images of the far sets of the three copies are disjoint, so with R_{m+1} the sum of δ_k over the remaining vertices of SG(m + 1),

```math
\Delta_k(m+1)=3F_m+R_{m+1},\qquad \Delta_k(m+1)-3\Delta_k(m)=R_{m+1}-3N_m. \tag{1}
```

This identity holds for every m ≥ 1 and is checked numerically in `computational/check_locality_recurrence.py`.

**Step 2 (corner balls).** The graph distance between two corners of SG(m) is at least 2^m, since each edge has Euclidean length 2^(−m) and the corners are at Euclidean distance 1. Let ρ ≤ 2^m − 1. The ball of radius ρ around a corner c of SG(m + 1) lies in the copy that contains c (copy 0, 1, 2 for c₀, c₁, c₂), it does not contain the other corners of that copy, and the flipped edge of Lemma 2 is not inside it. By Lemma 2 the ball is therefore isomorphic, with its degrees and edge matrices, to the ball of radius ρ around c in SG(m).

**Step 3 (stability).** Let 2^m > 2r. Then 2r ≤ 2^m − 1, the near regions of the three corners are disjoint, and δ_k(x) for a near vertex x depends on the ball of radius r around x, contained in the ball of radius 2r around the corner. By Step 2, N_{m+1} = N_m.

The remaining vertices of SG(m + 1) form the near regions of the three corners of SG(m + 1) and the near regions of the three glue vertices. The first are described by Step 2. A glue vertex g is a corner of two copies; the ball of radius 2r around g consists of the two corner balls of radius 2r of these copies, joined at g, with the degree 4 at g and, in copy 2, the flipped edge at φ₂(c₁). By Step 2 and Lemma 2 the same description holds in SG(m + 2) with SG(m + 1) in place of SG(m), because the corner balls of radius 2r ≤ 2^m − 1 of SG(m) and SG(m + 1) are isomorphic, and the flip sits at the same place. Hence R_{m+2} = R_{m+1}.

**Conclusion.** By (1), for 2^m > 2r the difference Δ_k(m + 1) − 3Δ_k(m) = R_{m+1} − 3N_m does not depend on m. Call it C_k(θ). ∎

The proof is exact for every real θ and does not use the values of the matrices, only their position; so it applies equally to Tr H^k and Tr H_C^k separately.

## 5. What is and is not established

- For k = 4: C₄ = 32 sin²(θ/2), as the upstream formula Δ_4 = −16(3^(m−1) + 1) sin²(θ/2) gives; the check prints 3.762525 at θ = 0.7. The upstream formula holds from m = 1, earlier than m₁(4) = 3.
- `computational/check_locality_recurrence.py` verifies, for k = 4, …, 12 at θ = 0.7 and 2.0, the locality of δ_k for far vertices (levels up to 5), the identity (1), the equality N_m = N_{m+1} for 2^m > 2r, and the constancy of Δ_k(m + 1) − 3Δ_k(m) from m₁(k) up to the level m + 1 = 6.
- The sharp starting levels are smaller than m₁(k): 1 for k = 4, 5; 2 for k = 6, …, 10; 3 for k = 11, …, 18; 4 for k = 19, 20. They jump at k = 6, 11 and 19, and they are established exactly for k ≤ 20 by `computational/certify_closed_forms.py` (NORMALIZED_LIMITS.md, Section 2). A pattern m₀(k) = ⌈k/5⌉, which fits k ≤ 15, fails from k = 16. The values for k ≥ 21 (at most m₁(k) = 5 up to k = 31), the reason for the jumps and any law for their positions are not known.
- The constants C_k(θ) are obtained for k ≤ 20 by an exact finite computation (NORMALIZED_LIMITS.md and `computational/data/exact_defect_polynomials.json`). A closed form for every k, or an explanation of their structure, is not obtained.

## 6. The sign of the defects

**Theorem 7 (EXACT, finite certificate).** For k = 4, …, 20, every m ≥ 1 and every θ that is not a multiple of 2π, Δ_k(m) < 0. Moreover I_k(θ) < 0 for these k.

*Proof.* For m = 1, …, 5 the polynomials Δ_k(m)/s² and I_k/s² in c and s are negative at every point of the unit circle: after the substitution s = 2t/(1 + t²), c = (1 − t²)/(1 + t²), the numerator of each is a polynomial in t with no real root (exact real-root counting by Sturm sequences) and a negative value at t = 0, and the remaining point (c, s) = (−1, 0) is checked directly (`computational/certify_closed_forms.py`). Hence Δ_k(m) < 0 for m ≤ 5 whenever s ≠ 0. For m ≥ 5 the recurrence holds (m₁(k) ≤ 5 for k ≤ 31), so Δ_k(m) + C_k/2 = 3^(m−5)(Δ_k(5) + C_k/2) with Δ_k(5) + C_k/2 = 3^6 I_k < 0, and therefore Δ_k(m) = Δ_k(5) + (3^(m−5) − 1)(Δ_k(5) + C_k/2) ≤ Δ_k(5) < 0. ∎

*Numerical observation (not a proof).* For large k at a fixed level, the sign of Δ_k is the sign of λ_max(H) − λ_max(H_C). In all computed cases (levels 1 to 5, θ = 0.3, 1, 2, 3, π, 4, 5.5, 6) the largest eigenvalue of H is smaller than that of the control by between 10⁻³ and 0.15; the gap is smallest near θ = 2π. If this holds for every level and angle, then Δ_k < 0 for all large k at every level. A proof for every k is open.
