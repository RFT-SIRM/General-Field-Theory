# Low-order defects

This note proves what can be proved for every graph about the differences Δ_k = Tr H^k − Tr H'^k with k = 1, 2, 3, and states exactly what remains for the Sierpiński gasket.

## 1. Setting

Let G be a finite simple graph (no loops, no multiple edges). On every oriented edge (a, b) let U(a, b) be a unitary 2 × 2 matrix, with U(b, a) = U(a, b)†. Let A be the block matrix with the blocks U(a, b) for adjacent a, b and zero otherwise, and let D = diag(d_a) ⊗ I₂ with arbitrary real numbers d_a. Put H = D − A. Let H' be built in the same way from another unitary connection U' on the same graph and with the same D.

## 2. Theorem 1

**(a)** Δ_1 = 0 and Δ_2 = 0.

**(b)** Δ_3 = −(Tr A³ − Tr A'³), and

```math
\mathrm{Tr}\,A^3 = 6\sum_{T}\mathrm{Re}\,\mathrm{tr}\bigl(U_{ab}U_{bc}U_{ca}\bigr),
```

where the sum runs over the triangles T = {a, b, c} of G, each with one chosen orientation.

*Proof.* The matrix A has zero diagonal blocks, so Tr(D^p A) = 0 for every p ≥ 0. Therefore Tr H = Tr D, which does not depend on the connection.

For k = 2,

```math
\mathrm{Tr}\,H^2=\mathrm{Tr}\,D^2-2\,\mathrm{Tr}(DA)+\mathrm{Tr}\,A^2
=\mathrm{Tr}\,D^2+\sum_{a}\sum_{b\sim a}\mathrm{tr}\bigl(U_{ab}U_{ba}\bigr)
=\mathrm{Tr}\,D^2+2\sum_a \deg(a),
```

because U_ab U_ba = U_ab U_ab† = I. This does not depend on the connection.

For k = 3,

```math
\mathrm{Tr}\,H^3=\mathrm{Tr}\,D^3-3\,\mathrm{Tr}(D^2A)+3\,\mathrm{Tr}(DA^2)-\mathrm{Tr}\,A^3 ,
```

using cyclicity of the trace. Here Tr(D²A) = 0, and Tr(DA²) = Σ_a d_a Σ_{b∼a} tr(U_ab U_ba) = 2 Σ_a d_a deg(a) does not depend on the connection. Hence Δ_3 = −(Tr A³ − Tr A'³).

Finally, Tr A³ is the sum of tr(U_ab U_bc U_ca) over the ordered triples (a, b, c) with a ∼ b ∼ c ∼ a. In a simple graph such a triple consists of three distinct vertices, that is of a triangle. Each triangle gives six ordered triples: the three cyclic rotations have the same trace, and the reversed orientation gives the complex-conjugate trace. Tr A³ is real, so the sum is 6 Σ_T Re tr(hol_T). ∎

## 3. Corollary 2

If every triangle has the same real part of the holonomy trace in both connections, then Δ_3 = 0. This holds in particular when every triangle carries exactly one edge with a non-identity matrix in each connection, and these matrices have the same rotation angle but possibly different axes: for U = cos φ·I − i sin φ (n·σ) one has tr U = 2 cos φ, independent of the axis n.

## 4. The condition is necessary in general

If a triangle carries two rotations, the trace depends on the axes. With U_n = cos φ·I − i sin φ (n·σ),

```math
\mathrm{tr}(U_xU_z)=2\cos^2\varphi,
\qquad
\mathrm{tr}(U_zU_z)=2\cos 2\varphi,
```

and the two values differ unless sin φ = 0. So Δ_3 = 0 is a property of the placement of the flux edges, not of unitary connections in general. The test `tests/test_low_order_defects.py` shows both the vanishing and this failure.

## 5. The Sierpiński gasket

On the level-m gasket graph of Evgeny-Theorem, with one flux edge per face, the triangles are of two kinds: the 3^m faces and the 3^(m−1) triangles formed by the three midpoints of each level-1 block, which are not faces.

**Theorem 3 (Statement T).** For every m ≥ 1, every triangle of the gasket graph SG(m) contains exactly one flux edge.

Here SG(m) and its faces are those of `src/graph/sg_graph.py` in the pinned Evgeny-Theorem, and the flux edge of a face (a, b, c) is the edge {a, b}, the first two vertices of the face, as in `computational/check_triangles.py`. Off the flux edges the matrices are the identity.

*Proof.* Write h = 2^(−m).

*Step 1: the edges have three directions.* The vertices of SG(m) are points of the plane. Level 0 has the vertices (0,0), (1,0), (0,1) and the three edges between them, with the vectors (1,0), (−1,1), (0,1). Level m + 1 is the union of the three images of level m under x ↦ x/2 + o with o in {(0,0), (1/2,0), (0,1/2)}; vertices with equal coordinates are identified. These maps halve lengths and preserve directions. By induction, every edge of SG(m) has length h and its vector is ±h(1,0), ±h(0,1) or ±h(1,−1). We call these edges horizontal, vertical and diagonal.

*Step 2: the flux edges are exactly the horizontal edges.* The faces of level 1 are the images (m[0], m[1], m[2]) of the vertices (0,0), (1,0), (0,1), and a face of level m + 1 is the image of a face of level m with the order of its vertices kept. By induction, every face of SG(m) is (p, p + (h,0), p + (0,h)) in this order. So the flux edge of a face is its horizontal edge, and it is the only horizontal edge of the face. Every edge of SG(m) lies in a face: at level 1 the edges are the images of the three edges of the base triangle and the faces are the images of the base triangle, and the property passes from level m to level m + 1 because edges and faces are mapped by the same three maps. Hence a horizontal edge lies in a face and is the flux edge of that face. The set of flux edges is the set of horizontal edges.

*Step 3: an arithmetic lemma.* Let a = (1,0), b = (0,1), c = (1,−1) = a − b. If three vectors from {±a, ±b, ±c} add up to zero, then exactly one of them is ±a, one is ±b and one is ±c. Indeed, let α, β, γ be the sums of the signs of the chosen vectors of type a, b, c. Then αa + βb + γc = (α + γ, β − γ) = 0, so α = −γ and β = γ. Let n_a, n_b, n_c be the numbers of chosen vectors of each type. Then n_a + n_b + n_c = 3, and n_a ≥ |α|, n_b ≥ |β|, n_c ≥ |γ| with the same parities. If γ = 0, then α = β = γ = 0, all three numbers are even and cannot add up to 3. So |γ| ≥ 1, hence n_a, n_b, n_c ≥ 1, and the sum 3 forces n_a = n_b = n_c = 1.

*Step 4: conclusion.* A triangle of SG(m) is a set of three distinct vertices p, q, r that are pairwise adjacent. The vectors q − p, r − q, p − r are edge vectors, so by Step 1 they are h times vectors from {±a, ±b, ±c}, and they add up to zero. By Step 3 exactly one of them is horizontal. By Step 2 the triangle contains exactly one flux edge. ∎

**Remark.** The proof gives more: every triangle of SG(m), the 3^m faces as well as the 3^(m−1) triangles that are not faces, has exactly one edge in each of the three directions. The exhaustive check in `computational/check_triangles.py` (m ≤ 6) and the geometric test `tests/test_statement_t.py` agree with it. The proof concerns the flux placement of the pinned sg_graph.py; another placement needs its own argument.

**Consequence.** By Corollary 2, Δ_3 = 0 on the gasket for every level m and for every choice of the diagonal D. Together with Theorem 1(a), Δ_1 = Δ_2 = Δ_3 = 0 for every m, so the first defect that can be non-zero is Δ_4.

## 6. Lean formalization boundary

The local Lean project formalizes the generic first- and second-moment identities for finite block connections in `TraceMoments.lean` and `UnitaryMoments.lean`. `BlockFlattening.lean` proves that the block representation preserves matrix multiplication, powers and trace. `ConcreteMoments.lean` then proves that the first and second trace defects of the pinned non-commuting gasket operator and its commuting control vanish for every level and angle. `ThirdMoments.lean` reduces the third block trace to triangle holonomies, `GasketTriangleGeometry.lean` proves `no_two_flux_pairs_in_triangle`, and `ConcreteThirdMoment.lean` combines them into `concreteThirdMomentDefect_eq_zero`: the third trace defect of the concrete operators vanishes for every level and angle.

`StatementT.lean` proves Theorem 3 for the Lean graph model: `EdgeB_direction` shows that every edge has one of the six lattice directions, `horizontal_edge_flux` shows that every horizontal unit edge is a flux edge, `triangle_has_flux_pair` shows that every triangle contains a flux edge, and `statementT_exactly_one` combines this with `no_two_flux_pairs_in_triangle`. The identification of the Lean graph model (`EdgeB`, `fluxEdges` of the pinned Evgeny-Theorem Lean sources) with the Python builder `sg_graph.py` is cross-checked by exported data for the levels 1 to 5 (`computational/check_lean_model.py`), not proved. The local Lean result therefore proves Δ_1 = Δ_2 = Δ_3 = 0 for the Lean model.
