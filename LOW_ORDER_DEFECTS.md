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

**Statement T.** Every triangle of the gasket graph contains exactly one flux edge.

*Status.* Statement T is verified by exhaustive enumeration for m = 1, …, 6 (`computational/check_triangles.py`, run by CI against the pinned Evgeny-Theorem). A proof for every m depends on the vertex numbering that fixes the flux edges and is **not** given here. The upstream Lean development proves the locality of triangles within a block for the simplex model.

**Consequence.** By Corollary 2, Δ_3 = 0 on the gasket for m ≤ 6 for every choice of diagonal D, and for every m if Statement T holds. Δ_1 = Δ_2 = 0 holds for every m by Theorem 1.
