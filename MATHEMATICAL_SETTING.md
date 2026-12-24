# Mathematical setting

## 1. The graphs and the operators

The source definitions are in [Evgeny-Theorem](https://github.com/RFT-SIRM/Evgeny-Theorem), file THEOREM.md. Let SG(m) be the Sierpiński-gasket graph of level m, with |V_m| = (3^(m+1) + 3)/2 vertices. The Hilbert space is ℂ^(V_m) ⊗ ℂ², of dimension N_m = 3^(m+1) + 3. Every edge carries a matrix U(a, b) in SU(2), with U(b, a) = U(a, b)†. The flux edge of a face joins its first two vertices; the rotation is U(a, b) for the order a < b of the vertex indices, as in operators.py, and not for the order in which the face lists them. The traces depend on this choice from level 2 on. Two connections are compared at the same angle θ: the non-commuting one, whose axis cycles through x, y, z by triangle index, and the commuting control with the fixed axis z.

The operator is H = D − A, with D the degree matrix and A the block adjacency matrix with blocks U(a, b).

*Imported:* the definitions above. *Status of this section:* definitions.

## 2. Positivity

For unit-norm edge matrices,

```math
\langle\psi,H\psi\rangle=\sum_{\{a,b\}\in E}\bigl\|\psi_a-U(a,b)\,\psi_b\bigr\|^2\;\ge 0 .
```

Hence H is positive semidefinite for both connections. At θ = 0 it is two copies of the graph Laplacian and has a kernel. For θ not a multiple of 2π the numerical spectra at levels 1 to 4 are strictly positive.

*Status:* elementary identity (positivity); the strict positivity at θ ≠ 0 is numerical, for levels 1 to 4.

## 3. The field and its effective action

A field is a vector ψ in the Hilbert space. The Gaussian action is S[ψ] = ⟨ψ, (H + μ)ψ⟩ with a mass parameter μ > 0. For the complex Gaussian integral

```math
Z(\mu)=\int e^{-S[\psi]}\,d\psi
=\frac{\pi^{N_m}}{\det(H+\mu)} ,
\qquad
\Gamma_m(\mu,\theta)=\log\det(H+\mu)=\mathrm{Tr}\log(H+\mu).
```

The mass μ removes the zero mode at θ = 0.

**Gauge invariance.** If the edge matrices are changed by vertex gauge matrices g_a in SU(2), U(a, b) ↦ g_a U(a, b) g_b†, then H is conjugated by the block-diagonal unitary g. Its spectrum, and with it every trace and Γ_m, does not change. The gauge-invariant data of the connection are the holonomies of closed loops.

*Status:* definitions and standard facts. Gauge invariance of the traces is also tested in Evgeny-Theorem.

## 4. The first proposition

Let H be the non-commuting operator and H_C the commuting control. Write Δ_k = Tr H^k − Tr H_C^k.

**Proposition 4.1.** For μ larger than the operator norms,

```math
\Gamma_m(\mu,\theta)-\Gamma_m^{\mathrm C}(\mu,\theta)
=\sum_{k\ge1}\frac{(-1)^{k+1}}{k\,\mu^{k}}\,\Delta_k ,
```

and the norms of H and H_C are at most 8 on the gasket graph. The terms with k = 1, 2, 3 vanish, and

```math
\Delta_4=-16\,\bigl(3^{m-1}+1\bigr)\sin^2\left(\frac{\theta}{2}\right).
```

Therefore

```math
\Gamma_m-\Gamma_m^{\mathrm C}
=\frac{4\,(3^{m-1}+1)\sin^2(\theta/2)}{\mu^{4}}+O(\mu^{-5}) .
```

*Proof outline.* The series is the expansion of log(μ + H) in powers of H/μ, which converges when μ exceeds the norm; the norm is at most the largest degree plus the norm of A, hence at most 8. Tr H is the sum of the degrees for both connections. Tr H² also agrees, because the edge matrices are unitary. Tr H³ differs only through the traces of triangle holonomies, and each triangle carries one non-trivial rotation, whose trace does not depend on its axis. The value of Δ_4 is the theorem of Evgeny-Theorem.

*Status:* the value of Δ_4 is **LEAN-CHECKED (imported)** from Evgeny-Theorem. Δ_1 = Δ_2 = 0 have a written proof for any finite simple graph with the same diagonal term and two unitary edge connections in [LOW_ORDER_DEFECTS.md](LOW_ORDER_DEFECTS.md), Theorem 1. In addition, the local Lean declarations `UnitaryMoments.first_two_moment_defects_eq_zero` and `ConcreteMoments.connectionOperatorWithAxis_first_trace_eq` / `connectionOperatorWithAxis_second_trace_eq` check the generic finite-block identities and their concrete specialization to the two gasket operators for every level and angle. The reduction of Δ_3 to triangle holonomies and Statement T (every gasket triangle has exactly one flux edge) are written proofs in `LOW_ORDER_DEFECTS.md`, Theorems 1 and 3; both are also checked in Lean for the pinned Lean graph model (`StatementT.lean`, `ConcreteThirdMoment.lean`). The series statement is a standard expansion.

## 5. Per-site normalization

Dividing by the dimension N_m, the fourth-order coefficient of the normalized effective action difference has the limit

```math
\lim_{m\to\infty}\frac{\Delta_4}{N_m}=-\frac{16}{9}\sin^2\left(\frac{\theta}{2}\right).
```

The limits of the normalized sixth, eighth, tenth and twelfth moments are Lean-checked in RFT-Cosmology-Genesis, with the starting levels and boundaries recorded there. This is the first place where the programme's results enter a field-theoretic quantity: the large-μ expansion of the effective action per degree of freedom, up to order 12 in the even terms.

*Status:* **imported** for the even moments. The odd defects k = 5, 7 do not vanish. Every defect satisfies a level recurrence Δ_k(m + 1) = 3Δ_k(m) + C_k from an explicit level on (proved in [LEVEL_RECURRENCE.md](LEVEL_RECURRENCE.md), Theorem 4); the constants and the sharp starting levels are exact for k ≤ 20 ([NORMALIZED_LIMITS.md](NORMALIZED_LIMITS.md), `computational/certify_closed_forms.py`).
