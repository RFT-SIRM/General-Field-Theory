<h1 align="center">General Field Theory</h1>

<p align="center">
  <sub>RFT-SIRM / RESEARCH CONSTELLATION / EVIDENCE · THEORY · COMPUTATION</sub>
</p>

<p align="center">
  <a href="https://github.com/RFT-SIRM/Evgeny-Theorem/blob/main/THEOREM.md"><img src="docs/badges/theorem.svg" width="151" height="31" alt="Evgeny Theorem: origin invariant"></a>
</p>

<p align="center">
  <a href="https://github.com/RFT-SIRM/Phi-Genesis/blob/main/docs/spectral-limit.md"><img src="docs/badges/phi-genesis.svg" width="151" height="31" alt="Phi-Genesis spectral limit"></a>&nbsp;&nbsp;
  <a href="https://github.com/RFT-SIRM/RFT-Cosmology-Genesis/blob/main/RESEARCH_STATUS.md"><img src="docs/badges/cosmology.svg" width="151" height="31" alt="RFT Cosmology Genesis research status"></a>
</p>

<p align="center">
  <a href="https://github.com/RFT-SIRM/RFT-QPU-Sierpinski"><img src="docs/badges/qpu-sierpinski.svg" width="151" height="31" alt="RFT QPU Sierpinski architecture"></a>&nbsp;&nbsp;
  <a href="https://github.com/RFT-SIRM/Evgeny-s-Theory-of-Everything"><img src="docs/badges/synthesis.svg" width="151" height="31" alt="Evgeny's Theory of Everything research synthesis"></a>&nbsp;&nbsp;
  <a href="https://github.com/RFT-SIRM/RFT-Riemann-Hypothesis"><img src="docs/badges/riemann-research.svg" width="151" height="31" alt="RFT-SIRM Riemann Hypothesis research"></a>
</p>

<p align="center">
  <a href="https://github.com/RFT-SIRM/General-Field-Theory/blob/main/DISSERTATION.md"><img src="docs/badges/general-field-theory.svg" width="151" height="31" alt="General Field Theory dissertation and model"></a>&nbsp;&nbsp;
  <a href="https://github.com/RFT-SIRM/SIRM-Financial-Infrastructure"><img src="docs/badges/sirm-financial.svg" width="151" height="31" alt="SIRM financial infrastructure formal state model"></a>&nbsp;&nbsp;
  <a href="https://github.com/RFT-SIRM/ARITHION"><img src="docs/badges/arithion.svg" width="151" height="31" alt="ARITHION typed language and exact computing core"></a>&nbsp;&nbsp;
  <a href="https://github.com/RFT-SIRM/UltraCore-RFT"><img src="docs/badges/ultracore.svg" width="151" height="31" alt="UltraCore RFT research and evidence portal"></a>
</p>

<p align="center">
  <a href="https://github.com/RFT-SIRM/General-Field-Theory/actions/workflows/lean-formalization.yml"><img src="https://raw.githubusercontent.com/RFT-SIRM/General-Field-Theory/readme-status/docs/badges/lean-status.svg" width="151" height="31" alt="Lean formalization status"></a>&nbsp;&nbsp;
  <a href="https://github.com/RFT-SIRM/General-Field-Theory/blob/main/NORMALIZED_LIMITS.md"><img src="docs/badges/exact-certificates.svg" width="151" height="31" alt="Exact finite certificates for orders 4 to 20"></a>&nbsp;&nbsp;
  <a href="https://github.com/RFT-SIRM/General-Field-Theory/actions/workflows/documentation-integrity.yml"><img src="https://raw.githubusercontent.com/RFT-SIRM/General-Field-Theory/readme-status/docs/badges/audit-status.svg" width="151" height="31" alt="Documentation and numerical audit status"></a>&nbsp;&nbsp;
  <a href="https://github.com/RFT-SIRM/General-Field-Theory/actions/workflows/arithion-verification.yml"><img src="https://raw.githubusercontent.com/RFT-SIRM/General-Field-Theory/readme-status/docs/badges/arithion-status.svg" width="151" height="31" alt="ARITHION certificate verification status"></a>&nbsp;&nbsp;
  <a href="https://github.com/RFT-SIRM/General-Field-Theory/blob/main/LICENSE"><img src="docs/badges/license.svg" width="151" height="31" alt="Apache 2.0 license"></a>
</p>

<p align="center">
  <img src="docs/gasket.svg" width="620" alt="Sierpinski gasket with one rotating edge in every small triangle">
</p>

**Interactive explorer:** [page source](docs/index.html) and [build script](scripts/build_site.py). The public GitHub Pages deployment is not enabled yet.

**[Version 1.1.0 release notes](https://github.com/RFT-SIRM/General-Field-Theory/releases/tag/v1.1.0)** — complete mathematical description, rendered formulas, verification boundaries and reproduction commands.

## In plain words

Put a two-component field on a fractal graph. On one edge of every smallest triangle the field is rotated, about an axis that either cycles x, y, z or stays fixed. Counting closed walks of length k shows the difference between the two. It vanishes for k = 1, 2, 3, first appears at k = 4, and from a known level on it follows the rule Δ_k(m+1) = 3Δ_k(m) + C.

## How it is checked

| Layer | What it checks |
|---|---|
| Lean 4 | Statements about a graph model of the pinned sources, listed in the [claim ledger](CLAIMS_AND_EVIDENCE.md) |
| Exact Python certificates | Constants, starting levels and signs for k = 4 to 20 |
| [ARITHION](https://github.com/RFT-SIRM/ARITHION) | A second, independent verification of the stored polynomials. ARITHION is the programme's experimental typed language and exact computing core; here it checks and does not derive |

---

**Status: first results, version 1.1 of the dissertation.** This repository defines a finite-graph field model, its SU(2) connection operators and the associated effective-action trace defects within the RFT-SIRM programme. Its evidence is deliberately separated: the generic first-, second- and third-trace identities and their concrete specialization to the non-commuting gasket operator and its commuting control are checked locally in Lean 4.33.1 (the third moment through Statement T for the pinned Lean graph model: every triangle contains exactly one flux edge); the level recurrence is checked there as well, for the Lean graph model: locality of diagonal blocks of matrix powers, the comparison of local defects between SG(m) and the three copies in SG(m+1), the level independence of the neighbourhoods of the corners and of the three glue vertices, and the resulting recurrence Δ_k(m+1) = 3Δ_k(m) + C for every order k ≥ 2 and angle θ from the starting level m₁(k) of Theorem 4; the fourth-moment identity is imported from Evgeny-Theorem; and the link between the Lean graph model and the Python builder (cross-checked by exported data for the levels 1 to 5), the sharp starting levels and the values of the constants, and the exact finite certificates through order 20 are supported by written proofs and reproducible computations, but are not yet formalized in Lean here. No physical content is claimed. Every statement is marked with its evidence status, and results inherited from other repositories are marked as imported.

## From the first invariant to the general field model

The starting point is the normalized fourth-moment invariant in [Evgeny-Theorem](https://github.com/RFT-SIRM/Evgeny-Theorem/blob/7763e6101351876400d062036f69cc4bc56f0a07/README.md): at the reference angle \(\theta=\pi/2\), its limit is \(-8/9\). This is an exact invariant of a specified Sierpiński-gasket graph operator, not a measured physical constant.

General Field Theory extends that single result in three directions:

- **Graph refinement.** Each new gasket level is assembled from three lower-level copies. The Hilbert-space dimension grows with the graph refinement; the level index is a graph index, not physical time.
- **Moment order.** The level recurrence is established for every order. The normalized moment limits exist for all orders, while exact finite certificates for the constants, sharp starting levels and signs currently cover orders 4 through 20.
- **Effective action.** For mass parameter \(\mu>8\), the normalized effective-action difference has a limit. The finite closed forms through order 20 give a reproducible exact window into that limiting series.

The verification chain has separate roles: Lean 4.33.1 checks the first three trace-moment identities and the all-order recurrence for the pinned Lean graph model; the fourth-moment theorem is imported from Evgeny-Theorem; exact Python certificates use modular arithmetic and the Chinese remainder theorem; ARITHION independently checks the stored polynomial certificates. The correspondence between the Lean graph model and the Python graph builder is cross-checked for levels 1 to 5, not proved for every level.

This is computational and mathematical validation of a finite-graph model, not a laboratory field test. No physical continuum limit, gravity, Standard Model content or measured field realization is claimed.

![Research trajectory from the normalized fourth-moment invariant to the all-order field model, exact certificates and effective-action limit](docs/research-trajectory.svg)

## The RFT-SIRM research programme

Five repositories by Evgeny Zaprudnov form one research programme.

| Repository | Subject | Established | Open |
|---|---|---|---|
| [Evgeny-Theorem](https://github.com/RFT-SIRM/Evgeny-Theorem) | SU(2)-connected operators on Sierpiński gaskets and simplices | Exact fourth-moment identity at every level, on the gasket and on simplices of every dimension d ≥ 2 (Lean) | Lean proofs of some finite certificates for higher moments |
| [Phi-Genesis](https://github.com/RFT-SIRM/Phi-Genesis) | Spectrum of signed and signless gasket Laplacians | Convergence of the least eigenvalue and the quadratic root-shift law (Lean) | Effective error bound, exceptional set, link to the external operator |
| [RFT-Cosmology-Genesis](https://github.com/RFT-SIRM/RFT-Cosmology-Genesis) | A scalar spectral invariant and reduced cosmology models | Exact limit of the invariant (Lean); numerically, no radiation-like phase in the radion / Wilson-line zero modes | Physical derivation of the coupling; a radiation sector |
| [Evgeny-s-Theory-of-Everything](https://github.com/RFT-SIRM/Evgeny-s-Theory-of-Everything) | Synthesis, dissertation and evidence ledger | Pinned source revisions and a claim-by-claim status record | A proved bridge between the operator families |
| General-Field-Theory (this repository) | Charged two-component fields on the programme's graphs and their effective action | Written proofs and exact finite certificates; local Lean checks for first, second and third trace moments, for Statement T on the Lean graph model and for the level recurrence (from the starting level of Theorem 4, with an unidentified constant); imported fourth-moment theorem | Lean formalization of the sharp starting levels and the finite certificates; remaining questions in [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md) |

The operators and models differ: a result in one repository does not carry over to another without a proof. The name “Theory of Everything” denotes the programme, not a completed physical theory.

## The first object

On the Sierpiński-gasket graph of level m, a two-component complex field ψ lives on the vertices and an SU(2) matrix on every edge. The quadratic action is S = ⟨ψ, Hψ⟩ with the operator H of [Evgeny-Theorem](https://github.com/RFT-SIRM/Evgeny-Theorem). The effective action of the field is log det(H + μ). Its dependence on the connection starts, at large μ, with exactly the fourth-moment trace defect proved in Evgeny-Theorem. See [MATHEMATICAL_SETTING.md](MATHEMATICAL_SETTING.md).

## Documents

| File | Content |
|---|---|
| [DISSERTATION.md](DISSERTATION.md) | The dissertation: setting, proofs, exact certificates, limitations and open problems |
| [CHARTER.md](CHARTER.md) | Scope, rules and what counts as a result |
| [MATHEMATICAL_SETTING.md](MATHEMATICAL_SETTING.md) | Definitions and the first proposition |
| [NORMALIZED_LIMITS.md](NORMALIZED_LIMITS.md) | The limits of the defects per degree of freedom, exact for orders 4 to 20 |
| [LOW_ORDER_DEFECTS.md](LOW_ORDER_DEFECTS.md) | Proof that the defects of orders 1, 2 and 3 vanish (Statement T), with the reduction of order 3 to triangles |
| [LEVEL_RECURRENCE.md](LEVEL_RECURRENCE.md) | Proof of the level recurrence Δ_k(m + 1) = 3Δ_k(m) + C_k for every order k, and the existence of the normalized limits |
| [ROADMAP.md](ROADMAP.md) | Phases with acceptance criteria |
| [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md) | Precisely stated questions |
| [CLAIMS_AND_EVIDENCE.md](CLAIMS_AND_EVIDENCE.md) | Claim ledger |
| [references/SOURCE_REPOSITORIES.md](references/SOURCE_REPOSITORIES.md) | Pinned upstream revisions |

## Reproducing the checks

The Lean project uses Lean 4.33.1 and the exact dependencies recorded in `lake-manifest.json`. From the repository root, run:

```bash
lake exe cache get
lake build GeneralFieldTheory
```

The following commands reproduce the Python and numerical checks:

```bash
git clone https://github.com/RFT-SIRM/Evgeny-Theorem external/Evgeny-Theorem
git -C external/Evgeny-Theorem checkout 7763e6101351876400d062036f69cc4bc56f0a07
pip install numpy sympy
python computational/check_effective_action.py
git clone https://github.com/RFT-SIRM/ARITHION external/ARITHION
git -C external/ARITHION checkout 57f6454d4caecd32f795beae703561c881d8bdf8
pip install ./external/ARITHION
python computational/arithion_verify.py   # second verification of the certificates, a few minutes
python scripts/check_docs.py
python -m unittest discover -s tests
```

## What is not claimed

No physical field theory, no continuum limit, no gravity, no Standard Model content, no connection with observations, and no bridge between the SU(2) operators and the signed-flux operators of Phi-Genesis is claimed.

## License and citation

The source code, documentation and configuration in this repository are licensed under Apache-2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE). Upstream projects remain separate works with their own licenses and notices.

**Zenodo archive:** [Concept DOI 10.5281/zenodo.25588996](https://doi.org/10.5281/zenodo.25588996). The archived **v1.1.0** source snapshot has the version-specific DOI [10.5281/zenodo.25588997](https://doi.org/10.5281/zenodo.25588997). Use a version-specific DOI when citing one exact archive, and the concept DOI when referring to the software across versions.

Citation metadata for the repository version is maintained in [CITATION.cff](CITATION.cff).

---

## Authorship and research passport

**Evgeny Zaprudnov**  
*Research author · RFT-SIRM Research*

| | |
|---|---|
| Work | General Field Theory, dissertation version 1.1, software release [v1.1.0](https://github.com/RFT-SIRM/General-Field-Theory/releases/tag/v1.1.0) |
| Programme | RFT-SIRM |
| ORCID | [0009-0007-8052-390X](https://orcid.org/0009-0007-8052-390X) |
| Verification | Lean 4.33.1 (local statements, see the claim ledger); ARITHION v0.2.1 (certificates) |
| License | Apache-2.0 |
| Citation | [CITATION.cff](CITATION.cff) |
