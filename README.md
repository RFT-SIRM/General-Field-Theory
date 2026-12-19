# General Field Theory

**Status: first results, version 1.0 of the dissertation.** This repository defines the objects, rules and questions of a field theory built on the graphs and operators of the RFT-SIRM programme. Its theorems of its own are Statement T, with the consequence that the defects of orders 1, 2 and 3 vanish at every level (LOW_ORDER_DEFECTS.md), and the level recurrence of the defects of every order, with the existence of the normalized limits and the negativity of the defects for orders up to 20 (LEVEL_RECURRENCE.md); the constants and closed forms are exact finite certificates for orders up to 20. None of it is checked by a proof assistant, and no physical content is claimed. Every statement is marked with its evidence status, and results inherited from other repositories are marked as imported.

## The RFT-SIRM research programme

Five repositories by Evgeny Zaprudnov form one research programme.

| Repository | Subject | Established | Open |
|---|---|---|---|
| [Evgeny-Theorem](https://github.com/RFT-SIRM/Evgeny-Theorem) | SU(2)-connected operators on Sierpiński gaskets and simplices | Exact fourth-moment identity at every level, on the gasket and on simplices of every dimension d ≥ 2 (Lean) | Lean proofs of some finite certificates for higher moments |
| [Phi-Genesis](https://github.com/RFT-SIRM/Phi-Genesis) | Spectrum of signed and signless gasket Laplacians | Convergence of the least eigenvalue and the quadratic root-shift law (Lean) | Effective error bound, exceptional set, link to the external operator |
| [RFT-Cosmology-Genesis](https://github.com/RFT-SIRM/RFT-Cosmology-Genesis) | A scalar spectral invariant and reduced cosmology models | Exact limit of the invariant (Lean); numerically, no radiation-like phase in the radion / Wilson-line zero modes | Physical derivation of the coupling; a radiation sector |
| [Evgeny-s-Theory-of-Everything](https://github.com/RFT-SIRM/Evgeny-s-Theory-of-Everything) | Synthesis, dissertation and evidence ledger | Pinned source revisions and a claim-by-claim status record | A proved bridge between the operator families |
| General-Field-Theory (this repository) | Charged two-component fields on the programme's graphs and their effective action | Written proofs and exact finite certificates for the trace defects of the effective action; not Lean-checked | Everything in [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md) |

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

```bash
git clone https://github.com/RFT-SIRM/Evgeny-Theorem external/Evgeny-Theorem
git -C external/Evgeny-Theorem checkout 7763e6101351876400d062036f69cc4bc56f0a07
pip install numpy sympy
python computational/check_effective_action.py
python scripts/check_docs.py
python -m unittest discover -s tests
```

## What is not claimed

No physical field theory, no continuum limit, no gravity, no Standard Model content, no connection with observations, and no bridge between the SU(2) operators and the signed-flux operators of Phi-Genesis is claimed.

## License and citation

Apache-2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE). Citation metadata is in [CITATION.cff](CITATION.cff).
