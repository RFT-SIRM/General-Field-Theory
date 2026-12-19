# Source repositories

| Repository | Pinned revision | Used for |
|---|---|---|
| [Evgeny-Theorem](https://github.com/RFT-SIRM/Evgeny-Theorem) | [f3f0442](https://github.com/RFT-SIRM/Evgeny-Theorem/commit/f3f0442c2070d938d72a7487260d1a50784ab687) | Lean dependency: `PointModel2`, `OrientSq`, `CornerLocality`, including `pOpO_sq_diag` used by `ConcreteMoments.lean` |
| [Evgeny-Theorem](https://github.com/RFT-SIRM/Evgeny-Theorem) | [7763e61](https://github.com/RFT-SIRM/Evgeny-Theorem/commit/7763e6101351876400d062036f69cc4bc56f0a07) | Python graph builder, numerical operators and reproducible computations |
| [Phi-Genesis](https://github.com/RFT-SIRM/Phi-Genesis) | [631e5e3](https://github.com/RFT-SIRM/Phi-Genesis/commit/631e5e31bda90428e185613010bf56de61845486) | Signed-flux operators (separate family) |
| [RFT-Cosmology-Genesis](https://github.com/RFT-SIRM/RFT-Cosmology-Genesis) | [4684f2f](https://github.com/RFT-SIRM/RFT-Cosmology-Genesis/commit/4684f2f0e8ca5800997573327ab52f6d3f907f72) | Normalized moment limits |
| [Evgeny-s-Theory-of-Everything](https://github.com/RFT-SIRM/Evgeny-s-Theory-of-Everything) | [a62dc1b](https://github.com/RFT-SIRM/Evgeny-s-Theory-of-Everything/commit/a62dc1b10477a04ccc59b190991b58fe91fcb8ae) | Synthesis and claim ledger |

The two Evgeny-Theorem revisions are intentional. The Lean dependency is pinned to `f3f0442c2070d938d72a7487260d1a50784ab687`; the numerical scripts use `7763e6101351876400d062036f69cc4bc56f0a07`. The latter is one upstream commit later, and the intervening commit changes only the upstream README, not the formalization or operator code. The locked Lean revision is recorded in `lake-manifest.json`; these pins must not be silently collapsed or changed without rechecking the corresponding imports and computations.

## Provenance requirements

For every imported result record the source path, the exact commit, the statement name and its assumptions, and whether it was copied or rechecked.
