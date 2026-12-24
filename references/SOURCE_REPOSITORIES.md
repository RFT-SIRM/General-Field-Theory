# Source repositories

| Repository | Pinned revision | Used for |
|---|---|---|
| [Evgeny-Theorem](https://github.com/RFT-SIRM/Evgeny-Theorem) | [7763e61](https://github.com/RFT-SIRM/Evgeny-Theorem/commit/7763e6101351876400d062036f69cc4bc56f0a07) | Python graph builder, numerical operators and reproducible computations; the Lean package lock resolves to revision `f3f0442c2070d938d72a7487260d1a50784ab687` as described below |
| [Phi-Genesis](https://github.com/RFT-SIRM/Phi-Genesis) | [631e5e3](https://github.com/RFT-SIRM/Phi-Genesis/commit/631e5e31bda90428e185613010bf56de61845486) | Signed-flux operators (separate family) |
| [RFT-Cosmology-Genesis](https://github.com/RFT-SIRM/RFT-Cosmology-Genesis) | [4684f2f](https://github.com/RFT-SIRM/RFT-Cosmology-Genesis/commit/4684f2f0e8ca5800997573327ab52f6d3f907f72) | Normalized moment limits |
| [Evgeny-s-Theory-of-Everything](https://github.com/RFT-SIRM/Evgeny-s-Theory-of-Everything) | [a62dc1b](https://github.com/RFT-SIRM/Evgeny-s-Theory-of-Everything/commit/a62dc1b10477a04ccc59b190991b58fe91fcb8ae) | Synthesis and claim ledger |
| [ARITHION](https://github.com/RFT-SIRM/ARITHION) | [57f6454](https://github.com/RFT-SIRM/ARITHION/commit/57f6454d4caecd32f795beae703561c881d8bdf8) (release v0.2.1, Apache-2.0, [doi:10.5281/zenodo.25558139](https://doi.org/10.5281/zenodo.25558139)) | Verification tool only: exact SU(2) elements, Q-equality kernel v0.2 and independent verifier; no mathematical result is imported |

The two Evgeny-Theorem revisions are intentional. The Python and numerical workflows check out `7763e6101351876400d062036f69cc4bc56f0a07`; the Lean package lock in `lake-manifest.json` resolves to `f3f0442c2070d938d72a7487260d1a50784ab687`, because that is the source revision used to build the formalization. The former is exactly one upstream commit later than the latter. The intervening commit changes only the upstream README and does not change the formalization or operator code. Both identifiers are recorded here, but only one linked source-table row is used for Evgeny-Theorem so that the documentation-integrity check counts one pin for each of the four programme repositories and one for the ARITHION tool. These pins must not be silently collapsed or changed without rechecking the corresponding imports and computations.

## Provenance requirements

For every imported result record the source path, the exact commit, the statement name and its assumptions, and whether it was copied or rechecked.
