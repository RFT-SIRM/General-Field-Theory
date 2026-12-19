# Charter

## Purpose

To build, step by step and with checkable statements, a field theory on the self-similar graphs studied in the RFT-SIRM programme, and to find out which of its properties can be proved, which can only be computed, and which fail.

## Scope

In scope: fields on the graphs of Evgeny-Theorem and Phi-Genesis; their gauge-invariant observables; effective actions; limits as the refinement level grows; exact finite-level identities; formal proofs where feasible.

Out of scope until a derivation exists: gravity, the Standard Model, any claim about nature.

## Rules

1. **Every claim has a status:** use the exact categories in `CLAIMS_AND_EVIDENCE.md`: `LEAN-CHECKED (local)`, `LEAN-CHECKED (imported)`, `EXACT`, `NUMERICALLY REPRODUCED`, `OPEN`, or `NOT ESTABLISHED`. Distinguish a theorem checked in this repository from a theorem imported from another repository.
2. **Imports are pinned.** A result from another repository is cited with a commit, a statement name and its assumptions, and is marked as imported.
3. **No transfer without proof.** A theorem about one family of operators is not used for another family. This applies to the SU(2) operators of Evgeny-Theorem and the signed-flux operators of Phi-Genesis.
4. **Definitions before results.** An object is defined precisely, with its domain and conventions, before any statement about it is recorded.
5. **Negative results are recorded.** A conjecture that fails a check stays in the ledger with the check that refuted it.
6. **Numerical evidence is not proof.** It is kept separately and with its parameters.

## What counts as a result

A statement with a precise hypothesis, a proof or a reproducible exact computation, a pinned dependency, and an entry in the claim ledger.
