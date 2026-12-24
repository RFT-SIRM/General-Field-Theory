# Changelog

## 1.1.1 — 24 December 2026

Presentation and archival preparation only: a research-trajectory overview, a figure, a plain-language introduction, an interactive page and complete Zenodo source metadata. No mathematical statement changed.

## 1.1.0 — 24 December 2026

### Added

- Lean: Statement T for the Lean graph model (every triangle contains exactly one flux edge).
- Lean: the level recurrence from the starting level m₁(k) of Theorem 4 for every k ≥ 2.
- A cross-check of the Lean graph model against the Python graph builder for the levels 1 to 5.
- A second verification of the stored defect polynomials (levels 1 to 6, orders 4 to 20) with ARITHION v0.2.1, with its own CI workflow.

### Changed

- The orientation of the flux edges is stated in MATHEMATICAL_SETTING.md.
- Committed build artifacts were removed, and a test guards against them.

### Not established

The sharp starting levels and the constants are not checked in Lean. The identification of the Lean graph model with the Python builder is not proved. Orders from 21 on and the sign of the defects for every order remain open. No physical content is claimed.

## 1.0.0 — 19 December 2026

First version of the dissertation.
