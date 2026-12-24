#!/usr/bin/env python3
"""Documentation-integrity checks only; these do not prove mathematical claims."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
REQUIRED = [
    "README.md", "DISSERTATION.md", "CHARTER.md", "MATHEMATICAL_SETTING.md", "ROADMAP.md",
    "OPEN_PROBLEMS.md", "CLAIMS_AND_EVIDENCE.md", "references/SOURCE_REPOSITORIES.md",
    "LICENSE", "NOTICE", "CITATION.cff", "computational/check_effective_action.py",
    "computational/check_level_recurrence.py", "NORMALIZED_LIMITS.md", "computational/check_limit_formulas.py",
    "LOW_ORDER_DEFECTS.md", "computational/check_triangles.py", "LEVEL_RECURRENCE.md",
    "computational/check_copy_structure.py", "computational/check_locality_recurrence.py",
    "computational/exact_defect_polynomials.py", "computational/certify_closed_forms.py", "computational/data/exact_defect_polynomials.json",
    "computational/arithion_verify.py", "computational/data/arithion_certificate.json",
]


def main() -> int:
    errors = []
    for rel in REQUIRED:
        path = ROOT / rel
        if not path.is_file():
            errors.append(f"Missing required file: {rel}")
        elif not path.read_text(encoding="utf-8").strip():
            errors.append(f"Empty required file: {rel}")
    ledger = (ROOT / "CLAIMS_AND_EVIDENCE.md").read_text(encoding="utf-8")
    for label in ("OPEN", "NOT ESTABLISHED", "NUMERICALLY REPRODUCED", "LEAN-CHECKED (imported)"):
        if label not in ledger:
            errors.append(f"Claim ledger lacks the label: {label}")
    sources = (ROOT / "references/SOURCE_REPOSITORIES.md").read_text(encoding="utf-8")
    if len(set(re.findall(r"commit/([0-9a-f]{40})", sources))) != 5:
        errors.append("The source table must pin five distinct 40-character commits.")
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    if "What is not claimed" not in readme:
        errors.append("README lacks the section on what is not claimed.")
    if errors:
        print("\n".join(errors))
        return 1
    print(f"Documentation integrity checks passed ({len(REQUIRED)} required files).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
