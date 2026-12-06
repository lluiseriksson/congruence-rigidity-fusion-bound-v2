# Verification Report — `ARR-2026-7S1XA3PZEB9QM8FQ` (v2)

- **Archival Record:** https://airr.science/papers/ARR-2026-7S1XA3PZEB9QM8FQ/
- **Public Repository:** https://github.com/lluiseriksson/congruence-rigidity-fusion-bound-v2 (`v1.0.0`)
- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)

## 1. Standalone Lean 4.36.0 Formalization

- **Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib dependencies)
- **Compilation:** `lean -DwarningAsError=true -o CongruenceRigidity.olean CongruenceRigidity.lean` — exit `0`, `0` warnings, `0` errors
- **Axiom audit:** `LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean` — exit `0`, `30/30` declarations verified
  - `29` declarations on `[propext, Classical.choice, Quot.sound]`
  - `1` declaration (`antipodal_ising_exponents`) on `[propext, Quot.sound]`
  - `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms

## 2. AST-Audited Zero-Float Exact Symbolic Verification

- **Command:** `python python/verify_zero_float.py && pytest -W error -v tests/`
- **AST audit:** `test_ast_zero_float_audit` confirms `0` float literals, `0` `float()` calls, and `0` NumPy/SciPy imports in `python/verify_zero_float.py`.
- **Result:** All `27` exact symbolic/rational checks and all `7` pytest tests pass with `0` warnings (`-W error`).

## 3. Manuscript Build and Presentation Audit

- **LaTeX build:** `pdflatex` + `bibtex` + `pdflatex` + `pdflatex` — clean compilation, vector PDF figures embedded.
- **AIRR branding & presentation:** Verified with `stamp_airr_pdf.py` and `check_pdf_presentation.py` (`ARR-2026-7S1XA3PZEB9QM8FQ`, `v2`, `Östersund, Sweden`, `editor@airr.science`).
- **Citation hygiene:** Verified `0` legacy archive references across all text files and extracted PDF text; canonical `airr.science` links present.
