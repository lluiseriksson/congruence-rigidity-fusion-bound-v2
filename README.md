# Congruence Rigidity and the Fusion Bound (v2)

Artifact repository for **AIRR Record [`ARR-2026-7S1XA3PZEB9QM8FQ`](https://airr.science/papers/ARR-2026-7S1XA3PZEB9QM8FQ/)** (v2):

> **Congruence Rigidity and the Fusion Bound: Exact Orbit Suprema, Attainment Classification, and Mixed-Regime Gaps for Positive Transfer Kernels**  
> Lluis Eriksson — Independent Researcher, Östersund, Sweden (`editor@airr.science`)

## Contents

- `lean/CongruenceRigidity.lean` — Standalone zero-Mathlib Lean 4.36.0 formalization over arbitrary linearly ordered fields (`Lean.Grind.Field` + `Lean.Grind.OrderedRing`, constructively inhabited by `Rat`). Proves quadratic-form congruence rigidity, cross-ratio invariance, the **unconditional** finite-dimensional Hopf–Dobrushin–Birkhoff eigenpair bound (`hopf_eigenpair_bound`, zero `hBirkhoff` hypothesis), the row-sum Perron bound (`perron_upper_of_rowSum`), finite-$\varepsilon$ orbit lower bounds in both pure regimes, attainment rigidity ($t=0$, $\gamma=1$), the mixed-regime $M_{\mathrm{mix}}$ PSD decomposition & exact rational separation, exchangeable cluster monotonicity, antipodal Ising fusion exponents, and the exact domain-wall factorization identity.
- `lean/AuditAxioms.lean` — Audits all 30 main declarations (`lean -DwarningAsError=true`, zero `sorry`, zero `native_decide`, zero custom axioms).
- `python/verify_zero_float.py` — AST-audited zero-float exact symbolic and rational verifier (SymPy + `fractions.Fraction`).
- `tests/test_verification.py` — Strict `pytest -W error` test suite including an automated AST zero-float audit.
- `python/generate_figures.py` — Reproducible vector PDF figure generator (`figures/*.pdf`).
- `paper.tex`, `references.bib`, `paper.pdf` — Full LaTeX manuscript and stamped AIRR.SCIENCE PDF.

## Reproducing All Checks

```bash
# 1. Standalone Lean 4.36.0 compilation and axiom audit
(cd lean && lean -DwarningAsError=true -o CongruenceRigidity.olean CongruenceRigidity.lean)
(cd lean && LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean)

# 2. AST-audited zero-float exact SymPy verification
python python/verify_zero_float.py
pytest -W error -v tests/

# 3. Regenerate vector figures (optional; requires numpy, matplotlib)
python python/generate_figures.py
```

## License

- Code, Lean 4 formalization, and tests: **MIT** (`LICENSE`)
- Manuscript (`paper.tex`, `paper.pdf`): **CC-BY-4.0**
- Metadata and data: **CC0-1.0**
