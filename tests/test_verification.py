"""Pytest suite with strict AST zero-float audit for ARR-2026-7S1XA3PZEB9QM8FQ v2."""

from __future__ import annotations

import ast
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

import verify_zero_float  # noqa: E402


def test_ast_zero_float_audit() -> None:
    """Audit verify_zero_float.py AST: zero float literals, zero float() calls, zero NumPy."""
    src_path = ROOT / "python" / "verify_zero_float.py"
    tree = ast.parse(src_path.read_text(encoding="utf-8"), filename=str(src_path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"line {node.lineno}: float literal {node.value!r}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            violations.append(f"line {node.lineno}: float() call")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.startswith(("numpy", "scipy")):
                    violations.append(f"line {node.lineno}: forbidden import {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module and node.module.startswith(("numpy", "scipy")):
            violations.append(f"line {node.lineno}: forbidden from-import {node.module}")
    assert not violations, "Zero-float AST audit failed:\n" + "\n".join(violations)


def test_section2_rigidity() -> None:
    res = verify_zero_float.check_quadratic_form_and_cross_ratio()
    assert all(res.values()), res


def test_section3_hopf_dobrushin() -> None:
    res = verify_zero_float.check_hopf_dobrushin_master()
    assert all(res.values()), res


def test_section4_pure_regimes() -> None:
    res = verify_zero_float.check_subdiag_and_superdiag_identities()
    assert all(res.values()), res


def test_section4_mixed_regime() -> None:
    res = verify_zero_float.check_mixed_regime_theorem()
    assert all(res.values()), res


def test_section5_attainment() -> None:
    res = verify_zero_float.check_attainment_classification()
    assert all(res.values()), res


def test_section6_ising_domain_wall() -> None:
    res = verify_zero_float.check_ising_and_domain_wall()
    assert all(res.values()), res
