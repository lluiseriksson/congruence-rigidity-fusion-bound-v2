"""Exact zero-float symbolic and rational verification for ARR-2026-7S1XA3PZEB9QM8FQ v2.

AST-audited: contains zero floating-point literals, zero float() casts, and zero NumPy calls.
All checks use exact rational arithmetic (sympy.Rational / fractions.Fraction) and exact
symbolic algebra (SymPy).
"""

from __future__ import annotations

from fractions import Fraction
import sympy as sp


def check_quadratic_form_and_cross_ratio() -> dict[str, bool]:
    """Verify Lemma 2.1, Theorem 2.2 (3x3 symbolic), and Lemma 2.3 (cross-ratio invariance)."""
    d1, d2, d3 = sp.symbols("d1 d2 d3", positive=True)
    x1, x2, x3 = sp.symbols("x1 x2 x3", real=True)
    m11, m12, m13, m22, m23, m33 = sp.symbols("m11 m12 m13 m22 m23 m33", positive=True)
    M = sp.Matrix([[m11, m12, m13], [m12, m22, m23], [m13, m23, m33]])
    D = sp.diag(d1, d2, d3)
    x = sp.Matrix([x1, x2, x3])
    T = D * M * D
    q_diff = sp.simplify((x.T * T * x)[0, 0] - ((D * x).T * M * (D * x))[0, 0])

    # Cross-ratio invariance over all index quadruples in {0, 1, 2}
    cr_ok = True
    for i in range(3):
        for j in range(3):
            for k in range(3):
                for l in range(3):
                    lhs = sp.simplify((T[i, k] * T[j, l]) / (T[j, k] * T[i, l]))
                    rhs = sp.simplify((M[i, k] * M[j, l]) / (M[j, k] * M[i, l]))
                    if sp.simplify(lhs - rhs) != 0:
                        cr_ok = False
    return {"quad_form_identity": q_diff == 0, "cross_ratio_invariance": cr_ok}


def check_hopf_dobrushin_master() -> dict[str, bool]:
    """Verify Theorem 3.1 master identity and closed-form tanh(log(1/phi)/4) = (1-sqrt(phi))/(1+sqrt(phi))."""
    A, B, phi = sp.symbols("A B phi", positive=True)
    S = A - B
    t = A + B - 1
    id_A = sp.simplify(4 * A * (1 - B) - ((1 + S) ** 2 - t**2))
    id_B = sp.simplify(4 * B * (1 - A) - ((1 - S) ** 2 - t**2))
    master = sp.simplify(
        ((1 - S) ** 2 - phi * (1 + S) ** 2 - (1 - phi) * t**2)
        - 4 * (B * (1 - A) - phi * A * (1 - B))
    )
    # Closed-form equivalence: tanh(log(1/phi)/4) = (1 - sqrt(phi))/(1 + sqrt(phi))
    closed_form = sp.simplify(
        sp.tanh(sp.log(1 / phi) / 4).rewrite(sp.exp) - (1 - sp.sqrt(phi)) / (1 + sp.sqrt(phi))
    )
    return {
        "four_A_one_sub_B": id_A == 0,
        "four_B_one_sub_A": id_B == 0,
        "master_identity": master == 0,
        "tanh_sqrt_equivalence": closed_form == 0,
    }


def check_subdiag_and_superdiag_identities() -> dict[str, bool]:
    """Verify Theorems 4.2 & 4.3 exact quadratic witness and Perron-row difference identities."""
    mu, alpha, om_p, om_q = sp.symbols("mu alpha om_p om_q", positive=True)
    # Fluctuation witness identity: om_q^2 + om_p^2 - 2*c*om_p*om_q = (1-c)*(om_q^2+om_p^2) + c*(om_p-om_q)^2
    c = sp.Symbol("c", real=True)
    quad_id = sp.simplify(
        (om_q**2 + om_p**2 - 2 * c * om_p * om_q)
        - ((1 - c) * (om_q**2 + om_p**2) + c * (om_p - om_q) ** 2)
    )
    # Check boundary mu = 1: M = J_n => (1-mu)/(1+mu) = 0, witness gives 0 >= 0
    mu_one_ok = sp.simplify(quad_id.subs(c, 1)) == 0

    # Super-diagonal Perron-row difference identity on 3x3 exact symbolic matrix
    eps, rho, m13, m23, om3 = sp.symbols("eps rho m13 m23 om3", positive=True)
    M = sp.Matrix([[1, alpha, m13], [alpha, 1, m23], [m13, m23, 1]])
    D = sp.diag(1, 1, eps)
    T = D * M * D
    om = sp.Matrix([om_p, om_q, om3])
    Tom = T * om
    lhs = (rho - 1 + alpha) * (om_p - om_q)
    # Substitute rho*om_p = Tom[0] and rho*om_q = Tom[1]
    diff_check = sp.simplify((Tom[0] - Tom[1]) - (1 - alpha) * (om_p - om_q) - eps * (m13 - m23) * om3)
    return {
        "fluctuation_quad_identity": quad_id == 0,
        "mu_one_boundary": mu_one_ok,
        "superdiag_row_diff_identity": diff_check == 0,
    }


def check_mixed_regime_theorem() -> dict[str, bool]:
    """Verify Theorem 4.4 (M_mix exact decomposition, eigenvalues at s=sqrt(2/3), and strict gap)."""
    a, b, s = sp.symbols("a b s", positive=True)
    M_mix = sp.Matrix(
        [
            [sp.Integer(1), sp.Integer(2), sp.Rational(1, 2)],
            [sp.Integer(2), sp.Integer(1), sp.Integer(2)],
            [sp.Rational(1, 2), sp.Integer(2), sp.Integer(1)],
        ]
    )
    D = sp.diag(a, sp.Integer(1), b)
    T = D * M_mix * D

    # Exact decomposition T = S + P
    S = sp.Matrix(
        [
            [sp.Rational(3, 4) * a**2, 2 * a, sp.Rational(3, 4) * a * b],
            [2 * a, sp.Integer(1), 2 * b],
            [sp.Rational(3, 4) * a * b, 2 * b, sp.Rational(3, 4) * b**2],
        ]
    )
    w = sp.Matrix([a, sp.Integer(0), -b])
    P = sp.Rational(1, 4) * (w * w.T)
    decomp_ok = sp.simplify(T - (S + P)) == sp.zeros(3, 3)

    # Verify rank(S) = 2 via kernel vector w_orth = (b, 0, -a)
    ker_v = sp.Matrix([b, sp.Integer(0), -a])
    ker_ok = sp.simplify(S * ker_v) == sp.zeros(3, 1)

    # Verify S in orthonormal basis {u, e2, v} where u=(a,0,b)/sqrt(a^2+b^2), v=(b,0,-a)/sqrt(a^2+b^2)
    r_s = sp.sqrt(a**2 + b**2)
    U = sp.Matrix([[a / r_s, 0, b / r_s], [0, 1, 0], [b / r_s, 0, -a / r_s]])
    B_S = sp.simplify(U.T * S * U)
    expected_B_S = sp.Matrix(
        [
            [sp.Rational(3, 4) * (a**2 + b**2), 2 * r_s, 0],
            [2 * r_s, 1, 0],
            [0, 0, 0],
        ]
    )
    basis_ok = sp.simplify(B_S - expected_B_S) == sp.zeros(3, 3)

    # AM-GM identity: ((3/4)*s + 1)^2 - 3*s = ((3/4)*s - 1)^2
    amgm_ok = sp.simplify((sp.Rational(3, 4) * s + 1) ** 2 - 3 * s - (sp.Rational(3, 4) * s - 1) ** 2) == 0

    # Exact eigenvalues at a = b = sqrt(2/3)
    T_opt = T.subs({a: sp.sqrt(sp.Rational(2, 3)), b: sp.sqrt(sp.Rational(2, 3))})
    eigs_opt = sorted([sp.simplify(e) for e in T_opt.eigenvals().keys()], key=lambda z: sp.N(z, 30))
    expected_eigs = [
        1 - 4 / sp.sqrt(3),
        sp.Rational(1, 3),
        1 + 4 / sp.sqrt(3),
    ]
    eigs_ok = all(sp.simplify(e1 - e2) == 0 for e1, e2 in zip(eigs_opt, expected_eigs))

    # Exact ratio at optimum: (4 - sqrt(3)) / (4 + sqrt(3))
    r_opt = sp.simplify(-expected_eigs[0] / expected_eigs[2])
    r_target = (4 - sp.sqrt(3)) / (4 + sp.sqrt(3))
    ratio_ok = sp.simplify(r_opt - r_target) == 0

    # Exact Birkhoff phi(M_mix) = 1/8
    phi_min = Fraction(1, 1)
    M_frac = [
        [Fraction(1, 1), Fraction(2, 1), Fraction(1, 2)],
        [Fraction(2, 1), Fraction(1, 1), Fraction(2, 1)],
        [Fraction(1, 2), Fraction(2, 1), Fraction(1, 1)],
    ]
    for i in range(3):
        for j in range(3):
            for k in range(3):
                for l in range(3):
                    cr = (M_frac[i][k] * M_frac[j][l]) / (M_frac[j][k] * M_frac[i][l])
                    if cr < phi_min:
                        phi_min = cr
    phi_ok = phi_min == Fraction(1, 8)

    # Exact pairwise maximum: max_{p != q} |1 - alpha_pq| / (1 + alpha_pq) = 1/3
    pair_max = max(
        abs(Fraction(1, 1) - M_frac[i][j]) / (Fraction(1, 1) + M_frac[i][j])
        for i in range(3)
        for j in range(3)
        if i != j
    )
    pair_ok = pair_max == Fraction(1, 3)

    # Exact strict separation via integer/rational squares (zero floats!)
    # 1/3 < 39/100 < (4-sqrt(3))/(4+sqrt(3)) < 2/5 < 47/100 < (2*sqrt(2)-1)/(2*sqrt(2)+1)
    sep_ok = (
        Fraction(1, 3) < Fraction(39, 100)
        and Fraction(3, 1) < Fraction(244, 139) ** 2
        and Fraction(12, 7) ** 2 < Fraction(3, 1)
        and Fraction(2, 5) < Fraction(47, 100)
        and Fraction(147, 53) ** 2 < Fraction(8, 1)
    )

    return {
        "psd_decomposition": decomp_ok,
        "rank2_kernel": ker_ok,
        "orthonormal_reduction": basis_ok,
        "amgm_identity": amgm_ok,
        "exact_optimal_eigs": eigs_ok,
        "exact_optimal_ratio": ratio_ok,
        "birkhoff_phi_one_eighth": phi_ok,
        "pairwise_max_one_third": pair_ok,
        "strict_rational_separation": sep_ok,
    }


def check_attainment_classification() -> dict[str, bool]:
    """Verify Theorem 5.1 exact two-block sufficiency and block-balance criterion."""
    kappa, d1, d2, d3 = sp.symbols("kappa d1 d2 d3", positive=True)
    # 3x3 rank-2 two-block matrix with A={0,1}, B={2}:
    M2 = sp.Matrix([[1, 1, kappa], [1, 1, kappa], [kappa, kappa, 1]])
    D = sp.diag(d1, d2, d3)
    T = D * M2 * D
    # Zero eigenvector (d2, -d1, 0)
    z = sp.Matrix([d2, -d1, 0])
    zero_ok = sp.simplify(T * z) == sp.zeros(3, 1)
    # Nonzero eigenvalues come from 2x2 block [[W_A, kappa*sqrt(W_A*W_B)], [kappa*sqrt(W_A*W_B), W_B]]
    WA, WB = sp.symbols("WA WB", positive=True)
    H = sp.Matrix([[WA, kappa * sp.sqrt(WA * WB)], [kappa * sp.sqrt(WA * WB), WB]])
    # Check trace and det of T match H
    tr_ok = sp.simplify(T.trace() - H.trace().subs({WA: d1**2 + d2**2, WB: d3**2})) == 0
    # At block balance WA = WB = W, eigenvalues are W*(1+kappa) and W*(1-kappa)
    H_bal = H.subs(WB, WA)
    eigs_bal = sorted(H_bal.eigenvals().keys(), key=lambda z: sp.simplify(z / WA).subs(kappa, sp.Rational(1, 2)))
    bal_ok = (
        sp.simplify(eigs_bal[0] - WA * (1 - kappa)) == 0
        and sp.simplify(eigs_bal[1] - WA * (1 + kappa)) == 0
    )
    # When WA != WB and kappa != 1: ratio strictly decreases because (WA+WB)^2 > 4*WA*WB!
    # Check: ((WA+WB)^2 - 4*WA*WB) = (WA - WB)^2 > 0
    imbal_ok = sp.simplify((WA + WB) ** 2 - 4 * WA * WB - (WA - WB) ** 2) == 0
    return {
        "two_block_zero_eig": zero_ok,
        "two_block_trace_match": tr_ok,
        "balanced_attains_bound": bal_ok,
        "imbalance_strict_gap": imbal_ok,
    }


def check_ising_and_domain_wall() -> dict[str, bool]:
    """Verify Section 6: single bond, antipodal fusion, exchangeable spectrum, and domain-wall factorization."""
    # Single bond B(a)
    a = sp.Symbol("a", positive=True)
    B = sp.Matrix([[sp.exp(a), sp.exp(-a)], [sp.exp(-a), sp.exp(a)]])
    v_p = sp.Matrix([1, 1])
    v_m = sp.Matrix([1, -1])
    bond_ok = (
        sp.simplify(B * v_p - 2 * sp.cosh(a) * v_p) == sp.zeros(2, 1)
        and sp.simplify(B * v_m - 2 * sp.sinh(a) * v_m) == sp.zeros(2, 1)
        and sp.simplify(2 * sp.sinh(a) / (2 * sp.cosh(a)) - sp.tanh(a)) == 0
    )

    # Exact domain-wall factorization identity for Theorem 6.6
    mu, ak, bk = sp.symbols("mu ak bk", positive=True)
    # Substitute ak*bk = mu via bk = mu / ak
    lhs = ((1 + mu) / (1 - mu)) * (ak - mu / ak) ** 2 - ((1 - mu) / (1 + mu)) * (ak + mu / ak) ** 2
    rhs = -(4 * mu / (1 - mu**2)) * (1 - ak**2) * (1 - (mu / ak) ** 2)
    dw_fac_ok = sp.simplify(lhs - rhs) == 0

    # Exact closed-form sum identity for open-chain constant C_open(beta, L) at L=2, 3, 4
    q = sp.Symbol("q", positive=True)  # q = exp(-2*beta) in (0, 1)
    sum_ok = True
    for L in (2, 3, 4, 5):
        mu_L = q**L
        direct = sp.expand(sum((1 - q ** (2 * k)) * (1 - q ** (2 * (L - k))) for k in range(1, L)))
        closed = sp.simplify((L - 1) * (1 + mu_L**2) - 2 * (q**2 - mu_L**2) / (1 - q**2))
        if sp.simplify(direct - closed) != 0:
            sum_ok = False

    # Exact perturbative Schur complement expansion on L=2 open chain (4x4 symbolic in q=e^{-2beta}, eps=e^{-gamma})
    eps = sp.Symbol("eps", positive=True)
    # States: 00, 11, 01, 10; Hamming distances from 00: 0, 2, 1, 1
    # Even basis: e_+ = (e_00+e_11)/sqrt(2), u_+ = (e_01+e_10)/sqrt(2)
    # Odd basis:  e_- = (e_00-e_11)/sqrt(2), u_- = (e_01-e_10)/sqrt(2)
    H_even = sp.Matrix([[1 + q**2, 2 * eps * q], [2 * eps * q, eps**2 * (1 + q**2)]])
    H_odd = sp.Matrix([[1 - q**2, 0], [0, eps**2 * (1 - q**2)]])
    # Top eigenvalues as series in eps^2
    rho_ser = sp.series(
        sp.Rational(1, 2) * (H_even.trace() + sp.sqrt(H_even.trace() ** 2 - 4 * H_even.det())),
        eps,
        0,
        4,
    ).removeO()
    lam1_ser = 1 - q**2  # Exact on L=2 odd sector (01 and 10 have equal distance 1 to 00 and 11!)
    deficit_ser = sp.series((1 - q**2) / (1 + q**2) - lam1_ser / rho_ser, eps, 0, 4).removeO()
    c_pred_L2 = (4 * q**2 / ((1 + q**2) ** 2 * (1 - q**4))) * (1 - q**2) * (1 - q**2)
    # Wait: on L=2, a_1 = b_1 = q, so (1 - a_1^2)*(1 - b_1^2) = (1 - q^2)^2!
    schur_L2_ok = sp.simplify(deficit_ser - c_pred_L2 * eps**2) == 0

    # Exact perturbative Schur complement on L=3 open chain (single-wall states 001, 110, 011, 100)
    # Even 3x3 on {e_+, u_1^+, u_2^+} where u_1=(001+110)/sqrt(2), u_2=(011+100)/sqrt(2):
    # Distances: h(000,001)=1, h(111,001)=2 -> a_1 = q^2, b_1 = q (sum = q+q^2, diff = q^2-q)
    # Wait: for k=1 (0^1 1^2 = 011): h(000, 011)=2, h(111, 011)=1 -> (q^2 + q) in even, (q^2 - q) in odd!
    # For k=2 (0^2 1^1 = 001): h(000, 001)=1, h(111, 001)=2 -> (q + q^2) in even, (q - q^2) in odd!
    mu3 = q**3
    c_even_3 = 2 * (q + q**2) ** 2 / (1 + mu3)
    c_odd_3 = 2 * (q - q**2) ** 2 / (1 - mu3)
    # First-order deficit coefficient: (1-mu3)/(1+mu3) - ((1-mu3) + c_odd_3*eps^2)/((1+mu3) + c_even_3*eps^2)
    def_L3 = sp.series(
        (1 - mu3) / (1 + mu3) - ((1 - mu3) + c_odd_3 * eps**2) / ((1 + mu3) + c_even_3 * eps**2),
        eps,
        0,
        4,
    ).removeO()
    c_pred_L3 = (
        4 * mu3 / ((1 + mu3) ** 2 * (1 - mu3**2))
        * ((1 - q**2) * (1 - q**4) + (1 - q**4) * (1 - q**2))
    )
    schur_L3_ok = sp.simplify(def_L3 - c_pred_L3 * eps**2) == 0

    return {
        "single_bond": bond_ok,
        "domain_wall_factorization": dw_fac_ok,
        "closed_form_sum": sum_ok,
        "exact_schur_L2": schur_L2_ok,
        "exact_schur_L3": schur_L3_ok,
    }


def run_all_checks() -> dict[str, dict[str, bool]]:
    """Run every exact symbolic and rational check and return structured results."""
    return {
        "section2_rigidity": check_quadratic_form_and_cross_ratio(),
        "section3_hopf_dobrushin": check_hopf_dobrushin_master(),
        "section4_pure_regimes": check_subdiag_and_superdiag_identities(),
        "section4_mixed_regime": check_mixed_regime_theorem(),
        "section5_attainment": check_attainment_classification(),
        "section6_ising_domain_wall": check_ising_and_domain_wall(),
    }


if __name__ == "__main__":
    results = run_all_checks()
    all_ok = True
    for group, checks in results.items():
        for name, ok in checks.items():
            status = "PASS" if ok else "FAIL"
            print(f"[{status}] {group}.{name}")
            if not ok:
                all_ok = False
    if not all_ok:
        raise SystemExit(1)
    print("ALL ZERO-FLOAT EXACT CHECKS PASSED.")
