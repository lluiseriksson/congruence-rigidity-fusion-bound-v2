"""Generate crisp publication-grade vector PDF figures for ARR-2026-7S1XA3PZEB9QM8FQ v2."""

from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.serif": ["DejaVu Serif", "Times New Roman", "serif"],
        "mathtext.fontset": "cm",
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11,
        "legend.fontsize": 8.8,
        "xtick.labelsize": 9.2,
        "ytick.labelsize": 9.2,
        "axes.linewidth": 0.9,
        "lines.linewidth": 1.8,
        "savefig.bbox": "tight",
        "savefig.pad_inches": 0.06,
    }
)

OUT_DIR = Path(__file__).resolve().parent.parent / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def spec_ratio(T: np.ndarray) -> float:
    vals = np.linalg.eigvalsh(T)
    return float(max(abs(vals[0]), abs(vals[-2])) / vals[-1])


def fig1_fusion_and_orbit() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9))

    # Panel (a): Fusion bound tanh(beta*L) vs unfused tanh(beta)
    Ls = np.arange(1, 11)
    colors = ["#1b4f72", "#b03a2e", "#1e8449"]
    betas = [0.15, 0.30, 0.50]
    for beta, col in zip(betas, colors):
        fused = np.tanh(beta * Ls)
        unfused = np.full_like(Ls, np.tanh(beta), dtype=float)
        ax1.plot(Ls, fused, "-o", color=col, markersize=4.5, label=rf"$\sup_{{D>0}} r = \tanh(\beta L)$, $\beta={beta}$")
        ax1.plot(Ls, unfused, "--", color=col, alpha=0.6, linewidth=1.2)
    ax1.axhline(1.0, color="#444444", linestyle=":", linewidth=1.0)
    ax1.set_xlabel(r"Number of Ising sites $L$")
    ax1.set_ylabel(r"Subdominant spectral ratio $r$")
    ax1.set_title(r"(a) Antipodal fusion destroys $L$-uniformity")
    ax1.set_xlim(1, 10)
    ax1.set_ylim(0.0, 1.05)
    ax1.grid(True, alpha=0.25, linewidth=0.6)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)
    ax1.text(7.2, 0.19, r"dashed: unfused $\tanh(\beta)$", fontsize=8.5, color="#444444")

    # Panel (b): 2x2 congruence orbit D = diag(1, d)
    ds = np.geomspace(0.05, 20.0, 400)
    mus = [0.1, 0.3, 0.5]
    for mu, col in zip(mus, colors):
        M = np.array([[1.0, mu], [mu, 1.0]])
        rs = []
        for d in ds:
            D = np.diag([1.0, d])
            rs.append(spec_ratio(D @ M @ D))
        target = (1.0 - mu) / (1.0 + mu)
        ax2.semilogx(ds, rs, "-", color=col, label=rf"$\mu={mu}$ (bound {target:.3f})")
        ax2.axhline(target, color=col, linestyle="--", alpha=0.55, linewidth=1.1)
    ax2.axvline(1.0, color="#555555", linestyle=":", linewidth=1.0)
    ax2.set_xlabel(r"Diagonal weight ratio $d = d_2 / d_1$")
    ax2.set_ylabel(r"Spectral ratio $r(D M D)$")
    ax2.set_title(r"(b) Constant $\Delta(DMD)$, varying $r(DMD)$ (Thm. 5.1)")
    ax2.set_ylim(0.0, 0.92)
    ax2.grid(True, alpha=0.25, linewidth=0.6)
    ax2.legend(loc="lower center", frameon=True, framealpha=0.92)
    ax2.annotate(
        r"balanced $d=1$",
        xy=(1.0, 0.82),
        xytext=(2.0, 0.85),
        fontsize=8.5,
        arrowprops={"arrowstyle": "->", "color": "#333333", "lw": 0.9},
    )

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT_DIR / "fig1_fusion_and_orbit.pdf")
    plt.close(fig)


def fig2_mixed_regime_gap() -> None:
    M_mix = np.array([[1.0, 2.0, 0.5], [2.0, 1.0, 2.0], [0.5, 2.0, 1.0]])
    r_pair = 1.0 / 3.0
    r_opt = (4.0 - np.sqrt(3.0)) / (4.0 + np.sqrt(3.0))
    r_birk = (2.0 * np.sqrt(2.0) - 1.0) / (2.0 * np.sqrt(2.0) + 1.0)
    s_opt = np.sqrt(2.0 / 3.0)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9))

    # Panel (a): Contour of r(D M_mix D) over (a, b)
    grid = np.linspace(0.08, 2.2, 160)
    A, B = np.meshgrid(grid, grid)
    Z = np.zeros_like(A)
    for idx_i in range(A.shape[0]):
        for idx_j in range(A.shape[1]):
            d = np.array([A[idx_i, idx_j], 1.0, B[idx_i, idx_j]])
            T = (d[:, None] * M_mix) * d[None, :]
            Z[idx_i, idx_j] = spec_ratio(T)
    levels = np.linspace(0.20, 0.395, 14)
    cf = ax1.contourf(A, B, Z, levels=levels, cmap="viridis", extend="both")
    ax1.contour(A, B, Z, levels=[r_pair], colors=["white"], linestyles=["--"], linewidths=[1.3])
    ax1.plot(s_opt, s_opt, "*", color="#ffdd44", markersize=11, markeredgecolor="#111111", markeredgewidth=0.7)
    ax1.annotate(
        r"$(\sqrt{2/3},\sqrt{2/3})$" + "\n" + rf"$r={r_opt:.4f}$",
        xy=(s_opt, s_opt),
        xytext=(1.18, 1.50),
        color="white",
        fontsize=8.8,
        fontweight="bold",
        arrowprops={"arrowstyle": "->", "color": "white", "lw": 1.1},
    )
    cbar = fig.colorbar(cf, ax=ax1, pad=0.02)
    cbar.set_label(r"$r(D M_{\mathrm{mix}} D)$", fontsize=9.5)
    ax1.set_xlabel(r"$a = d_1 / d_2$")
    ax1.set_ylabel(r"$b = d_3 / d_2$")
    ax1.set_title(r"(a) Interior maximizer on $M_{\mathrm{mix}}$ (white: $r = 1/3$)")

    # Panel (b): Symmetric slice a = b = s showing three-way strict separation
    ss = np.geomspace(0.08, 8.0, 400)
    r_slice = []
    weyl_up = []
    for sv in ss:
        d = np.array([sv, 1.0, sv])
        T = (d[:, None] * M_mix) * d[None, :]
        r_slice.append(spec_ratio(T))
        s2 = 2.0 * sv * sv
        rad = np.sqrt((0.75 * s2 + 1.0) ** 2 + 13.0 * s2)
        lam_p = 0.5 * (0.75 * s2 + 1.0 + rad)
        lam_m = 0.5 * (0.75 * s2 + 1.0 - rad)
        weyl_up.append(-lam_m / lam_p)

    ax2.semilogx(ss, r_slice, "-", color="#1b4f72", label=r"$r(D_t M_{\mathrm{mix}} D_t)$ (exact)")
    ax2.semilogx(ss, weyl_up, "--", color="#b03a2e", linewidth=1.4, label=r"Weyl bound $-\lambda_-(S)/\lambda_+(S)$")
    ax2.axhline(r_birk, color="#7d3c98", linestyle="-.", linewidth=1.4, label=rf"Birkhoff $\tanh(\Delta/4) = {r_birk:.4f}$")
    ax2.axhline(r_opt, color="#1e8449", linestyle=":", linewidth=1.3, label=rf"Exact $\sup r = (4-\sqrt{{3}})/(4+\sqrt{{3}}) \approx {r_opt:.4f}$")
    ax2.axhline(r_pair, color="#555555", linestyle="--", linewidth=1.0, alpha=0.8, label=r"Pairwise $\max = 1/3 \approx 0.3333$")
    ax2.plot(s_opt, r_opt, "o", color="#1e8449", markersize=6, zorder=5)
    ax2.set_xlabel(r"Symmetric weight $t = d_1/d_2 = d_3/d_2$")
    ax2.set_ylabel(r"Spectral ratio $r$")
    ax2.set_title(r"(b) Three-way strict separation (Theorem 4.5)")
    ax2.set_ylim(0.05, 0.52)
    ax2.grid(True, alpha=0.25, linewidth=0.6)
    ax2.legend(loc="lower center", fontsize=7.9, frameon=True, framealpha=0.94)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT_DIR / "fig2_mixed_regime_gap.pdf")
    plt.close(fig)


def build_ising_ratio(L: int, beta: float, gamma: float, periodic: bool) -> float:
    n = 1 << L
    spins = np.array([[(s >> j) & 1 for j in range(L)] for s in range(n)], dtype=int)
    H = np.sum(spins[:, None, :] != spins[None, :, :], axis=2)
    M = np.exp(-2.0 * beta * H)
    if periodic:
        agrees = np.sum(spins == np.roll(spins, -1, axis=1), axis=1)
        E_max = L
    else:
        agrees = np.sum(spins[:, :-1] == spins[:, 1:], axis=1)
        E_max = L - 1
    num_walls = E_max - agrees
    d = np.exp(-gamma * num_walls)
    T = (d[:, None] * M) * d[None, :]
    return spec_ratio(T)


def fig3_domain_wall_asymptotics() -> None:
    beta = 0.4
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9))
    colors = {2: "#1b4f72", 3: "#b03a2e", 4: "#1e8449", 5: "#7d3c98"}

    # Panel (a): Open chain (single domain wall, e^{-2 gamma})
    gammas_open = np.linspace(1.5, 6.0, 28)
    for L in (2, 3, 4, 5):
        mu = np.exp(-2.0 * beta * L)
        C_open = (4.0 * mu / ((1.0 + mu) ** 2 * (1.0 - mu**2))) * sum(
            (1.0 - np.exp(-4.0 * beta * k)) * (1.0 - np.exp(-4.0 * beta * (L - k)))
            for k in range(1, L)
        )
        deficits = [np.tanh(beta * L) - build_ising_ratio(L, beta, g, False) for g in gammas_open]
        theory = C_open * np.exp(-2.0 * gammas_open)
        ax1.semilogy(gammas_open, theory, "-", color=colors[L], linewidth=1.6, label=rf"$L={L}$ ($C_{{\mathrm{{open}}}}={C_open:.3f}$)")
        ax1.semilogy(gammas_open[::3], deficits[::3], "o", color=colors[L], markersize=4.5)
    ax1.set_xlabel(r"Ferromagnetic weight coupling $\gamma$")
    ax1.set_ylabel(r"Deficit $\tanh(\beta L) - r(D_\gamma K_\beta^{(L)} D_\gamma)$")
    ax1.set_title(r"(a) Open chain: single wall $C_{\mathrm{open}} e^{-2\gamma}$ ($\beta=0.4$)")
    ax1.grid(True, which="both", alpha=0.22, linewidth=0.5)
    ax1.legend(loc="lower left", fontsize=8.3, frameon=True, framealpha=0.92)

    # Panel (b): Periodic ring (two domain walls, e^{-4 gamma})
    gammas_per = np.linspace(1.0, 4.0, 28)
    for L in (3, 4, 5):
        mu = np.exp(-2.0 * beta * L)
        C_per = (4.0 * mu / ((1.0 + mu) ** 2 * (1.0 - mu**2))) * (L / 2.0) * sum(
            (1.0 - np.exp(-4.0 * beta * k)) * (1.0 - np.exp(-4.0 * beta * (L - k)))
            for k in range(1, L)
        )
        deficits = [np.tanh(beta * L) - build_ising_ratio(L, beta, g, True) for g in gammas_per]
        theory = C_per * np.exp(-4.0 * gammas_per)
        ax2.semilogy(gammas_per, theory, "-", color=colors[L], linewidth=1.6, label=rf"$L={L}$ ($C_{{\mathrm{{per}}}}={C_per:.3f}$)")
        ax2.semilogy(gammas_per[::3], deficits[::3], "s", color=colors[L], markersize=4.5)
    ax2.set_xlabel(r"Ferromagnetic weight coupling $\gamma$")
    ax2.set_ylabel(r"Deficit $\tanh(\beta L) - r(D_\gamma K_\beta^{(L)} D_\gamma)$")
    ax2.set_title(r"(b) Periodic ring: two walls $C_{\mathrm{per}} e^{-4\gamma}$ ($\beta=0.4$)")
    ax2.grid(True, which="both", alpha=0.22, linewidth=0.5)
    ax2.legend(loc="lower left", fontsize=8.3, frameon=True, framealpha=0.92)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT_DIR / "fig3_domain_wall_asymptotics.pdf")
    plt.close(fig)


if __name__ == "__main__":
    fig1_fusion_and_orbit()
    fig2_mixed_regime_gap()
    fig3_domain_wall_asymptotics()
    print("Generated 3 vector PDF figures in", OUT_DIR)
