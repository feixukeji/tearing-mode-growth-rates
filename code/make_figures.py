"""Figures of the paper: computed growth rates for F = tanh x and the asymptotic laws.

Writes ../paper/figures/growth_rate.pdf and ../paper/figures/regimes.pdf.

Usage:  python make_figures.py
"""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import brentq
from scipy.special import gamma, rgamma

from sheet_eigenvalues import I_FKR, KAPPA_STAR, positive_root

OUT = Path(__file__).resolve().parent.parent / "paper" / "figures"
C_STAR = 0.6234937846
INK, MUTED, GRID = "#191919", "#666666", "#e4e4e4"
COLORS = {1e-4: "#257de0", 1e-6: "#f47230", 1e-8: "#00a382"}
plt.rcParams.update({
    "font.family": "serif", "mathtext.fontset": "cm", "font.size": 9,
    "axes.edgecolor": MUTED, "axes.linewidth": 0.7, "axes.labelcolor": INK,
    "xtick.color": MUTED, "ytick.color": MUTED, "text.color": INK,
    "legend.frameon": False, "legend.fontsize": 8, "pdf.fonttype": 42,
})


def H(lam):
    a = (lam ** 1.5 - 1) / 4
    return -16 * gamma(a + 1.5) * rgamma(a) / (np.pi * lam ** 1.25)


def lam_of_mu(mu):
    """Solution of H(lambda) = mu in (0, 1]."""
    return brentq(lambda lam: H(lam) - mu, 1e-9, 1.0, xtol=1e-14)


def layer_law(k, eta):
    """gamma = lambda(mu) k^{2/3} eta^{1/3} with mu = k^{4/3} eta^{-1/3} (b = B = 1)."""
    return lam_of_mu(k ** (4 / 3) * eta ** (-1 / 3)) * k ** (2 / 3) * eta ** (1 / 3)


def fkr_law(k, eta):
    return (2 * (1 / k - k) / I_FKR) ** 0.8 * k ** 0.4 * eta ** 0.6


def roots(ks, eta, model):
    return np.array([positive_root(k, eta, model, 8) for k in ks])


def style(ax):
    ax.grid(True, which="major", color=GRID, linewidth=0.6)
    ax.set_axisbelow(True)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)


def label_eta(eta):
    return rf"$\eta=10^{{{int(round(np.log10(eta)))}}}$"


def growth_figure():
    fig, (left, right) = plt.subplots(1, 2, figsize=(6.5, 3.2))
    for eta, color in COLORS.items():
        h = eta ** 0.25
        ks = np.geomspace(0.03 * h, 0.95, 26)
        left.loglog(ks, roots(ks, eta, "constant"), "o", ms=3.2, color=color, mec="none", label=label_eta(eta))
        left.loglog(ks, roots(ks, eta, "transported"), "x", ms=3.6, color=color, mew=0.8)
        k1 = np.geomspace(0.03 * h, 3 * h, 120)
        left.loglog(k1, [layer_law(k, eta) for k in k1], "-", color=color, lw=0.9)
        k2 = np.geomspace(1.3 * h, 0.999, 200)
        left.loglog(k2, fkr_law(k2, eta), "--", color=color, lw=0.9)
    left.plot([], [], "-", color=INK, lw=0.9, label="layer law")
    left.plot([], [], "--", color=INK, lw=0.9, label="FKR law")
    left.set_ylim(2e-7, 2e-2)
    left.set_xlabel(r"wavenumber $k$")
    left.set_ylabel(r"growth rate $\gamma$")
    left.legend(loc="lower left", handlelength=1.6)
    style(left)

    kap = np.geomspace(0.1, 10, 300)
    right.semilogx(kap, kap ** (2 / 3) * np.array([lam_of_mu(x ** (4 / 3)) for x in kap]), "-", color=INK, lw=1.1,
                   label=r"limit $\Gamma(\kappa)$")
    for a, b in ((kap[kap < 0.75], kap[kap < 0.75] ** (2 / 3)), (kap[kap > 1.6], (2 / (I_FKR * kap[kap > 1.6])) ** 0.8 * kap[kap > 1.6] ** 0.4)):
        right.semilogx(a, b, ":", color=MUTED, lw=1.0)
    for eta, color in COLORS.items():
        h = eta ** 0.25
        kappas = np.geomspace(0.1, min(10.0, 0.9 / h), 19)
        right.semilogx(kappas, roots(kappas * h, eta, "constant") / h ** 2, "o", ms=3.2, color=color, mec="none",
                       label=label_eta(eta))
        right.semilogx(kappas, roots(kappas * h, eta, "transported") / h ** 2, "x", ms=3.6, color=color, mew=0.8)
    right.plot([KAPPA_STAR], [C_STAR], marker="D", ms=4, color=INK, mec="white", mew=0.6, zorder=5)
    right.annotate(r"$(\kappa_*,c_*)$", (KAPPA_STAR, C_STAR), xytext=(0, 7), textcoords="offset points", ha="center")
    right.set_ylim(0, 0.82)
    right.set_xlabel(r"$\kappa=k/\eta^{1/4}$")
    right.set_ylabel(r"$\gamma/\eta^{1/2}$")
    right.legend(loc="lower center", handlelength=1.4)
    style(right)
    fig.tight_layout(w_pad=1.8)
    fig.savefig(OUT / "growth_rate.pdf", metadata={"CreationDate": None})
    plt.close(fig)


def regime_figure():
    eta = 1e-10
    fig, ax = plt.subplots(figsize=(6.5, 3.1))
    ks = np.r_[np.geomspace(1e-12, 0.3, 90), np.linspace(0.33, 0.995, 14)]
    ax.loglog(ks, roots(ks, eta, "constant"), "-", color=COLORS[1e-4], lw=1.8)
    edges = [1e-12, 1e-11, 1e-9, 1e-4, 1e-1 / 4.5, 1.0, 4.0]
    for i, (a, b) in enumerate(zip(edges, edges[1:])):
        ax.axvspan(a, b, color="#f1f1f1" if i % 2 == 0 else "white", lw=0, zorder=0)
    text = [
        (10 ** -11.5, 3e-7, "$k\\ll\\eta$\n$\\gamma\\approx B_\\infty k$"),
        (1e-10, 3e-13, "$k\\asymp\\eta$\n$\\gamma=O(\\eta)$"),
        (10 ** -6.5, 3e-12, "$\\eta\\ll k\\ll\\eta^{1/4}$\n$\\gamma\\approx (kF'(0))^{2/3}\\eta^{1/3}$\nflux varies in the layer"),
        (10 ** -2.83, 3e-9, "$k\\asymp\\eta^{1/4}$\nfastest\nmodes\n$\\gamma\\approx\\Gamma(\\kappa)\\,\\eta^{1/2}$"),
        (10 ** -0.83, 3e-12, "$\\eta^{1/4}\\ll k<k_c$\nFKR law\n$\\gamma\\propto\\eta^{3/5}$"),
        (2.0, 3e-9, "$k\\geq k_c$\nstable"),
    ]
    for x, y, s in text:
        ax.text(x, y, s, ha="center", va="center", fontsize=8, linespacing=1.5)
    ax.set_xlim(1e-12, 4.0)
    ax.set_ylim(3e-14, 4e-5)
    ax.set_xlabel(r"wavenumber $k$")
    ax.set_ylabel(r"growth rate $\gamma$")
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    fig.tight_layout()
    fig.savefig(OUT / "regimes.pdf", metadata={"CreationDate": None})
    plt.close(fig)


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    growth_figure()
    regime_figure()
    print("wrote", "growth_rate.pdf", "regimes.pdf")
