"""Growing mode of the constant-resistivity model at the marginal wavenumber.

Profile F' = exp(-x^6), F(0) = 0, for which V = -F''/F = O(x^4). At the zero
k_c of Delta' there is a positive eigenvalue gamma ~ Z_* eta^7. The program

  1. computes k_c and the outer solution e from a boundary value problem,
  2. computes N_* = int (V e / F) L(e / F) dx and Z_* by quadrature,
  3. computes the eigenvalue for several eta and prints gamma / (Z_* eta^7).

For step 3 the last equation is tested against the outer solution, and the
identity Q(psi, e) = 0 at k = k_c is used to remove the term of order one
exactly, so that rounding of k_c is not mistaken for a nonzero Delta'.

Usage:  python critical_wavenumber.py
"""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
from scipy.integrate import quad, solve_bvp
from scipy.linalg import solve_banded
from scipy.optimize import brentq
from scipy.special import gamma, gammainc

from sheet_eigenvalues import elements


def F(x):
    return gamma(1 / 6) * gammainc(1 / 6, x ** 6) / 6


def V(x):
    return 6 * x ** 5 * np.exp(-x ** 6) / np.where(x == 0.0, 1.0, F(x))


def outer_problem():
    """Return k_c, N_*, Z_* and a callable for the outer solution e and e'."""
    x = np.linspace(0, 4, 320)

    def rhs(x, y, p):
        return np.array([y[1], (p[0] ** 2 - V(x)) * y[0]])

    def bc(left, right, p):
        return np.array([left[0] - 1, left[1], right[1] + p[0] * right[0]])

    guess = np.array([np.exp(-x * x), -2 * x * np.exp(-x * x)])
    sol = solve_bvp(rhs, bc, x, guess, p=[1.0], tol=1.0e-10, max_nodes=20000)
    if not sol.success:
        raise RuntimeError(sol.message)
    k = sol.p[0]

    def integrand(x):
        e, de = sol.sol(x)
        v = e / F(x)
        r = np.exp(-x ** 6) / F(x)                      # F'/F
        return V(x) * v * 2 * r * (de / F(x) - r * v)   # (V e / F) (2 F' v' / F)

    N = quad(integrand, 0, 4, epsabs=2.0e-10)[0]
    C0 = np.pi * gamma(0.75) / gamma(0.25)
    Z = (-N / k ** 1.5 / C0) ** 4                       # b = F'(0) = 1
    return k, N, Z, sol.sol


def eigenvalue_ratio(eta, p, k, Z, outer):
    """gamma / (Z eta^7), with spectral elements of degree p on [0, 4].

    The unknowns are psi and y = (z / eta) xi.
    """
    x, w, K = elements((Z / k ** 2) ** 0.25 * eta ** 2, p, 4.0)
    f, v, e = F(x), V(x), outer(x)[0]
    n = len(w)
    i = 2 * np.arange(n)
    j = i[1:] + 1
    bw = 2 * p + 1
    M = K.tocoo()
    A = np.zeros((2 * bw + 1, 2 * n))
    A[bw + 2 * (M.row - M.col), 2 * M.col] = M.data
    A[bw, i] += k * k * w
    A[bw, -2] += k

    def residual(s):
        z = Z * s * eta ** 7
        t = z * eta / k ** 2
        lam = z / eta
        H = A.copy()
        H[:, 1::2] = t * H[:, ::2]
        H[bw - 1, j] = -f[1:] * w[1:]
        H[bw, j] += w[1:] * f[1:] ** 2
        H[bw + 1, i[1:]] = -w[1:] * f[1:] * (v[1:] + lam)
        H[bw, i] += lam * w
        rhs = np.zeros(2 * n - 2)
        rhs[:bw - 1] = -H[bw + 2:, 0]
        row = np.repeat(w, 2)
        row[1::2] *= f * f + t ** 0.5
        row[0:2] = 1.0
        idx = np.clip(np.arange(2 * n)[None, :] + np.arange(-bw, bw + 1)[:, None], 0, 2 * n - 1)
        M = H / row[idx]
        U = np.r_[1.0, 0.0, solve_banded((bw, bw), M[:, 2:], rhs / row[2:])]
        psi, y = U[::2], U[1::2]
        cut = np.exp(-(x / t ** 0.25) ** 2)
        test = np.r_[0.0, (e * (1 - cut))[1:] / f[1:]]
        value = w @ (((lam + v) * psi - f * y) * e * cut)
        value += t * (test @ (K @ y) + (k * k * w) @ (test * y) + k * test[-1] * y[-1])
        return value / t

    return brentq(residual, 0.5, 2.0)


if __name__ == "__main__":
    k, N, Z, outer = outer_problem()
    print("k_c N_* Z_*", k, N, Z)
    print("eta  gamma/(Z_* eta^7): degree 8, degree 10")
    for eta in (0.016, 0.012, 0.009, 0.006, 0.004, 0.002):
        print(eta, eigenvalue_ratio(eta, 8, k, Z, outer), eigenvalue_ratio(eta, 10, k, Z, outer))
