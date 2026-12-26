"""Constants of the fastest mode and a check of the inner-layer dispersion function.

1. For F = tanh x (so b = B = 1), compute lambda_*, kappa_*, c_* and I from their
   closed characterisations in 70-digit arithmetic.
2. For several lambda, solve the layer boundary value problem
       Phi'' = lambda (Phi - X v),   lambda^2 v'' = -X Phi'',
       Phi'(0) = 0, v(0) = 0,        Phi' -> 1, v -> 1  as X -> infinity,
   on [0, R] and compare the intercept lim (Phi - X) with the Gamma-function
   formula H(lambda).

Usage:  python inner_dispersion.py
"""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import mpmath as mp
import numpy as np
from scipy.integrate import solve_bvp

mp.mp.dps = 70


def H(lam):
    """H(lambda) = -(16 / (pi lambda^{5/4})) Gamma((lambda^{3/2}+5)/4) / Gamma((lambda^{3/2}-1)/4)."""
    a = (lam ** mp.mpf("1.5") - 1) / 4
    return -16 * mp.gamma(a + mp.mpf("1.5")) * mp.rgamma(a) / (mp.pi * lam ** mp.mpf("1.25"))


def fastest_mode_constants():
    """Return (lambda_*, kappa_*, c_*) for b = B = 1, with y = lambda^{3/2}."""
    y = mp.findroot(
        lambda y: 2 / y - 4 / (1 - y) + mp.digamma((y + 5) / 4) - mp.digamma((y + 3) / 4),
        (mp.mpf("0.19"), mp.mpf("0.30")),
    )
    lam = y ** (mp.mpf(2) / 3)
    kappa = H(lam) ** mp.mpf("0.75")
    return lam, kappa, lam * kappa ** (mp.mpf(2) / 3)


def layer_intercept(lam, R):
    """Phi(R) - R for the layer problem truncated at X = R."""
    def rhs(x, y):
        phi, dphi, v, dv = y
        j = lam * (phi - x * v)
        return np.array([dphi, j, dv, -x * j / lam ** 2])

    def bc(left, right):
        return np.array([left[1], left[2], right[1] - 1, right[2] + R * right[3] - 1])

    x = np.sinh(np.linspace(0, np.arcsinh(R), 220))
    sol = solve_bvp(rhs, bc, x, np.zeros((4, len(x))), tol=2.0e-8, max_nodes=16000)
    if not sol.success:
        raise RuntimeError(sol.message)
    return sol.y[0, -1] - R


if __name__ == "__main__":
    I = 2 * mp.pi * mp.gamma(mp.mpf("0.75")) / mp.gamma(mp.mpf("0.25"))
    for name, value in zip(("lambda_*", "kappa_*", "c_*", "I"), (*fastest_mode_constants(), I)):
        print(name, mp.nstr(value, 50))
    # The truncation error of the intercept is O(R^-2): extrapolate from R = 80 and 160.
    print("lambda    H(lambda)     R=80          R=160         extrapolated - H")
    for lam in (0.18, 0.36, 0.64, 0.87, 1.0, 1.3):
        exact = float(H(mp.mpf(lam)))
        u80, u160 = layer_intercept(lam, 80.0), layer_intercept(lam, 160.0)
        print(f"{lam:6g} {exact:13.9f} {u80:13.9f} {u160:13.9f} {(4 * u160 - u80) / 3 - exact:+.3g}")
