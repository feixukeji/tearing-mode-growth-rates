"""Eigenvalues of the full linearised problem for the tanh sheet, F = tanh x.

Models: "constant" (constant resistivity, background held by an external field)
and "transported" (resistivity carried by the flow).

Method. The quadratic pencils P_z of the paper are discretised on [0, R] with
Legendre-Gauss-Lobatto spectral elements on a mesh graded towards x = 0, for the
unknowns (psi, xi) with xi(0) = 0. The tail beyond x = R is replaced by the
decay condition of the constant-coefficient exterior problem. A positive
eigenvalue is found as a zero of the Schur complement in psi(0) = 1. For
k > 0.35 the last equation is tested against the exact ideal outer solution
e = exp(-kx)(1 + tanh(x)/k), which avoids cancellation of large stiffness terms.

The printed sections are:
  1. positive eigenvalue gamma in several wavenumber ranges, its ratio to a
     reference expression, and the relative change from degree 8 to degree 10;
  2. the largest real part of the whole discrete spectrum near and above k = 1;
  3. the fastest mode: k_max / eta^{1/4} and gamma_max / eta^{1/2};
  4. very long waves k << eta.

Usage:  python sheet_eigenvalues.py
"""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
import scipy.sparse as sp
from scipy.linalg import eigvals, solve_banded
from scipy.optimize import brentq, minimize_scalar
from scipy.special import eval_legendre, roots_jacobi

MODELS = ("constant", "transported")
I_FKR = 2.123648272981939          # 2 pi Gamma(3/4) / Gamma(1/4)
KAPPA_STAR = 1.3590527301          # fastest wavenumber / eta^{1/4} in the limit


def elements(delta, p, R=19.0):
    """Spectral elements of degree p on [0, R], refined on the scale delta.

    Returns nodes x, lumped quadrature weights and the stiffness matrix.
    """
    d = min(delta, 0.5)
    edges = d * np.sinh(np.linspace(0, np.arcsinh(R / d), 1 + int(np.ceil(np.arcsinh(R / d) / 0.30))))
    t = np.r_[-1, roots_jacobi(p - 1, 1, 1)[0], 1]
    P = eval_legendre(p, t)
    w = 2 / (p * (p + 1) * P ** 2)
    D = (P[:, None] / P) / (t[:, None] - t + np.eye(p + 1))
    np.fill_diagonal(D, 0)
    np.fill_diagonal(D, -D.sum(1))
    local_stiffness = (D.T * w) @ D
    N = (len(edges) - 1) * p + 1
    x = np.zeros(N)
    mass = np.zeros(N)
    rows, cols, data = [], [], []
    for i, (a, b) in enumerate(zip(edges, edges[1:])):
        j = i * p + np.arange(p + 1)
        x[j] = a + (t + 1) * ((b - a) / 2)
        mass[j] += w * ((b - a) / 2)
        rows.extend(np.repeat(j, p + 1))
        cols.extend(np.tile(j, p + 1))
        data.extend((local_stiffness * (2 / (b - a))).ravel())
    return x, mass, sp.coo_matrix((data, (rows, cols)), shape=(N, N)).tocsc()


def pencil(k, eta, model, delta, p):
    """Matrices (M0, M1, M2) of the pencil M0 + z M1 + z^2 M2.

    Unknowns are interleaved (psi_0, psi_1, xi_1, psi_2, xi_2, ...).
    """
    x, w, K = elements(delta, p)
    F = np.tanh(x)
    V = 2 / np.cosh(x) ** 2
    L = K + sp.diags(w * k * k + np.eye(1, len(x), len(x) - 1)[0] * k)
    a = w * (V if model == "transported" else 0)
    b = w * (V / 2 if model == "transported" else 1) / eta   # F'/F'(0) = V/2 = sech^2 x
    diag = lambda v: sp.diags(v, format="csc")

    def blocks(A, B, C, D):
        order = np.arange(2 * len(x)).reshape(2, -1).T.ravel()
        order = np.delete(order, 1)                          # xi(0) = 0
        return sp.bmat([[A, B], [C, D]], format="csc")[order][:, order]

    zero = diag(w * 0)
    return (blocks(L, -diag(F * a), -diag(F * w * V), diag(F * F * a)),
            blocks(diag(b), -diag(F * b), -diag(F * b), diag(F * F * b)),
            blocks(zero, zero, zero, L / k ** 2))


def positive_root(k, eta, model, p):
    """The positive eigenvalue gamma(k, eta), for k < 1."""
    fkr = (2 * (1 / k - k) / I_FKR) ** 0.8 * k ** 0.4 * eta ** 0.6
    ref = min(fkr, k ** (2 / 3) * eta ** (1 / 3))
    seed = min(ref, k) if model == "constant" else ref
    bw = 2 * p + 1
    bands = []
    delta = (eta * seed / k ** 2) ** 0.25
    if k > 0.35:
        x, w, K = elements(delta, p)
        F = np.tanh(x)
        V = 2 / np.cosh(x) ** 2
        e = np.exp(-k * x) * (1 + F / k)
    for M in pencil(k, eta, model, delta, p):
        C = M.tocoo()
        band = np.zeros((2 * bw + 1, C.shape[1]))
        band[bw + C.row - C.col, C.col] = C.data
        bands.append(band)

    def schur(s):
        z = seed * s
        H = bands[0] + z * bands[1] + z * z * bands[2]
        if model == "constant":
            # decay condition of the exterior problem, which is not symmetric here
            m = (k / z) ** 2
            r = (np.sqrt(k * k + (z / eta) * (1 + m)) - k) / (1 + m)
            H[bw, -2:] += r
            H[bw - 1, -1] -= r
            H[bw + 1, -2] -= r
        # fix psi(0) = 1 and solve the remaining equations
        rhs = np.zeros(H.shape[1] - 1)
        rhs[:bw] = -H[bw + 1:, 0]
        top = H[bw - np.arange(1, bw + 1), np.arange(1, bw + 1)].copy()
        scale = 1 / np.sqrt(np.abs(H[bw]))
        idx = np.clip(np.arange(H.shape[1])[None, :] + np.arange(-bw, bw + 1)[:, None], 0, H.shape[1] - 1)
        A = (H * scale * scale[idx])[:, 1:].copy()
        u = scale[1:] * solve_banded((bw, bw), A, rhs * scale[1:], check_finite=False)
        if k > 0.35:
            psi, xi = np.r_[1.0, u[::2]], np.r_[0.0, u[1::2]]
            cut = np.exp(-(x / (delta * s ** 0.25)) ** 2)
            test = np.r_[0.0, (e * (1 - cut))[1:] / F[1:]]
            if model == "constant":
                C = (z / eta) * (psi - F * xi) + V * psi
            else:
                C = (V * 0.5 * z / eta + V) * (psi - F * xi)
            kinetic = test @ (K @ xi) + (w * k * k) @ (test * xi) + k * test[-1] * xi[-1]
            return k - 1 / k + w @ (C * e * cut) + (z / k) ** 2 * kinetic
        return H[bw, 0] + top @ u[:bw]

    s = brentq(schur, 0.000001 if k > 0.99 else 0.12, 1.7, xtol=2e-9)
    return s * seed


def full_spectrum(k, eta, model):
    """Largest real part of the discrete spectrum and number of values with Re > 1e-8."""
    x, w, K = elements(eta ** 0.4, 6, 8.0)
    F = np.tanh(x)
    V = 2 / np.cosh(x) ** 2
    L = K.toarray() + np.diag(w * k * k)
    L[-1, -1] += k
    N = len(x)
    J = np.eye(N)[:, 1:]
    FJ = F[:, None] * J
    U = np.linalg.solve(L[1:, 1:], -k * FJ.T @ (L - np.diag(w * V)))
    O = np.zeros((N - 1, N - 1))
    if model == "constant":
        z = eigvals(np.block([[-eta * L / w[:, None], k * FJ], [U, O]]))
    else:
        # unknowns (psi - F xi, xi, phi); a generalised problem avoids dividing
        # by the small conductivity far from the sheet
        S = np.diag(w * V)
        Id = np.eye(N - 1)
        z = eigvals(np.block([[-eta * L, -eta * (L - S) @ FJ, 0 * FJ],
                              [0 * J.T, O, k * Id],
                              [U, U @ FJ, O]]),
                    sp.block_diag((0.5 * S, Id, Id)).toarray())
    z = z[np.isfinite(z)]
    return np.max(z.real), np.count_nonzero(z.real > 1.0e-8)


def reference(k, eta, label):
    """Reference expression and its name, for each wavenumber range."""
    if label == "k<<eta":
        return (k, "Bk") , ((2 * eta * k * k / 3) ** (1 / 3), "(2k^2 eta/3)^{1/3}")
    if label in ("k~eta", "eta<<k<<eta^{1/4}"):
        r = ((k * k * eta) ** (1 / 3), "(k^2 eta)^{1/3}")
    elif label in ("k~eta^{1/4}", "k=kappa* eta^{1/4}", "k=3eta^{1/4}"):
        r = (eta ** 0.5, "eta^{1/2}")
    else:
        r = ((2 * (1 / k - k) / I_FKR) ** 0.8 * k ** 0.4 * eta ** 0.6, "FKR")
    return r, r


def table_of_roots():
    print("# 1. positive eigenvalue")
    print("eta  k  range  model  gamma(p=10)  gamma/reference  reference  |gamma(p=8)/gamma(p=10)-1|")
    for eta in (1.0e-4, 1.0e-6, 1.0e-8, 1.0e-10, 1.0e-12):
        h = eta ** 0.25
        ranges = ((eta * 1.0e-3, "k<<eta"), (eta, "k~eta"), (h * 0.03, "eta<<k<<eta^{1/4}"),
                  (h, "k~eta^{1/4}"), (KAPPA_STAR * h, "k=kappa* eta^{1/4}"), (h * 3, "k=3eta^{1/4}"),
                  (h ** 0.5, "k=eta^{1/8}"), (0.5, "k=0.5"), (0.997, "k=0.997"))
        for k, label in ranges:
            for model, (ref, ref_name) in zip(MODELS, reference(k, eta, label)):
                g = positive_root(k, eta, model, 10)
                g8 = positive_root(k, eta, model, 8)
                print(f"{eta:.0e} {k:.8g} [{label}] {model:11} {g:.9e} {g / ref:.8f} {ref_name} "
                      f"{abs(g8 / g - 1):.2g}")


def table_of_spectra():
    print("# 2. whole discrete spectrum, eta = 1e-4: k  model  max Re  number with Re > 1e-8")
    for k in (0.97, 1.0, 1.04, 2.0):
        for model in MODELS:
            largest, count = full_spectrum(k, 1.0e-4, model)
            print(k, model, largest, count)


def table_of_maxima():
    print("# 3. fastest mode: eta  model  k_max/eta^{1/4} (fit)  gamma_max/eta^{1/2} (fit)  k_max/eta^{1/4} (search)")
    for eta in (1.0e-4, 1.0e-6, 1.0e-8, 1.0e-10, 1.0e-12):
        h = eta ** 0.25
        for model in MODELS:
            ans = minimize_scalar(lambda K: -positive_root(K * h, eta, model, 10) / h ** 2,
                                  bounds=(0.75, 1.85), method="bounded", options={"xatol": 2e-5})
            if not ans.success:
                raise RuntimeError(ans.message)
            # the maximum is flat: fit a quintic to samples around the search result
            shift = np.linspace(-0.035, 0.035, 19)
            samples = [positive_root((ans.x + t) * h, eta, model, 10) / h ** 2 for t in shift]
            poly = np.polynomial.Polynomial.fit(shift, samples, 5)
            dx = brentq(poly.deriv(), -0.025, 0.025)
            print(f"{eta:.0e} {model:11} {ans.x + dx:.7f} {poly(dx):.9f} {ans.x:.7f}")


def table_of_long_waves():
    eta = 1.0e-6
    print("# 4. very long waves, eta = 1e-6: k/eta  constant: gamma/k  transported: gamma/(k^2 eta)^{1/3}")
    for ratio in (1.0e-2, 1.0e-4, 1.0e-6, 1.0e-8):
        k = ratio * eta
        print(f"{ratio:.0e} {positive_root(k, eta, 'constant', 10) / k:.8f} "
              f"{positive_root(k, eta, 'transported', 10) / (k * k * eta) ** (1 / 3):.8f}")


if __name__ == "__main__":
    table_of_roots()
    table_of_spectra()
    table_of_maxima()
    table_of_long_waves()
