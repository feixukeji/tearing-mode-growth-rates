# The fastest tearing mode of a resistive current sheet

Xulei Sun (Yale University) and Ruiyang Hu (Shanghai Jiao Tong University)

The paper is [paper/main.pdf](paper/main.pdf) (source [paper/main.tex](paper/main.tex)). It studies the linear tearing instability of a plane current sheet with field F(x) e_y in two-dimensional incompressible resistive magnetohydrodynamics, for smooth odd monotone profiles such as F = tanh x, with constant resistivity or with resistivity carried by the flow, as the resistivity eta tends to zero.

**Results.**

- Theorem A: at a fixed wavenumber k with Delta'(k) > 0 the growth rate is (Delta'/I)^{4/5} (k F'(0))^{2/5} eta^{3/5} (1 + o(1)), with I = 2 pi Gamma(3/4) / Gamma(1/4) (the Furth-Killeen-Rosenbluth law).
- Theorem B: the largest growth rate over all wavenumbers is (c + o(1)) eta^{1/2}, reached at k = (kappa + o(1)) eta^{1/4}. The constants solve an explicit equation involving Gamma functions; for tanh x, c = 0.623494 and kappa = 1.359053. Corollary 1.1 restates this for a static sheet of Sweet-Parker thickness: c S^{1/4} and kappa S^{3/8}.
- Theorem C: the same growth holds when the background field is not maintained but diffuses.
- Theorem D: growth rates in all wavenumber ranges, including the critical wavenumber.
- Theorem E: the visco-resistive law eta^{5/6} nu^{-1/6}.
- Theorem F: for fixed viscosity and resistivity, a growing mode of the constant-resistivity model implies nonlinear instability in L^2.

The proofs are analytic and are contained in the paper. Every numbered theorem, proposition, lemma and corollary is also proved in Lean 4 with Mathlib, see [lean/README.md](lean/README.md). **The programs in `code/` are numerical checks of the formulas. They are not part of any proof.**

## Layout

| Path | Contents |
| --- | --- |
| `paper/` | `main.tex`, `main.pdf`, `figures/` |
| `lean/` | Lean 4 proof of all numbered statements |
| `code/` | three numerical programs and the plotting script |
| `reference_output/` | output of the three programs from the reference run |

## Programs

| Program | What it computes | Compare with |
| --- | --- | --- |
| `code/inner_dispersion.py` | the constants lambda_*, kappa_*, c_* for tanh x in 70-digit arithmetic; the layer boundary value problem against the Gamma-function formula H(lambda) | equations (1.7)-(1.9), Proposition 5.1 |
| `code/sheet_eigenvalues.py` | eigenvalues of the full linearised problem for F = tanh x by spectral elements, eta from 1e-4 to 1e-12, both models: several wavenumber ranges, the fastest mode, very long waves, and the whole discrete spectrum near k = 1 | Theorems A, B, D; Table 1 |
| `code/critical_wavenumber.py` | the growing mode of order eta^7 at the marginal wavenumber for F' = exp(-x^6) | Proposition 3.7 (Theorem D(e)) |
| `code/make_figures.py` | the two figures of the paper, written to `paper/figures/` | Figures 1 and 2 |

In the output of `sheet_eigenvalues.py`, "constant" and "transported" are the two resistivity models. `critical_wavenumber.py` and `make_figures.py` import the discretisation from `sheet_eigenvalues.py`.

## Running

Requirements: Python 3.11 or later with NumPy, SciPy, mpmath and Matplotlib. The reference run used Python 3.11.11, NumPy 2.3.5, SciPy 1.17.1, mpmath 1.3.0 and Matplotlib 3.10.6.

```sh
pip install numpy==2.3.5 scipy==1.17.1 mpmath==1.3.0 matplotlib==3.10.6
cd code
python inner_dispersion.py    > ../reference_output/inner_dispersion.txt
python sheet_eigenvalues.py   > ../reference_output/sheet_eigenvalues.txt
python critical_wavenumber.py > ../reference_output/critical_wavenumber.txt
python make_figures.py
```

The redirections overwrite the reference output; redirect elsewhere to keep it for comparison. Each program limits the linear algebra libraries to one thread.

**Measured times** (one core, Intel Xeon Platinum 8562Y+, shared machine):

| Program | Wall time | Peak memory |
| --- | --- | --- |
| `inner_dispersion.py` | 3 s | 0.11 GB |
| `sheet_eigenvalues.py` | 5 s | 0.12 GB |
| `critical_wavenumber.py` | 1 s | 0.10 GB |
| `make_figures.py` | 7 s | 0.15 GB |

A rerun from a copy of this repository reproduced the three output files byte for byte. On other hardware or library versions the last digits may differ. The maximum of the growth rate is very flat, so the position of the maximum at the smallest resistivities is less accurate than its value.

## Formal proof

[`lean/Tearing/Main.lean`](lean/Tearing/Main.lean) states the main theorems. The table in [lean/README.md](lean/README.md) gives the Lean name of every numbered statement. With elan installed:

```sh
cd lean
lake exe cache get
lake build
lake env lean Axioms.lean
```

The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Changes in version 2

- Added the Lean proof and Section 13 of the paper, which describes it. The theorems and written proofs are unchanged.
- Added Ruiyang Hu as an author.

## Licence

The paper is licensed under CC BY 4.0, everything else under the Apache License 2.0. See `LICENSE-paper.md` and `LICENSE`.
