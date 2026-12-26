# Lean 4 proof of the paper

This directory contains a formal proof of every numbered theorem, proposition, lemma and corollary of *The fastest tearing mode of a resistive current sheet* ([paper/main.pdf](../paper/main.pdf)), in Lean 4.37.1 with Mathlib v4.37.1. It assumes only the hypotheses stated in the paper.

## Where to start

- [`Tearing/Main.lean`](Tearing/Main.lean) states and assembles Theorems A–F, Corollary 1.1, Theorem 11.1 and Proposition 11.2.
- [`Tearing/Supp.lean`](Tearing/Supp.lean) contains most of the lemmas of Sections 2 and 3.
- [`Axioms.lean`](Axioms.lean) prints the axioms used by the 47 theorems of the table below and their entry points. Its output is in [`axioms.txt`](axioms.txt). All depend only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom and no `native_decide`.

## Hypotheses and names

`HypH F B` is hypothesis (H) with `B = B_∞`, `HypL` the hypothesis of Theorem 11.1 and `HypN` that of Proposition 11.2, which follows from (H). Statements about a profile `P : Prof c C` hold for every profile of `HypN` by `HypN.exists_prof`.

| Paper | Lean name | File |
| --- | --- | --- |
| Theorem A | `TheoremA` | Main |
| (1.7)-(1.9), definitions of H, λ_*, κ_*, c_* | `constants_def`, `H_lam` | Main, MainC |
| Theorem B, both models | `TheoremB` | Main |
| Theorem B, decimals for tanh x | `TheoremB_tanh` | Main |
| Corollary 1.1 | `Corollary1_1` | Main |
| Theorem C | `TheoremC` | Main |
| Theorem D (a)-(e) | `TheoremD_a` ... `TheoremD_e` | Main |
| Remark after D: F' = exp(-x^6) | `F6_hyp`, `F6_unstable` | Ex6 |
| Theorem E, with I_v ≈ 2.1036 | `TheoremE` | Main |
| Theorem F | `TheoremF` | Main |
| Remark after F: it applies for k < k_c, ν = η small | `HypN.instab_small`, `HypN.instab_of_spec` | Inst |
| Lemma 2.1 | `HypN.Lem21a` (a), `HypN.Lem21b` (b), D' ; `HypN.Lem21` (b), (c) | Supp, Delta |
| Lemma 2.2 | `Lem22` | Fr3 |
| Lemma 2.3 (a), (b), (c) | `Lem23a_c`, `Lem23a_t`; `Gt_resolvent_iff`; `Lem23c_c`, `Lem23c_t` | Fr3, Space |
| Proposition 2.4 (Barston) | `HypH.Prop24` | Supp |
| Lemma 3.1 | `HypN.Lem31`; no spectrum for k² > max abs V: `HypN.ThmD_d` | Supp, MainC |
| Lemma 3.2, both models | `HypN.Lem32_c`, `HypH.Lem32_t` | Supp |
| Lemma 3.3 | `HypN.Lem33` | Supp |
| Lemma 3.4 | `Lem34` | SupA |
| Lemma 3.5 | `HypN.Lem35` | Supp |
| Proposition 3.6 | first part of `TheoremD_e` | Main |
| Proposition 3.7 | `HypH.Prop37`, second part of `TheoremD_e` | MainT, Main |
| Lemma 4.1 | `Lem41` | SupI |
| Lemma 4.2 | `Lem42` | SupD |
| Proposition 5.1 | `Prop51` | SupC |
| Lemma 8.1 | `HypN.Lem81` | SupN |
| Lemma 9.1 | `Lem91` | SupB |
| Theorem 11.1, both models | `Theorem11_1` (`HypH.toL`: odd case, B_e = B_∞) | Main, WLU |
| Proposition 11.2 | `Proposition11_2` | Main |

The numerical checks of Section 12 are not formalized. The decimal values of λ_*, κ_*, c_*, I and I_v in Section 1.3 are proved (`TheoremB_tanh`, `Ifkr_num`, `Iv_num`).

## How the statements are read

- The operators are given by their graphs on H¹ × H¹₀ (constant resistivity) and H¹ × H¹₀ × H¹₀ (transported resistivity), with the domains of Section 2.
- The spectrum is the complement of Mathlib's `LinearPMap.resolventSet`: `z` is in the resolvent set if z − G is a bijection from the domain onto the space. The operators are closed, so the inverse is bounded.
- `growth G` is the supremum of Re z over the spectrum in Re z > 0, and 0 if there is none.
- Asymptotic statements are limits along an arbitrary filter, or ε–η₀ statements, uniform where the paper says so.
- In Theorem F the eigenvalue is given by a nonzero eigenfunction of the linearized equations with velocity and field in C², pressure in C¹ and derivatives through order two in L² of the strip. The conclusion gives classical solutions that are continuous in time with values in H². `HypN.instab_of_spec` derives the same conclusion from spectrum in Re z > 0 of the constant-resistivity operator of Theorem E.

## Where the proofs differ from the paper

- Theorem C is proved in the original flux variable ψ. Lemma 8.1 is proved separately in the variable χ of the paper.
- Theorem 11.1, very long waves with constant resistivity: a corrected slip and direct estimates replace the compactness argument.
- Lemma 4.1: coercivity and the asymptotics of J_k follow from the ground-state representation and a trial function.
- Lemma 2.2: isolated spectrum follows from the punctured-neighbourhood theorem for Fredholm operators.
- Several other compactness arguments are replaced by estimates with explicit rates.

## Build

With [elan](https://github.com/leanprover/elan) installed and network access for the Mathlib cache:

```sh
cd lean
lake exe cache get
lake build
lake env lean Axioms.lean
```

The project has 208 modules and about 52,000 lines. With the prebuilt Mathlib cache it compiles in about 29 minutes on four cores.

## License

Apache License 2.0, see [`LICENSE`](../LICENSE).
