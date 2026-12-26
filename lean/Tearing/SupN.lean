import Tearing.SupM
import Tearing.HeatP

/-! # Lemma 8.1 (`lem:enest`) -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- the energy `N² = Q(χ) + ‖φ‖_k² + (C₁/ε) |P_ε χ|²`, with `Q` formed with `F` and `P_ε χ` the mean of `χ` over `(0, τ₀ε)` -/
def Nsq (F : ℝ → ℝ) (k ε τ0 C1 : ℝ) (χ : H1) (φ : H10) : ℝ :=
  (nk2 k χ - ∫ x in Ioi (0:ℝ), Vof F x * ‖H1.f χ x‖ ^ 2) + nk2 k (φ : H1) + C1 / ε * ‖mnL (τ0 * ε) (H1.toL2 χ)‖ ^ 2

/-- `χ ∈ H³`, `χ'(0) = 0`: `χ = L_N⁻¹ Lχ` -/
theorem eq_LN {k : ℝ} (hk : 0 < k) {y y1 y2 : H1} (h1 : H1.toL2 y1 = H1.d y) (h2 : H1.toL2 y2 = H1.d y1) (h3 : H1.f y1 0 = 0) :
    y = LN k ((k:ℂ) ^ 2 • y - y2) := by
  apply (LapOp_bij hk).1
  apply ext_inner_left ℂ; intro v
  rw [inner_LapOp, inner_LapOp, ipk_LN hk, map_sub, map_smul, inner_sub_right, inner_smul_right]
  have := H1.ibp_inner y1 v
  rw [h3, mul_zero, neg_zero, h1, ← h2] at this
  unfold ipk; linear_combination this

namespace HypN
variable {F : ℝ → ℝ} {B : ℝ} (h : HypN F B)
include h

/-- **Lemma 8.1** (`lem:enest`). `k = κε`, `η = ε⁴`, `σ = ηt` with `σ ≤ ε` (the time window `t ≤ ε⁻² |log ε|^{1/2}` of Section 8 is much shorter);
`R = F_σ/F`, `β_σ = R''/R - F_σ''/F_σ`. At the time `t` the function `χ(t)` lies in the domain `H³_N` (`χ1 = χ'`, `χ2 = χ''`, so `Lχ = k²χ - χ2`),
`(χ,φ)` is differentiable and satisfies the equations (8.2)–(8.3) with additional sources `f`, `j`:
`∂ₜχ = kFφ - ηLχ + η(2R'χ'/R + β_σχ) + f`, `∂ₜφ = -kL_D⁻¹ 𝒯_F χ + 𝓔_σ χ + j`, `𝓔_σ χ = -kL_D⁻¹(𝒯_{F_σ}(Rχ) - 𝒯_F χ)`
(`BO k f f' v = -k L_D⁻¹ ((f'v - fv')' + k² f v)`, and `ψ = Rχ`). -/
theorem Lem81 {κ : ℝ} (hκ : 0 < κ) : ∃ τ0 C1 c' K ε0 : ℝ, 0 < τ0 ∧ 0 < C1 ∧ 0 < c' ∧ 0 < K ∧ 0 < ε0 ∧
    ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t, 0 ≤ t → ε ^ 4 * t ≤ ε →
      let k := κ * ε
      let η := ε ^ 4
      let Fs := heat (η * t) F
      let R := fun x => Fs x / F x
      let β := fun x => deriv (deriv R) x / R x - deriv (deriv Fs) x / Fs x
      ∀ (χ : ℝ → H1) (φ : ℝ → H10) (χt χ1 χ2 ψ : H1) (φt j : H10) (f : L2) (s : Set ℝ),
        HasDerivWithinAt χ χt s t → HasDerivWithinAt φ φt s t →
        H1.toL2 χ1 = H1.d (χ t) → H1.toL2 χ2 = H1.d χ1 → H1.f χ1 0 = 0 →
        (∀ x > 0, H1.f ψ x = R x * H1.f (χ t) x) →
        (∀ᵐ x ∂μp, H1.f χt x = k * (F x * H1.f (φ t : H1) x) - η * ((k:ℂ) ^ 2 * H1.f (χ t) x - H1.f χ2 x) +
          η * (((2 * deriv R x / R x : ℝ) : ℂ) * H1.f χ1 x + (β x : ℂ) * H1.f (χ t) x) + f x) →
        φt = BO k F (deriv F) (χ t) + (BO k Fs (deriv Fs) ψ - BO k F (deriv F) (χ t)) + j →
        0 ≤ Nsq F k ε τ0 C1 (χ t) (φ t) ∧
        ∃ D, HasDerivWithinAt (fun t => Nsq F k ε τ0 C1 (χ t) (φ t)) D s t ∧
          D + c' * η * ‖(k:ℂ) ^ 2 • H1.toL2 (χ t) - H1.toL2 χ2‖ ^ 2 ≤ K * ε ^ 2 * Nsq F k ε τ0 C1 (χ t) (φ t) + K / η * ‖f‖ ^ 2 +
            K * √(Nsq F k ε τ0 C1 (χ t) (φ t)) * (ε ^ (-(1/2):ℝ) * ‖mnL (τ0 * ε) f‖ + nk k (j:H1)) := by
  obtain ⟨c, C, s0, hc, hC, hs0, hs01, hP⟩ := h.heat_prof
  have hC0 : 0 < C := by linarith
  obtain ⟨t0, C1, K, ht0, hC1, hK, main⟩ := Lem81_alg hc hC (kb := κ) (C2 := 1 / κ ^ 4) (C3 := 1 / κ) hκ (by positivity) (by positivity)
  obtain ⟨P, p1, p2, p3, -, -, -, -⟩ := hP 0 le_rfl hs0.le
  have hF0 : heat 0 F = F := funext fun x => heat_np le_rfl F x
  have hF1 : heat 0 (deriv F) = deriv F := funext fun x => heat_np le_rfl (deriv F) x
  rw [hF0] at p1 p3; rw [hF1] at p2
  set L := K * κ ^ 2 + K + K / √κ with hL
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  have hL0 : 0 < L := by positivity
  refine ⟨t0 * κ, C1 / κ, 1 / 2, L, min 1 (min s0 (c / C)), by positivity, by positivity, by norm_num, hL0, lt_min one_pos (lt_min hs0 (by positivity)), ?_⟩
  intro ε hε hε0 t ht0' hσ k η Fs R β χ φ χt χ1 χ2 ψ φt j f s dχ dφ r1 r2 r3 hψ hχt hφt
  have hε1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  have hk : 0 < k := by positivity
  have hη : 0 < η := by positivity
  have hσ0 : 0 ≤ η * t := by positivity
  have hσ' : η * t ≤ ε := hσ
  obtain ⟨Q, q1, q2, q3, -, -, d0, d1⟩ := hP (η * t) hσ0 (hσ'.trans (hε0.trans ((min_le_right _ _).trans (min_le_left _ _))))
  -- the energy
  have hN : ∀ (y : H1) (z : H10), Nsq F k ε (t0 * κ) (C1 / κ) y z = NN P k (t0 * k) C1 y z := fun y z => by
    unfold Nsq NN XC Qr Vq
    rw [p3, show t0 * κ * ε = t0 * k by simp only [k]; ring, show C1 / κ / ε = C1 / k by simp only [k]; rw [div_div]]; ring
  simp only [hN]
  set w : H1 := (k:ℂ) ^ 2 • χ t - χ2 with hw
  have hy : χ t = LN k w := eq_LN hk r1 r2 r3
  -- the ratio
  have hR : ∀ x > 0, R x = rat P Q x := fun x hx => by rw [rat_of hx, q1, p1]
  have hRd : ∀ x > 0, deriv R x = rat1 P Q x := fun x hx =>
    ((rat_deriv P Q hx).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds hx] with y hy using hR y hy)).deriv
  have hRdd : ∀ x > 0, deriv (deriv R) x = rat2 P Q x := fun x hx =>
    ((rat1_deriv P Q hx).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds hx] with y hy using hRd y hy)).deriv
  have hFsd : ∀ x > 0, deriv Fs x = Q.F1 x := fun x hx => by
    have := (Q.hF x hx).deriv; rwa [q1] at this
  have hFsdd : ∀ x > 0, deriv (deriv Fs) x = -(Q.V x * Q.F x) := fun x hx =>
    ((Q.hF1 x hx).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds hx] with y hy using hFsd y hy)).deriv
  have hβ : ∀ x > 0, β x = betS P Q x := fun x hx => by
    have : Q.F x ≠ 0 := (Q.F_pos hx).ne'
    simp only [β]
    rw [betS_eq P Q hx, hRdd x hx, hR x hx, hFsdd x hx, show Fs x = Q.F x by rw [q1]]; field_simp; ring
  have hFsD : deriv Fs = Q.F1 := by
    obtain ⟨c0, A, hc0, -, hA, b0, b1, b2, -⟩ := h.bounds
    have ex1 : ∀ x : ℝ, Real.exp (-(c0 * |x|)) ≤ 1 := fun x => Real.exp_le_one_iff.2 (by have := mul_nonneg hc0.le (abs_nonneg x); linarith)
    have b1' : ∀ x, |deriv F x| ≤ A := fun x => (b1 x).trans (mul_le_of_le_one_right (by linarith) (ex1 x))
    rw [q2]; funext x
    exact (heat_dx h.d1 h.s1.continuous b0 b1' (η * t) x).deriv
  have hψ' : ψ = mulH (rat_C1b P Q) (LN k w) := by
    apply H1.eq_of_f; intro x hx
    rw [mulH_f _ _ (le_of_lt hx), hψ x hx, hR x hx, hy]
  have hW : H1.toL2 χt = (k:ℂ) • mulL P.F (H1.toL2 (φ t:H1)) - (η:ℂ) • H1.toL2 w + (η:ℂ) • (mulL (tRS P Q) (H1.d (LN k w)) + mulL (betS P Q) (H1.toL2 (LN k w))) + f := by
    rw [← hy, ← r1]
    apply Lp.ext
    set A := mulL P.F (H1.toL2 (φ t:H1)) with hA
    set B1 := mulL (tRS P Q) (H1.toL2 χ1) with hB1
    set B2 := mulL (betS P Q) (H1.toL2 (χ t)) with hB2
    filter_upwards [Lp.coeFn_add ((k:ℂ) • A - (η:ℂ) • H1.toL2 w + (η:ℂ) • (B1 + B2)) f, Lp.coeFn_add ((k:ℂ) • A - (η:ℂ) • H1.toL2 w) ((η:ℂ) • (B1 + B2)),
      Lp.coeFn_sub ((k:ℂ) • A) ((η:ℂ) • H1.toL2 w), Lp.coeFn_smul (k:ℂ) A, Lp.coeFn_smul (η:ℂ) (H1.toL2 w), Lp.coeFn_smul (η:ℂ) (B1 + B2), Lp.coeFn_add B1 B2,
      mulL_ae P.bddF (H1.toL2 (φ t:H1)), mulL_ae (tRS_meas P Q) (H1.toL2 χ1), mulL_ae (betS_meas P Q) (H1.toL2 (χ t)), H1.ae_eq (φ t:H1), H1.ae_eq χ1, H1.ae_eq (χ t),
      H1.ae_eq w, H1.ae_eq χt, hχt, ae_μp_pos] with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 hx
    rw [a15, a16, a1, Pi.add_apply, a2, Pi.add_apply, a3, Pi.sub_apply, a4, a5, a6, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, a7, Pi.add_apply, a8, a9, a10, a11, a12, a13, a14,
      hw, H1.f_sub, H1.f_smul, hβ x hx, hRd x hx, hR x hx, p1]
    simp only [smul_eq_mul, tRS]
  have hZ : φt = BO k Q.F Q.F1 ψ + j := by rw [hφt, hFsD, show Fs = Q.F from q1.symm]; abel
  have hsk' : η * t ≤ 1 / κ * k := by
    have : 1 / κ * k = ε := by simp only [k]; field_simp
    rw [this]; exact hσ'
  have hsm : C / c * (η * t) ≤ 1 := by
    calc _ ≤ C / c * (c / C) := by gcongr; exact hσ'.trans (hε0.trans ((min_le_right _ _).trans (min_le_right _ _)))
      _ = 1 := by field_simp
  obtain ⟨n0, n1⟩ := main P Q k η (η * t) hk (by simp only [k]; nlinarith) hη (le_of_eq (by simp only [k, η]; field_simp)) hσ0 hsk' hsm
    (fun x hx => by rw [q1, p1]; exact d0 x hx) (fun x hx => by rw [q2, p2]; exact d1 x hx) w (φ t) j ψ χt φt f hψ' hW hZ
  rw [← hy] at n0 n1
  refine ⟨n0, _, NN_deriv P k (t0 * k) C1 dχ dφ, ?_⟩
  have e1 : (k:ℂ) ^ 2 • H1.toL2 (χ t) - H1.toL2 χ2 = H1.toL2 w := by rw [hw, map_sub, map_smul]
  rw [e1, show t0 * κ * ε = t0 * k by simp only [k]; ring]
  set N := NN P k (t0 * k) C1 (χ t) (φ t)
  have hsε : 0 < √ε := Real.sqrt_pos.2 hε
  have e2 : ε ^ (-(1/2):ℝ) = 1 / √ε := by rw [Real.rpow_neg hε.le, Real.sqrt_eq_rpow, one_div]; norm_num
  have e3 : √k = √κ * √ε := Real.sqrt_mul hκ.le _
  have hj := nk_nonneg k (j:H1)
  have hm := norm_nonneg (mnL (t0 * k) f)
  have hsN := Real.sqrt_nonneg N
  have b0 : 0 < K / √κ := by positivity
  have b00 : 0 < K * κ ^ 2 := by positivity
  have b1 : K * k ^ 2 * N ≤ L * ε ^ 2 * N := by
    calc _ = K * κ ^ 2 * ε ^ 2 * N := by simp only [k]; ring
      _ ≤ _ := by gcongr; linarith
  have b2 : K / η * ‖f‖ ^ 2 ≤ L / η * ‖f‖ ^ 2 := by gcongr; linarith
  have b3 : K * √N * (‖mnL (t0 * k) f‖ / √k + nk k (j:H1)) ≤ L * √N * (ε ^ (-(1/2):ℝ) * ‖mnL (t0 * k) f‖ + nk k (j:H1)) := by
    rw [e2, e3]
    calc _ = K / √κ * √N * (1 / √ε * ‖mnL (t0 * k) f‖) + K * √N * nk k (j:H1) := by field_simp
      _ ≤ L * √N * (1 / √ε * ‖mnL (t0 * k) f‖) + L * √N * nk k (j:H1) := by gcongr <;> linarith
      _ = _ := by ring
  linarith

end HypN

end

end Tearing
