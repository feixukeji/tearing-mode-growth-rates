import Tearing.Embed4
import Tearing.PcCF

/-! # Testing the flux equation with arbitrary functions, near `z = 0` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- regularisation `F/(F²+δ²)` of `1/F` -/
def mδ (P : Prof c C) (δ x : ℝ) : ℝ := P.F x / (P.F x ^ 2 + δ ^ 2)
def mδ' (P : Prof c C) (δ x : ℝ) : ℝ := P.F1 x * (δ ^ 2 - P.F x ^ 2) / (P.F x ^ 2 + δ ^ 2) ^ 2

theorem mδ_le (P : Prof c C) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : |mδ P δ x| ≤ 1 / δ := by
  have hp : 0 < P.F x ^ 2 + δ ^ 2 := by positivity
  unfold mδ
  rw [abs_div, abs_of_pos hp, div_le_div_iff₀ hp hδ]
  nlinarith [sq_nonneg (|P.F x| - δ), sq_abs (P.F x), abs_nonneg (P.F x)]

theorem mδ'_le (P : Prof c C) {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 0 < x) : |mδ' P δ x| ≤ C / δ ^ 2 := by
  have hp : 0 < P.F x ^ 2 + δ ^ 2 := by positivity
  unfold mδ'
  rw [abs_div, abs_of_pos (by positivity : 0 < (P.F x ^ 2 + δ ^ 2) ^ 2), abs_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := P.F1_le hx.le
  have h2 : |δ ^ 2 - P.F x ^ 2| ≤ P.F x ^ 2 + δ ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg δ, sq_nonneg (P.F x)]
  calc |P.F1 x| * |δ ^ 2 - P.F x ^ 2| * δ ^ 2 ≤ C * (P.F x ^ 2 + δ ^ 2) * (P.F x ^ 2 + δ ^ 2) := by
        have := P.C_pos
        gcongr; nlinarith [sq_nonneg (P.F x)]
    _ = _ := by ring

theorem mδ_C1 (P : Prof c C) {δ : ℝ} (hδ : 0 < δ) : C1b (mδ P δ) (mδ' P δ) := by
  have hp : ∀ x, 0 < P.F x ^ 2 + δ ^ 2 := fun x => by positivity
  have c1 : Continuous (mδ P δ) := P.F_cont.div ((P.F_cont.pow 2).add continuous_const) fun x => (hp x).ne'
  have c2 : Continuous (mδ' P δ) := (P.F1_cont.mul (continuous_const.sub (P.F_cont.pow 2))).div
    (((P.F_cont.pow 2).add continuous_const).pow 2) fun x => (pow_pos (hp x) 2).ne'
  refine ⟨.of_continuous c1 ⟨_, fun x _ => mδ_le P hδ x⟩, .of_continuous c2 ⟨_, fun x hx => mδ'_le P hδ hx⟩, c1, c2, fun x hx => ?_⟩
  have h1 := P.hF x hx
  have h2 : HasDerivAt (fun x => P.F x ^ 2 + δ ^ 2) (2 * P.F x * P.F1 x) x := by
    have := (h1.pow 2).add_const (δ ^ 2); simpa using this
  refine (h1.div h2 (hp x).ne').congr_deriv ?_
  unfold mδ'; congr 1; ring

set_option maxHeartbeats 1600000 in
theorem near_test (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) : ∃ K, 0 < K ∧
    ∀ (P : Prof c C) (k η δ : ℝ) (z : ℂ) (U : HH), 0 < k → k ≤ kb → 0 < δ → δ ≤ 1 →
      (∀ W, ⟪W, PcOp P k η z U⟫ = 0) → ∀ χ : H1,
      ‖⟪H1.toL2 χ, (z / η) • wL P U + Vψ P U⟫‖ ≤
        K * (√δ * ‖(z / η) • wL P U + Vψ P U‖ + 1 / δ ^ 2 * (‖z‖ ^ 2 / k ^ 2 * nk k (HH.x U))) * ‖χ‖ := by
  obtain ⟨J, hJ, hw⟩ := wint (p := 0) (n := 1) (by norm_num) (by norm_num)
  have hC0 : 0 < C := by linarith
  set K1 := √(J / c + 1 / c ^ 4) with hK1
  set K2 := C + 1 + 1 + kb with hK2
  have hK10 : 0 < K1 := Real.sqrt_pos.2 (by positivity)
  have hK20 : 0 < K2 := by positivity
  refine ⟨K1 + K2, by positivity, fun P k η δ z U hk hkb' hδ hδ1 hU χ => ?_⟩
  set g := (z / η) • wL P U + Vψ P U with hg
  set ζ : H10 := ⟨mulH (mδ_C1 P hδ) χ, by
    rw [mem_H10, mulH_f _ _ le_rfl]; simp [mδ, P.F0]⟩ with hζ
  have hζc : (ζ:H1) = mulH (mδ_C1 P hδ) χ := rfl
  have hχd : ‖H1.d χ‖ ≤ ‖χ‖ := by
    have := H1.norm_sq χ
    apply le_of_sq_le_sq _ (norm_nonneg _); nlinarith [sq_nonneg ‖H1.toL2 χ‖]
  have hχl : ‖H1.toL2 χ‖ ≤ ‖χ‖ := by
    have := H1.norm_sq χ
    apply le_of_sq_le_sq _ (norm_nonneg _); nlinarith [sq_nonneg ‖H1.d χ‖]
  have hχ0 : 0 ≤ ‖χ‖ := norm_nonneg _
  -- the displacement equation
  have h1 : ⟪mulL P.F (H1.toL2 (ζ:H1)), g⟫ = z ^ 2 / k ^ 2 * ipk k (HH.x U) (ζ:H1) := by
    have := hU (HH.mk 0 ζ)
    rw [inner_PcOp] at this
    simp only [Pc, HH.p1_mk, HH.x_mk] at this
    have e1 : wv P 0 (ζ:H1) = -mulL P.F (H1.toL2 (ζ:H1)) := by simp [wv]
    have e2 : Qs P k (HH.p1 U) 0 = 0 := by simp [Qs, ipk]
    rw [e1, e2, inner_neg_left, ← wL_apply] at this
    have e3 : g = (z / η) • wL P U + mulL P.V (H1.toL2 (HH.p1 U)) := rfl
    rw [e3]; linear_combination -this
  have hipk : ‖ipk k (HH.x U) (ζ:H1)‖ ≤ nk k (HH.x U) * (K2 / δ ^ 2 * ‖χ‖) := by
    have n1 : ‖H1.toL2 (ζ:H1)‖ ≤ 1 / δ * ‖χ‖ := by
      rw [hζc, mulH_toL2]
      exact (mulL_norm_le (mδ_C1 P hδ).bm (by positivity) (fun x _ => mδ_le P hδ x) _).trans (by gcongr)
    have n2 : ‖H1.d (ζ:H1)‖ ≤ C / δ ^ 2 * ‖χ‖ + 1 / δ * ‖χ‖ := by
      rw [hζc, mulH_dL2]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (mulL_norm_le (mδ_C1 P hδ).bm' (by positivity) (fun x hx => mδ'_le P hδ hx) _).trans (by gcongr)
      · exact (mulL_norm_le (mδ_C1 P hδ).bm (by positivity) (fun x _ => mδ_le P hδ x) _).trans (by gcongr)
    have hδ2 : 1 / δ ≤ 1 / δ ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity); nlinarith
    have m1 := d_le_nk k (HH.x U)
    have m2 := L2_le_nk hk (HH.x U)
    unfold ipk
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
    have hnk := nk_nonneg k (HH.x U)
    calc _ ≤ ‖H1.d (ζ:H1)‖ * ‖H1.d (HH.x U)‖ + k ^ 2 * (‖H1.toL2 (ζ:H1)‖ * ‖H1.toL2 (HH.x U)‖) := by
          gcongr <;> exact norm_inner_le_norm _ _
      _ = ‖H1.d (ζ:H1)‖ * ‖H1.d (HH.x U)‖ + k * ‖H1.toL2 (ζ:H1)‖ * (k * ‖H1.toL2 (HH.x U)‖) := by ring
      _ ≤ (C / δ ^ 2 * ‖χ‖ + 1 / δ ^ 2 * ‖χ‖) * nk k (HH.x U) + kb * (1 / δ ^ 2 * ‖χ‖) * nk k (HH.x U) := by
          gcongr
          · exact n2.trans (by gcongr)
          · exact n1.trans (by gcongr)
      _ = nk k (HH.x U) * ((C + 1 + kb) / δ ^ 2 * ‖χ‖) := by ring
      _ ≤ _ := by gcongr; rw [hK2]; linarith
  -- the remainder
  have hrem : ‖H1.toL2 χ - mulL P.F (H1.toL2 (ζ:H1))‖ ≤ K1 * √δ * ‖χ‖ := by
    have ha : 0 < (c / δ) ^ 2 := by positivity
    obtain ⟨i1, l1⟩ := hw _ ha
    have i2 : IntegrableOn (fun x => ‖H1.toL2 χ x‖ ^ 2) (Ioi 0) := (L2.memLp _).norm.integrable_sq
    have iG : IntegrableOn (fun x => ‖χ‖ ^ 2 * (x ^ (0:ℝ) / (1 + (c / δ) ^ 2 * x ^ 2) ^ 1) +
      δ / c ^ 4 * ‖H1.toL2 χ x‖ ^ 2) (Ioi 0) := (i1.const_mul _).add (i2.const_mul _)
    refine L2_norm_le_of (G := fun x => ‖χ‖ ^ 2 * (x ^ (0:ℝ) / (1 + (c / δ) ^ 2 * x ^ 2) ^ 1) +
      δ / c ^ 4 * ‖H1.toL2 χ x‖ ^ 2) (by positivity) ?_ iG ?_
    · filter_upwards [Lp.coeFn_sub (H1.toL2 χ) (mulL P.F (H1.toL2 (ζ:H1))), mulL_ae P.bddF (H1.toL2 (ζ:H1)),
        H1.ae_eq (ζ:H1), H1.ae_eq χ, ae_μp_pos] with x a1 a2 a3 a4 hx
      have hp : 0 < P.F x ^ 2 + δ ^ 2 := by positivity
      rw [a1, Pi.sub_apply, a2, a3, a4, hζc, mulH_f _ _ hx.le]
      have e1 : H1.f χ x - (P.F x : ℂ) * ((mδ P δ x : ℂ) * H1.f χ x) = ((δ ^ 2 / (P.F x ^ 2 + δ ^ 2) : ℝ) : ℂ) * H1.f χ x := by
        unfold mδ
        have : ((P.F x : ℂ) ^ 2 + δ ^ 2) ≠ 0 := by exact_mod_cast hp.ne'
        push_cast; field_simp; ring
      rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
      have hs := H1.f_norm_le χ x
      have hF := P.F_ge x hx.le
      set q := δ ^ 2 / (P.F x ^ 2 + δ ^ 2) with hq
      have hq0 : 0 ≤ q := by positivity
      have hq1 : q ≤ 1 := by rw [hq, div_le_one hp]; nlinarith [sq_nonneg (P.F x)]
      have hy := sq_nonneg ‖H1.f χ x‖
      rcases le_total x 1 with h | h
      · rw [min_eq_left h] at hF
        have h2 : q ≤ x ^ (0:ℝ) / (1 + (c / δ) ^ 2 * x ^ 2) ^ 1 := by
          rw [Real.rpow_zero, pow_one, hq, div_le_div_iff₀ hp (by positivity)]
          have : (c * x) ^ 2 ≤ P.F x ^ 2 := by gcongr
          have e2 : δ ^ 2 * (1 + (c / δ) ^ 2 * x ^ 2) = δ ^ 2 + (c * x) ^ 2 := by field_simp
          rw [e2]; linarith
        have h3 : 0 ≤ δ / c ^ 4 * ‖H1.f χ x‖ ^ 2 := by positivity
        calc _ ≤ q * ‖χ‖ ^ 2 := by
              have : q ^ 2 ≤ q := by nlinarith
              gcongr
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖χ‖)]
      · rw [min_eq_right h, mul_one] at hF
        have h2 : q ≤ δ ^ 2 / c ^ 2 := by
          rw [hq]; gcongr; have : c ^ 2 ≤ P.F x ^ 2 := by gcongr
          nlinarith [sq_nonneg δ]
        have h3 : q ^ 2 ≤ δ / c ^ 4 := by
          calc _ ≤ (δ ^ 2 / c ^ 2) ^ 2 := by gcongr
            _ = δ ^ 4 / c ^ 4 := by ring
            _ ≤ _ := by gcongr; nlinarith [pow_le_one₀ (n := 3) hδ.le hδ1]
        have h4 : 0 ≤ ‖χ‖ ^ 2 * (x ^ (0:ℝ) / (1 + (c / δ) ^ 2 * x ^ 2) ^ 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h3 hy]
    · rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, ← L2.norm_sq]
      have e3 : ((c / δ) ^ 2) ^ (-((0:ℝ) + 1) / 2) = δ / c := by
        rw [show -((0:ℝ) + 1) / 2 = -(1/2) by norm_num, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq (by positivity), inv_div]
      rw [e3] at l1
      rw [mul_pow, mul_pow, hK1, Real.sq_sqrt (by positivity), Real.sq_sqrt hδ.le]
      calc _ ≤ ‖χ‖ ^ 2 * (J * (δ / c)) + δ / c ^ 4 * ‖χ‖ ^ 2 := by gcongr
        _ = _ := by ring
  have e4 : ⟪H1.toL2 χ, g⟫ = ⟪H1.toL2 χ - mulL P.F (H1.toL2 (ζ:H1)), g⟫ + z ^ 2 / k ^ 2 * ipk k (HH.x U) (ζ:H1) := by
    rw [inner_sub_left, h1]; ring
  rw [e4]
  refine (norm_add_le _ _).trans ?_
  have hnk := nk_nonneg k (HH.x U)
  rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
  calc _ ≤ K1 * √δ * ‖χ‖ * ‖g‖ + ‖z‖ ^ 2 / k ^ 2 * (nk k (HH.x U) * (K2 / δ ^ 2 * ‖χ‖)) := by
        gcongr; exact (norm_inner_le_norm _ _).trans (by gcongr)
    _ = (K1 * (√δ * ‖g‖) + K2 * (1 / δ ^ 2 * (‖z‖ ^ 2 / k ^ 2 * nk k (HH.x U)))) * ‖χ‖ := by ring
    _ ≤ _ := by
        gcongr
        have q1 : 0 ≤ √δ * ‖g‖ := by positivity
        have q2 : 0 ≤ 1 / δ ^ 2 * (‖z‖ ^ 2 / k ^ 2 * nk k (HH.x U)) := by positivity
        nlinarith [mul_nonneg hK10.le q2, mul_nonneg hK20.le q1]

end

end Tearing
