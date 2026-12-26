import Tearing.ThmDbc
import Tearing.VN
import Tearing.VA2

/-! # Towards Lemma 4.1: coercivity of `Q` on functions vanishing at `0`, up to the value at `1` -/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Tearing

noncomputable section

variable {c C : ℝ}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `∫ F²|(v/F)'|²` -/
def SSq (P : Prof c C) (v : H1) : ℝ := ∫ x in Ioi (0:ℝ), ‖H1.d v x - P.g x * H1.f v x‖ ^ 2

theorem SSq_nonneg (P : Prof c C) (v : H1) : 0 ≤ SSq P v := integral_nonneg fun _ => sq_nonneg _

theorem Qr_SSq (P : Prof c C) (k : ℝ) (v : H10) : Qr P k v = SSq P v + k ^ 2 * ‖H1.toL2 (v:H1)‖ ^ 2 := (ground_state P k v).2

theorem SSq_le (P : Prof c C) (k : ℝ) (v : H10) : SSq P v ≤ Qr P k v := by
  rw [Qr_SSq]; have : 0 ≤ k ^ 2 * ‖H1.toL2 (v:H1)‖ ^ 2 := by positivity
  linarith

theorem r_mem (P : Prof c C) (v : H10) : MemLp (fun x => H1.d (v:H1) x - P.g x * H1.f (v:H1) x) 2 μp := by
  have hm : AEStronglyMeasurable (fun x => H1.d (v:H1) x - P.g x * H1.f (v:H1) x) μp := by
    refine (Lp.aestronglyMeasurable _).sub (AEStronglyMeasurable.mul ?_ (H1.f_continuous _).aestronglyMeasurable)
    refine Complex.continuous_ofReal.comp_aestronglyMeasurable (ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi)
    exact (P.g_hasDerivAt hx).continuousAt.continuousWithinAt
  exact (memLp_two_iff_integrable_sq_norm hm).2 (ground_state P 0 v).1

theorem osc (P : Prof c C) (v : H10) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ‖H1.f (v:H1) y / P.F y - H1.f (v:H1) x / P.F x‖ ≤ 1 / (c * min x 1) * (√(y - x) * √(SSq P v)) := by
  have hc := P.c_pos
  have hF : ∀ t ∈ Icc x y, 0 < P.F t := fun t ht => P.F_pos (hx.trans_le ht.1)
  have hFc : ContinuousOn (fun t => ((P.F t : ℝ) : ℂ)) (Icc x y) := (Complex.continuous_ofReal.comp P.F_cont).continuousOn
  have hF0 : ∀ t ∈ Icc x y, ((P.F t : ℝ) : ℂ) ≠ 0 := fun t ht => Complex.ofReal_ne_zero.2 (hF t ht).ne'
  have hd : ∀ t ∈ Icc x y, HasDerivAt (fun t => ((P.F t : ℝ) : ℂ)⁻¹) (-(P.F1 t : ℂ) / (P.F t : ℂ) ^ 2) t := fun t ht =>
    ((P.hF t (hx.trans_le ht.1)).ofReal_comp).fun_inv (hF0 t ht)
  have hdc : ContinuousOn (fun t => -(P.F1 t : ℂ) / (P.F t : ℂ) ^ 2) (Icc x y) :=
    ((Complex.continuous_ofReal.comp P.F1_cont).neg.continuousOn).div (hFc.pow 2) fun t ht => pow_ne_zero _ (hF0 t ht)
  have hI : ∀ z ∈ Icc x y, IntervalIntegrable (fun t => -(P.F1 t : ℂ) / (P.F t : ℂ) ^ 2) volume x z := fun z hz =>
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hz.1]; exact hdc.mono (Icc_subset_Icc_right hz.2))
  have h := ftc_mul (U := fun t => ((P.F t : ℝ) : ℂ)⁻¹) (V := H1.f (v:H1)) (u := fun t => -(P.F1 t : ℂ) / (P.F t : ℂ) ^ 2) (v := H1.d (v:H1)) hxy
    (fun z hz => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (by rw [uIcc_of_le hz.1] at ht; exact ⟨ht.1, ht.2.trans hz.2⟩)) (hI z hz)]; ring)
    (fun z hz => by rw [← H1.f_sub_eq _ hx.le (hx.le.trans hz.1)]; ring) (hI y ⟨hxy, le_rfl⟩) (L2.intInt _ hx.le (hx.le.trans hxy))
  have e : H1.f (v:H1) y / P.F y - H1.f (v:H1) x / P.F x = ∫ t in x..y, ((P.F t : ℝ) : ℂ)⁻¹ * (H1.d (v:H1) t - P.g t * H1.f (v:H1) t) := by
    rw [div_eq_inv_mul, div_eq_inv_mul, h]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hxy] at ht
    have := hF0 t ht
    simp only [Prof.g]; push_cast; field_simp; ring
  have hm : 0 < c * min x 1 := mul_pos hc (lt_min hx one_pos)
  have hr := r_mem P v
  have hn : MemLp (fun t => ((‖H1.d (v:H1) t - P.g t * H1.f (v:H1) t‖ : ℝ) : ℂ)) 2 μp := hr.norm.ofReal
  have h1 := norm_integral_le_sqrt hn hx.le hxy
  simp only [Complex.norm_real, norm_norm] at h1
  rw [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_of_nonneg (intervalIntegral.integral_nonneg hxy fun _ _ => norm_nonneg _)] at h1
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hxy (Eventually.of_forall fun t ht => ?_)
    (((intInt_of_memLp hr hx.le (hx.le.trans hxy)).norm).const_mul _)
  have ht0 : 0 < t := hx.trans ht.1
  have hmt : c * min x 1 ≤ P.F t := le_trans (by gcongr; exact ht.1.le) (P.F_ge t ht0.le)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (P.F_nonneg ht0.le), one_div]
  gcongr

/-- pointwise bound of `v ∈ H¹₀` by `∫ F²|(v/F)'|²` and the value at `1` -/
theorem ptw (P : Prof c C) (v : H10) {x : ℝ} (hx : 0 < x) :
    ‖H1.f (v:H1) x‖ ^ 2 ≤ 2 * (C / c) ^ 2 * (‖H1.f (v:H1) 1‖ ^ 2 + (1 + x) * SSq P v) := by
  have hc := P.c_pos; have hC := P.C_pos
  have hS := SSq_nonneg P v
  have hFx := P.F_pos hx; have hF1 := P.F_pos one_pos
  have hF1c : c ≤ P.F 1 := by simpa using P.F_ge 1 zero_le_one
  have key : ‖H1.f (v:H1) x / P.F x - H1.f (v:H1) 1 / P.F 1‖ * P.F x ≤ C / c * (√(1 + x) * √(SSq P v)) := by
    rcases le_total x 1 with h | h
    · have h1 := osc P v hx h
      rw [norm_sub_rev, min_eq_left h] at h1
      calc _ ≤ 1 / (c * x) * (√(1 - x) * √(SSq P v)) * (C * x) := by gcongr; exact P.F_le_mul hx.le
        _ = C / c * (√(1 - x) * √(SSq P v)) := by field_simp
        _ ≤ _ := by gcongr; linarith
    · have h1 := osc P v one_pos h
      rw [min_self, mul_one] at h1
      calc _ ≤ 1 / c * (√(x - 1) * √(SSq P v)) * C := by gcongr; exact P.F_le x hx.le
        _ = C / c * (√(x - 1) * √(SSq P v)) := by ring
        _ ≤ _ := by gcongr; linarith
  have h2 : ‖H1.f (v:H1) x‖ ≤ C / c * ‖H1.f (v:H1) 1‖ + C / c * (√(1 + x) * √(SSq P v)) := by
    have hFx' : ((P.F x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hFx.ne'
    have e : H1.f (v:H1) x = (H1.f (v:H1) 1 / P.F 1) * P.F x + (H1.f (v:H1) x / P.F x - H1.f (v:H1) 1 / P.F 1) * P.F x := by
      field_simp; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hF1.le, Real.norm_of_nonneg hFx.le]
      calc _ ≤ ‖H1.f (v:H1) 1‖ / c * C := by gcongr; exact P.F_le x hx.le
        _ = _ := by ring
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hFx.le]; exact key
  have h3 : (√(1 + x) * √(SSq P v)) ^ 2 = (1 + x) * SSq P v := by rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hS]
  calc _ ≤ (C / c * ‖H1.f (v:H1) 1‖ + C / c * (√(1 + x) * √(SSq P v))) ^ 2 := by gcongr
    _ ≤ 2 * (C / c) ^ 2 * (‖H1.f (v:H1) 1‖ ^ 2 + (√(1 + x) * √(SSq P v)) ^ 2) := by
      nlinarith [sq_nonneg (C / c * ‖H1.f (v:H1) 1‖ - C / c * (√(1 + x) * √(SSq P v)))]
    _ = _ := by rw [h3]

/-- `‖v‖_k² ≤ K (Q(v) + |v(1)|²)` on `H¹₀`, with `K` independent of `k` -/
theorem nk2_le_Q (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ) (v : H10),
    nk2 k v ≤ K * (Qr P k v + ‖H1.f (v:H1) 1‖ ^ 2) := by
  obtain ⟨J, hJ, iJ, lJ⟩ := exp_lin hc
  have hC0 : 0 < C := by linarith
  refine ⟨1 + C * (2 * (C / c) ^ 2) * J, by have : 0 ≤ C * (2 * (C / c) ^ 2) * J := by positivity
                                            linarith, fun P k v => ?_⟩
  have hS := SSq_nonneg P v
  have hSQ := SSq_le P k v
  set m := ‖H1.f (v:H1) 1‖ ^ 2 with hm
  have hm0 : 0 ≤ m := sq_nonneg _
  have hV : Vq P v ≤ C * (2 * (C / c) ^ 2) * (m + SSq P v) * J := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lJ (by positivity))
    rw [← integral_const_mul]
    refine setIntegral_mono_on (Vq_integrable P v) (iJ.const_mul _) measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    calc _ ≤ C * Real.exp (-(c * x)) * (2 * (C / c) ^ 2 * (m + (1 + x) * SSq P v)) := by
          refine mul_le_mul ((le_abs_self _).trans (P.V_dec x hx0.le)) (ptw P v hx0) (sq_nonneg _) (by positivity)
      _ ≤ C * Real.exp (-(c * x)) * (2 * (C / c) ^ 2 * ((1 + x) ^ 2 * (m + SSq P v))) := by
          gcongr
          nlinarith [mul_nonneg hx0.le hm0, mul_nonneg hx0.le hS, mul_nonneg (sq_nonneg x) hm0, mul_nonneg (sq_nonneg x) hS]
      _ = _ := by ring
  have h3 : nk2 k v = Qr P k v + Vq P v := by unfold Qr; ring
  have hQ0 : 0 ≤ Qr P k v := hS.trans hSQ
  have : C * (2 * (C / c) ^ 2) * (m + SSq P v) * J ≤ C * (2 * (C / c) ^ 2) * (m + Qr P k v) * J := by gcongr
  rw [h3]; nlinarith

end

end Tearing
