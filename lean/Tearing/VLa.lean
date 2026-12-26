import Tearing.Tac
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The viscous layer: the decaying solution of `Y'' = p⁴ Y` -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

/-- integrand of the Bessel-type integral -/
def Kg (a P t : ℝ) : ℝ := t ^ (a - 1) * Real.exp (-t - P / t)
/-- `K_a(p) = ∫₀^∞ t^{a-1} e^{-t-p⁶/(36t)} dt` -/
def Kb (a p : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), Kg a (p ^ 6 / 36) t

theorem Kg_meas (a P : ℝ) : AEStronglyMeasurable (Kg a P) (volume.restrict (Ioi 0)) := by
  apply Measurable.aestronglyMeasurable; unfold Kg; fun_prop

theorem exp_neg_le_pow {y : ℝ} (hy : 0 < y) (n : ℕ) : Real.exp (-y) ≤ n.factorial / y ^ n := by
  have h := Real.pow_div_factorial_le_exp y hy.le n
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos y) (by positivity), inv_div]; exact h

theorem Kg_int_of_pos {a P : ℝ} (ha : 0 < a) (hP : 0 ≤ P) : IntegrableOn (Kg a P) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent ha).mono' (Kg_meas a P) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  unfold Kg; rw [Real.norm_of_nonneg (by positivity), mul_comm]
  gcongr; have : 0 ≤ P / t := by positivity
  linarith

theorem Kg_int {P : ℝ} (hP : 0 < P) (a : ℝ) : IntegrableOn (Kg a P) (Ioi 0) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  refine ((Real.GammaIntegral_convergent (s := a + n) (by linarith)).const_mul (n.factorial / P ^ n)).mono' (Kg_meas a P) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  unfold Kg; rw [Real.norm_of_nonneg (by positivity), show -t - P / t = -t + -(P / t) by ring, Real.exp_add]
  have h1 := exp_neg_le_pow (div_pos hP ht') n
  have h2 : t ^ (a + n - 1) = t ^ (a - 1) * t ^ n := by
    rw [show a + n - 1 = a - 1 + n by ring, Real.rpow_add ht', Real.rpow_natCast]
  rw [h2]
  calc _ ≤ t ^ (a - 1) * (Real.exp (-t) * (n.factorial / (P / t) ^ n)) := by gcongr
    _ = _ := by rw [div_pow]; field_simp

theorem Kb_deriv {p : ℝ} (hp : 0 < p) (a : ℝ) : HasDerivAt (Kb a) (-(p ^ 5 / 6) * Kb (a - 1) p) p := by
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0:ℝ))) (F := fun p t => Kg a (p ^ 6 / 36) t)
    (F' := fun p t => -(p ^ 5 / 6) * Kg (a - 1) (p ^ 6 / 36) t) (x₀ := p) (s := Ioo (p / 2) (2 * p))
    (bound := fun t => (2 * p) ^ 5 / 6 * Kg (a - 1) ((p / 2) ^ 6 / 36) t) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun q => Kg_meas a _) (Kg_int (by positivity) a) ((Kg_meas (a - 1) _).const_mul _) ?_
    ((Kg_int (by positivity) (a - 1)).const_mul _) ?_).2
  · unfold Kb; rw [← integral_const_mul]; exact hd
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht q hq
    have ht' : 0 < t := ht
    have hq0 : 0 < q := by linarith [hq.1]
    unfold Kg
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 := hq.1.le; have h2 := hq.2.le
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht q hq
    have ht' : 0 < t := ht
    unfold Kg
    have h1 : HasDerivAt (fun q : ℝ => -t - q ^ 6 / 36 / t) (-(6 * q ^ 5 / 36 / t)) q := by
      have := (((hasDerivAt_pow 6 q).div_const 36).div_const t).const_sub (-t)
      refine this.congr_deriv ?_; push_cast; ring
    refine (h1.exp.const_mul (t ^ (a - 1))).congr_deriv ?_
    have : t ^ (a - 1) = t ^ (a - 1 - 1) * t := by nth_rewrite 3 [← Real.rpow_one t]; rw [← Real.rpow_add ht']; ring_nf
    rw [this]; field_simp; norm_num

theorem Kb_reflect {p : ℝ} (hp : 0 < p) (a : ℝ) : Kb (-a) p = (p ^ 6 / 36) ^ (-a) * Kb a p := by
  set P := p ^ 6 / 36 with hP
  have hP0 : 0 < P := by positivity
  have h1 := integral_comp_rpow_Ioi (Kg (-a) P) (show (-1:ℝ) ≠ 0 by norm_num)
  have h2 := integral_comp_mul_left_Ioi (fun u => (|(-1:ℝ)| * u ^ ((-1:ℝ) - 1)) • Kg (-a) P (u ^ (-1:ℝ))) 0 (inv_pos.2 hP0)
  rw [mul_zero, inv_inv] at h2
  unfold Kb; rw [← hP, ← h1]
  have h3 : ∫ u in Ioi (0:ℝ), (|(-1:ℝ)| * u ^ ((-1:ℝ) - 1)) • Kg (-a) P (u ^ (-1:ℝ)) =
      P⁻¹ * ∫ x in Ioi (0:ℝ), (|(-1:ℝ)| * (P⁻¹ * x) ^ ((-1:ℝ) - 1)) • Kg (-a) P ((P⁻¹ * x) ^ (-1:ℝ)) := by
    rw [h2, smul_eq_mul]; field_simp
  rw [h3, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  simp only [smul_eq_mul]
  unfold Kg
  have e1 : (P⁻¹ * x) ^ (-1:ℝ) = P / x := by rw [Real.rpow_neg_one]; field_simp
  have e2 : (P⁻¹ * x) ^ ((-1:ℝ) - 1) = P ^ 2 / x ^ 2 := by
    rw [show (-1:ℝ) - 1 = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast]; field_simp
  have e3 : (P / x) ^ (-a - 1) = P ^ (-a) * P⁻¹ * (x ^ (a - 1) * x ^ 2) := by
    rw [Real.div_rpow hP0.le hx'.le, sub_eq_add_neg, Real.rpow_add hP0, Real.rpow_neg_one, ← Real.rpow_natCast x 2, ← Real.rpow_add hx', div_eq_mul_inv,
      ← Real.rpow_neg hx'.le]
    congr 2; push_cast; ring
  rw [e1, e2, e3, abs_neg, abs_one, show -(P / x) - P / (P / x) = -x - P / x by field_simp; ring]
  field_simp

theorem Kb_nonneg (a p : ℝ) : 0 ≤ Kb a p := setIntegral_nonneg measurableSet_Ioi fun t ht => by
  have ht' : 0 < t := ht
  unfold Kg; positivity

theorem Kb_zero {a : ℝ} (ha : 0 < a) : Kb a 0 = Real.Gamma a := by
  rw [Real.Gamma_eq_integral ha]; unfold Kb
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  unfold Kg; simp; ring

theorem Kb_le {a : ℝ} (ha : 0 < a) {p : ℝ} (hp : 0 ≤ p) : Kb a p ≤ 2 ^ a * Real.Gamma a * Real.exp (-(p ^ 3 / 6)) := by
  have i1 : IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(1/2 * t))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := a - 1) (p := 1) (b := 1/2) (by linarith) one_pos (by norm_num)
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp
  have h1 : ∫ t in Ioi (0:ℝ), t ^ (a - 1) * Real.exp (-(1/2 * t)) = 2 ^ a * Real.Gamma a := by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha (by norm_num)]; norm_num
  rw [← h1, ← integral_mul_const]
  refine setIntegral_mono_on (Kg_int_of_pos ha (by positivity)) (i1.mul_const _) measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  unfold Kg
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  have h2 : p ^ 3 / 6 ≤ t / 2 + p ^ 6 / 36 / t := by
    have : t / 2 + p ^ 6 / 36 / t - p ^ 3 / 6 = ((t - p ^ 3 / 6) ^ 2 + (t ^ 2 / 2 - t ^ 2 / 2) + (p ^ 3 / 6) * t - t ^ 2 / 2) / t := by field_simp; ring
    have h3 : p ^ 6 / 36 / t = (p ^ 3 / 6) ^ 2 / t := by ring
    rw [h3]
    have h4 : 0 ≤ (t / 2 + (p ^ 3 / 6) ^ 2 / t - p ^ 3 / 6) := by
      have : t / 2 + (p ^ 3 / 6) ^ 2 / t - p ^ 3 / 6 = (t ^ 2 / 2 + (p ^ 3 / 6) ^ 2 - p ^ 3 / 6 * t) / t := by field_simp
      rw [this]; apply div_nonneg _ ht'.le
      nlinarith [sq_nonneg (t / 2 - p ^ 3 / 6), sq_nonneg t]
    linarith
  linarith

theorem Kb_cont0 {a : ℝ} (ha : 0 < a) : Continuous (Kb a) := by
  unfold Kb
  refine continuous_of_dominated (bound := fun t => Real.exp (-t) * t ^ (a - 1)) (fun p => Kg_meas a _) (fun p => ?_) (Real.GammaIntegral_convergent ha) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    unfold Kg; rw [Real.norm_of_nonneg (by positivity), mul_comm]
    gcongr; have : 0 ≤ p ^ 6 / 36 / t := by positivity
    linarith
  · filter_upwards with t; unfold Kg; fun_prop

/-- `Y(p) = K_{1/6}(p)/Γ(1/6)`, the decaying solution of `Y'' = p⁴Y`, `Y(0) = 1` -/
def Y0 (p : ℝ) : ℝ := Kb (1/6) p / Real.Gamma (1/6)
/-- `Y'` -/
def Y1 (p : ℝ) : ℝ := -(6 ^ (2/3:ℝ) / Real.Gamma (1/6)) * Kb (5/6) p

theorem Y0_zero : Y0 0 = 1 := by
  unfold Y0; rw [Kb_zero (by norm_num), div_self (Real.Gamma_pos_of_pos (by norm_num)).ne']
theorem Y1_zero : Y1 0 = -(6 ^ (2/3:ℝ) * Real.Gamma (5/6) / Real.Gamma (1/6)) := by
  unfold Y1; rw [Kb_zero (by norm_num)]; ring
theorem Y0_cont : Continuous Y0 := (Kb_cont0 (by norm_num)).div_const _
theorem Y1_cont : Continuous Y1 := continuous_const.mul (Kb_cont0 (by norm_num))

theorem Y0_deriv {p : ℝ} (hp : 0 < p) : HasDerivAt Y0 (Y1 p) p := by
  refine ((Kb_deriv hp (1/6)).div_const (Real.Gamma (1/6))).congr_deriv ?_
  have h1 := Kb_reflect hp (5/6)
  rw [show (1/6 - 1 : ℝ) = -(5/6) by norm_num, h1]
  have e : (p ^ 6 / 36) ^ (-(5/6):ℝ) = p⁻¹ ^ 5 * (6 ^ (2/3:ℝ) * 6) := by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul hp.le, show (36:ℝ) = 6 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      div_eq_mul_inv, ← Real.rpow_neg (by norm_num), show ((6:ℕ):ℝ) * -(5/6) = ((-5:ℤ):ℝ) by norm_num, Real.rpow_intCast]
    have : (6:ℝ) ^ (-(2 * -(5/6)):ℝ) = 6 ^ (2/3:ℝ) * 6 := by
      have h6 : (6:ℝ) ^ (2/3:ℝ) * 6 = 6 ^ (2/3 + 1 : ℝ) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
      rw [h6]; norm_num
    rw [this]; field_simp
  rw [e]; unfold Y1; field_simp

theorem Y1_deriv {p : ℝ} (hp : 0 < p) : HasDerivAt Y1 (p ^ 4 * Y0 p) p := by
  refine ((Kb_deriv hp (5/6)).const_mul (-(6 ^ (2/3:ℝ) / Real.Gamma (1/6)))).congr_deriv ?_
  have h1 := Kb_reflect hp (1/6)
  rw [show (5/6 - 1 : ℝ) = -(1/6) by norm_num, h1]
  have e : (p ^ 6 / 36) ^ (-(1/6):ℝ) = p⁻¹ * 6 ^ (1/3:ℝ) := by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul hp.le, show (36:ℝ) = 6 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      div_eq_mul_inv, ← Real.rpow_neg (by norm_num), show ((6:ℕ):ℝ) * -(1/6) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have e2 : (6:ℝ) ^ (2/3:ℝ) * 6 ^ (1/3:ℝ) = 6 := by rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [e]; unfold Y0
  calc _ = (6 ^ (2/3:ℝ) * 6 ^ (1/3:ℝ)) * (p ^ 5 * p⁻¹) / 6 * Kb (1/6) p / Real.Gamma (1/6) := by ring
    _ = _ := by rw [e2]; field_simp

theorem Y_bound : ∃ K, 0 < K ∧ ∀ p, 0 ≤ p → |Y0 p| ≤ K * Real.exp (-p) ∧ |Y1 p| ≤ K * Real.exp (-p) := by
  have g1 := Real.Gamma_pos_of_pos (show (0:ℝ) < 1/6 by norm_num)
  have g2 := Real.Gamma_pos_of_pos (show (0:ℝ) < 5/6 by norm_num)
  set K1 := 2 ^ (1/6:ℝ) * Real.Gamma (1/6) / Real.Gamma (1/6) with hK1
  set K2 := 6 ^ (2/3:ℝ) / Real.Gamma (1/6) * (2 ^ (5/6:ℝ) * Real.Gamma (5/6)) with hK2
  have hK10 : 0 < K1 := by positivity
  have hK20 : 0 < K2 := by positivity
  have he : ∀ p : ℝ, 0 ≤ p → Real.exp (-(p ^ 3 / 6)) ≤ Real.exp 2 * Real.exp (-p) := fun p hp => by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hp (sq_nonneg (p - 3/2)), sq_nonneg (p - 3/2)]
  have e2 := Real.exp_pos 2
  refine ⟨(K1 + K2) * Real.exp 2, by positivity, fun p hp => ⟨?_, ?_⟩⟩
  · unfold Y0; rw [abs_div, abs_of_nonneg (Kb_nonneg _ _), abs_of_pos g1]
    calc _ ≤ 2 ^ (1/6:ℝ) * Real.Gamma (1/6) * (Real.exp 2 * Real.exp (-p)) / Real.Gamma (1/6) := by
          gcongr; exact (Kb_le (by norm_num) hp).trans (by gcongr; exact he p hp)
      _ = K1 * Real.exp 2 * Real.exp (-p) := by rw [hK1]; ring
      _ ≤ _ := by gcongr; linarith
  · unfold Y1; rw [abs_mul, abs_neg, abs_of_nonneg (Kb_nonneg _ _), abs_of_pos (by positivity)]
    calc _ ≤ 6 ^ (2/3:ℝ) / Real.Gamma (1/6) * (2 ^ (5/6:ℝ) * Real.Gamma (5/6) * (Real.exp 2 * Real.exp (-p))) := by
          gcongr; exact (Kb_le (by norm_num) hp).trans (by gcongr; exact he p hp)
      _ = K2 * Real.exp 2 * Real.exp (-p) := by rw [hK2]; ring
      _ ≤ _ := by gcongr; linarith

end

end Tearing
