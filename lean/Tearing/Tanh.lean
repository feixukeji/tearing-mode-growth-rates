import Tearing.OfH
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # `F = tanh` satisfies (H) with `B = 1`, `b = 1`, `V = 2 sech²` -/

open Set Filter Topology
open scoped ContDiff

namespace Tearing

noncomputable section

theorem tanh_d (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h1 := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : (fun x => Real.sinh x / Real.cosh x) = Real.tanh := funext fun x => (Real.tanh_eq_sinh_div_cosh x).symm
  have h2 : HasDerivAt Real.tanh ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x := by rw [← e]; exact h1
  refine h2.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  have := (Real.cosh_pos x).ne'
  field_simp

theorem tanh_deriv : deriv Real.tanh = fun x => 1 - Real.tanh x ^ 2 := funext fun x => (tanh_d x).deriv
theorem tanh_deriv2 : deriv (deriv Real.tanh) = fun x => -2 * Real.tanh x * (1 - Real.tanh x ^ 2) := by
  rw [tanh_deriv]; funext x
  have := ((tanh_d x).fun_pow 2).const_sub 1
  rw [this.deriv]; push_cast; ring
theorem tanh_deriv3 (x : ℝ) : deriv (deriv (deriv Real.tanh)) x = -2 * (1 - Real.tanh x ^ 2) * (1 - 3 * Real.tanh x ^ 2) := by
  rw [tanh_deriv2]
  have := ((tanh_d x).const_mul (-2)).fun_mul (((tanh_d x).fun_pow 2).const_sub 1)
  rw [this.deriv]; push_cast; ring

theorem one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have h := (Real.cosh_pos x).ne'
  have := Real.cosh_sq x
  field_simp; linarith

theorem sech_le (x : ℝ) : 1 - Real.tanh x ^ 2 ≤ 4 * Real.exp (-2 * |x|) := by
  rw [one_sub_tanh_sq, div_le_iff₀ (pow_pos (Real.cosh_pos x) 2)]
  have h1 : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_pos (-|x|); linarith
  have h2 : Real.exp (-2 * |x|) * (Real.exp |x|) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
  calc 1 = 4 * Real.exp (-2 * |x|) * (Real.exp |x| / 2) ^ 2 := by linear_combination -h2
    _ ≤ _ := by gcongr

theorem sech_pos (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  rw [one_sub_tanh_sq]; have := Real.cosh_pos x; positivity

theorem tanh_V : Vof Real.tanh = fun x => 2 * (1 - Real.tanh x ^ 2) := by
  funext x
  unfold Vof
  split_ifs with h
  · rw [HypH.it3, tanh_deriv3, h, tanh_deriv]; simp
  · rw [HypH.it2, tanh_deriv2]
    have : Real.tanh x ≠ 0 := fun h0 => h (by rw [← Real.tanh_zero] at h0; exact Real.tanh_injective h0)
    field_simp

theorem tanh_HypH : HypH Real.tanh 1 where
  smooth := by
    have e : (fun x => Real.sinh x / Real.cosh x) = Real.tanh := funext fun x => (Real.tanh_eq_sinh_div_cosh x).symm
    rw [← e]; exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'
  odd := Real.tanh_neg
  deriv_pos := fun x _ => by rw [tanh_deriv]; exact sech_pos x
  deriv2_nonpos := fun x hx => by
    rw [HypH.it2, tanh_deriv2]
    have h1 := sech_pos x
    have h2 : 0 ≤ Real.tanh x := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le
    have := mul_nonneg h2 h1.le
    simp only; linarith
  lim := by
    have h1 : ∀ x, 0 ≤ x → |Real.tanh x - 1| ≤ 4 * Real.exp (-(2 * x)) := fun x hx => by
      have h2 : 0 ≤ Real.tanh x := by
        rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le
      have h3 := sech_le x
      have h4 := sech_pos x
      rw [abs_of_nonneg hx] at h3
      have h5 : Real.tanh x < 1 := by nlinarith
      rw [abs_sub_comm, abs_of_pos (by linarith), ← neg_mul]
      nlinarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun x : ℝ => 4 * Real.exp (-(2 * x))) atTop (𝓝 (4 * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)).const_mul 4
    rw [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun x => norm_nonneg _)
      ((eventually_ge_atTop 0).mono h1)
  decay := by
    refine ⟨24, 2, by norm_num, by norm_num, fun x => ?_⟩
    have h1 := sech_le x
    have h2 := sech_pos x
    have h3 : deriv (Vof Real.tanh) x = 2 * (-(2 * Real.tanh x * (1 - Real.tanh x ^ 2))) := by
      rw [tanh_V]
      have := (((tanh_d x).fun_pow 2).const_sub 1).const_mul 2
      rw [this.deriv]; push_cast; ring
    have h4 : |Real.tanh x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
    rw [h3, tanh_V]
    simp only
    rw [abs_of_pos (by linarith), abs_mul, abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos h2]
    have : 2 * |Real.tanh x| * (1 - Real.tanh x ^ 2) ≤ 2 * 1 * (1 - Real.tanh x ^ 2) := by gcongr
    linarith

theorem tanh_b : deriv Real.tanh 0 = 1 := by rw [tanh_deriv]; simp

end

end Tearing
