import Tearing.Mult
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Equilibrium profiles -/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Tearing

noncomputable section

/-- `V = -F''/F`, extended by its limit `-F'''(0)/F'(0)` at `x = 0`. -/
def Vof (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then -iteratedDeriv 3 F 0 / deriv F 0 else -iteratedDeriv 2 F x / F x

/-- Hypothesis **(H)** of the paper. -/
structure HypH (F : ℝ → ℝ) (Binf : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  odd : ∀ x, F (-x) = -F x
  deriv_pos : ∀ x, 0 ≤ x → 0 < deriv F x
  deriv2_nonpos : ∀ x, 0 ≤ x → iteratedDeriv 2 F x ≤ 0
  lim : Tendsto F atTop (𝓝 Binf)
  decay : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x, |Vof F x| + |deriv (Vof F) x| ≤ C * Real.exp (-c * |x|)

/-- A profile on the half-line together with quantitative bounds with constants `c`, `C`.
All estimates of the paper depend on the profile only through these two constants. -/
structure Prof (c C : ℝ) where
  /-- the field -/
  F : ℝ → ℝ
  /-- its derivative -/
  F1 : ℝ → ℝ
  /-- `-F''/F` -/
  V : ℝ → ℝ
  /-- `F'(0)` -/
  b : ℝ
  /-- `F(∞)` -/
  B : ℝ
  F_cont : Continuous F
  F1_cont : Continuous F1
  V_cont : Continuous V
  F0 : F 0 = 0
  F1_0 : F1 0 = b
  hF : ∀ x > 0, HasDerivAt F (F1 x) x
  hF1 : ∀ x > 0, HasDerivAt F1 (-(V x * F x)) x
  c_pos : 0 < c
  c_le : c ≤ 1
  C_ge : 1 ≤ C
  b_ge : c ≤ b
  F_ge : ∀ x, 0 ≤ x → c * min x 1 ≤ F x
  F_le : ∀ x, 0 ≤ x → F x ≤ C
  F_lim : ∀ x, 0 ≤ x → |F x - B| ≤ C * Real.exp (-(c * x))
  F1_dec : ∀ x, 0 ≤ x → |F1 x| ≤ C * Real.exp (-(c * x))
  V_dec : ∀ x, 0 ≤ x → |V x| ≤ C * Real.exp (-(c * x))

namespace Prof

variable {c C : ℝ} (P : Prof c C)

include P

theorem C_pos : 0 < C := lt_of_lt_of_le one_pos P.C_ge

theorem F_pos {x : ℝ} (hx : 0 < x) : 0 < P.F x :=
  lt_of_lt_of_le (mul_pos P.c_pos (lt_min hx one_pos)) (P.F_ge x hx.le)

theorem F_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.F x :=
  le_trans (mul_nonneg P.c_pos.le (le_min hx zero_le_one)) (P.F_ge x hx)

theorem b_pos : 0 < P.b := lt_of_lt_of_le P.c_pos P.b_ge

theorem exp_le_one {x : ℝ} (hx : 0 ≤ x) : Real.exp (-(c * x)) ≤ 1 :=
  Real.exp_le_one_iff.2 (by have := mul_nonneg P.c_pos.le hx; linarith)

theorem b_le : P.b ≤ C := by
  have := P.F1_dec 0 le_rfl
  rw [P.F1_0, abs_of_pos P.b_pos] at this; simpa using this

theorem V_le {x : ℝ} (hx : 0 ≤ x) : |P.V x| ≤ C :=
  (P.V_dec x hx).trans (mul_le_of_le_one_right P.C_pos.le (P.exp_le_one hx))

theorem F1_le {x : ℝ} (hx : 0 ≤ x) : |P.F1 x| ≤ C :=
  (P.F1_dec x hx).trans (mul_le_of_le_one_right P.C_pos.le (P.exp_le_one hx))

theorem exp_tendsto : Tendsto (fun x : ℝ => C * Real.exp (-(c * x))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => -(c * x)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop P.c_pos)
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C

theorem F_tendsto : Tendsto P.F atTop (𝓝 P.B) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ P.exp_tendsto
  filter_upwards [eventually_ge_atTop 0] with x hx using P.F_lim x hx

theorem V_tendsto : Tendsto P.V atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ P.exp_tendsto
  filter_upwards [eventually_ge_atTop 0] with x hx using P.V_dec x hx

theorem F1_tendsto : Tendsto P.F1 atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ P.exp_tendsto
  filter_upwards [eventually_ge_atTop 0] with x hx using P.F1_dec x hx

theorem B_ge : c ≤ P.B := by
  refine ge_of_tendsto P.F_tendsto ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have := P.F_ge x (zero_le_one.trans hx)
  rwa [min_eq_right hx, mul_one] at this

theorem B_pos : 0 < P.B := lt_of_lt_of_le P.c_pos P.B_ge

theorem B_le : P.B ≤ C := by
  refine le_of_tendsto P.F_tendsto ?_
  filter_upwards [eventually_ge_atTop 0] with x hx using P.F_le x hx

theorem bddF : BddM P.F := .of_continuous P.F_cont ⟨C, fun x hx => by
  rw [abs_of_nonneg (P.F_nonneg hx.le)]; exact P.F_le x hx.le⟩
theorem bddF1 : BddM P.F1 := .of_continuous P.F1_cont ⟨C, fun _ hx => P.F1_le hx.le⟩
theorem bddV : BddM P.V := .of_continuous P.V_cont ⟨C, fun _ hx => P.V_le hx.le⟩

theorem F_eq_int {x : ℝ} (hx : 0 ≤ x) : P.F x = ∫ t in (0:ℝ)..x, P.F1 t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx P.F_cont.continuousOn
    (fun t ht => P.hF t ht.1) (P.F1_cont.intervalIntegrable _ _), P.F0, sub_zero]

theorem F1_eq_int {x : ℝ} (hx : 0 ≤ x) : P.F1 x = P.b - ∫ t in (0:ℝ)..x, P.V t * P.F t := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx P.F1_cont.continuousOn
    (fun t ht => P.hF1 t ht.1) ((P.V_cont.mul P.F_cont).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, P.F1_0] at this
  linarith

/-- `F(x) ≤ C x` -/
theorem F_le_mul {x : ℝ} (hx : 0 ≤ x) : P.F x ≤ C * x := by
  rw [P.F_eq_int hx]
  refine (le_abs_self _).trans ?_
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := P.F1) (C := C)
    (fun t ht => by rw [uIoc_of_le hx] at ht; exact P.F1_le ht.1.le)
  rwa [sub_zero, abs_of_nonneg hx] at this

/-- `|F'(x) - b| ≤ C² x²` -/
theorem F1_sub_le {x : ℝ} (hx : 0 ≤ x) : |P.F1 x - P.b| ≤ C ^ 2 * x ^ 2 := by
  have e : P.F1 x - P.b = -∫ t in (0:ℝ)..x, P.V t * P.F t := by rw [P.F1_eq_int hx]; ring
  rw [e, abs_neg]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (f := fun t => P.V t * P.F t) (C := C * (C * x))
    (fun t ht => by
      rw [uIoc_of_le hx] at ht
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (P.F_nonneg ht.1.le)]
      have h1 := P.V_le ht.1.le
      have h2 := P.F_le_mul ht.1.le
      have h3 : C * t ≤ C * x := mul_le_mul_of_nonneg_left ht.2 P.C_pos.le
      exact mul_le_mul h1 (h2.trans h3) (P.F_nonneg ht.1.le) P.C_pos.le)
  rw [sub_zero, abs_of_nonneg hx, Real.norm_eq_abs] at this
  refine this.trans (le_of_eq (by ring))

/-- `|F(x) - b x| ≤ C² x³` -/
theorem F_sub_le {x : ℝ} (hx : 0 ≤ x) : |P.F x - P.b * x| ≤ C ^ 2 * x ^ 3 := by
  have e : P.F x - P.b * x = ∫ t in (0:ℝ)..x, (P.F1 t - P.b) := by
    rw [intervalIntegral.integral_sub (P.F1_cont.intervalIntegrable _ _) (by simp), ← P.F_eq_int hx]
    simp [mul_comm]
  rw [e]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (f := fun t => P.F1 t - P.b) (C := C ^ 2 * x ^ 2)
    (fun t ht => by
      rw [uIoc_of_le hx] at ht
      refine (P.F1_sub_le ht.1.le).trans ?_
      have := pow_le_pow_left₀ ht.1.le ht.2 2
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _))
  rw [sub_zero, abs_of_nonneg hx, Real.norm_eq_abs] at this
  refine this.trans (le_of_eq (by ring))

end Prof

end

end Tearing
