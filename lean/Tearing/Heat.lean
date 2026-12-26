import Tearing.Prof
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The heat flow `e^{σ∂²}` on `ℝ` -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

/-- standard Gaussian density -/
def gw (z : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * z ^ 2)

theorem gw_pos (z : ℝ) : 0 < gw z := by unfold gw; positivity
theorem gw_cont : Continuous gw := by unfold gw; fun_prop
theorem gw_int : Integrable gw := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1 / 2)).const_mul _
theorem gw_one : ∫ z, gw z = 1 := by
  unfold gw
  rw [integral_const_mul, integral_gaussian, show Real.pi / (1 / 2) = 2 * Real.pi by ring, inv_mul_cancel₀]
  positivity
theorem gw_neg (z : ℝ) : gw (-z) = gw z := by unfold gw; rw [neg_sq]

theorem gw_exp (a : ℝ) : Integrable (fun z => gw z * Real.exp (a * |z|)) := by
  have h1 : Integrable (fun z : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (a ^ 2) * Real.exp (-(1 / 4) * z ^ 2)) := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1 / 4)).const_mul _
  refine h1.mono' ((gw_cont.mul (by fun_prop)).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (gw_pos z) (Real.exp_pos _))]
  unfold gw
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith [sq_nonneg (a - |z| / 2), sq_abs z]

theorem gw_poly (n : ℕ) : Integrable (fun z => gw z * |z| ^ n) := by
  refine ((gw_exp 1).const_mul (n.factorial : ℝ)).mono' ((gw_cont.mul (by fun_prop)).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gw_pos z).le (by positivity)), one_mul]
  have h1 := Real.pow_div_factorial_le_exp |z| (abs_nonneg z) n
  rw [div_le_iff₀ (by positivity)] at h1
  calc _ ≤ gw z * (Real.exp |z| * n.factorial) := mul_le_mul_of_nonneg_left h1 (gw_pos z).le
    _ = _ := by ring

theorem gw_bd {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x s : ℝ) : Integrable (fun z => gw z * f (x + s * z)) := by
  refine (gw_int.mul_const M).mono' ((gw_cont.mul (hf.comp (by fun_prop))).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos z)]; exact mul_le_mul_of_nonneg_left (hM _) (gw_pos z).le

/-- `(e^{σ∂²} f)(x)` for `σ ≥ 0` (Gaussian average with variance `2σ`) -/
def heat (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z, gw z * f (x + √(2 * σ) * z)

/-- the usual formula with the heat kernel -/
theorem heat_kernel {σ : ℝ} (hσ : 0 < σ) (f : ℝ → ℝ) (x : ℝ) :
    heat σ f x = ∫ y, (√(4 * Real.pi * σ))⁻¹ * Real.exp (-(x - y) ^ 2 / (4 * σ)) * f y := by
  have hs : 0 < √(2 * σ) := by positivity
  have h1 := Measure.integral_comp_mul_left (fun u => (√(4 * Real.pi * σ))⁻¹ * Real.exp (-u ^ 2 / (4 * σ)) * f (x + u)) (√(2 * σ))
  have h2 := integral_add_left_eq_self (μ := volume) (fun y => (√(4 * Real.pi * σ))⁻¹ * Real.exp (-(x - y) ^ 2 / (4 * σ)) * f y) x
  rw [← h2]
  have h3 : (fun y => (√(4 * Real.pi * σ))⁻¹ * Real.exp (-(x - (x + y)) ^ 2 / (4 * σ)) * f (x + y)) = fun u => (√(4 * Real.pi * σ))⁻¹ * Real.exp (-u ^ 2 / (4 * σ)) * f (x + u) := by
    funext y; congr 3; ring
  rw [h3]
  rw [abs_of_pos (by positivity), smul_eq_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ hs.ne', ← integral_const_mul] at h1
  rw [h1]; unfold heat
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  have e1 : √(4 * Real.pi * σ) = √(2 * Real.pi) * √(2 * σ) := by rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have e2 : -(√(2 * σ) * z) ^ 2 / (4 * σ) = -(1 / 2) * z ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
  rw [e1, e2]; unfold gw; field_simp

theorem heat_np {σ : ℝ} (hσ : σ ≤ 0) (f : ℝ → ℝ) (x : ℝ) : heat σ f x = f x := by
  unfold heat; rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
  simp only [zero_mul, add_zero]; rw [integral_mul_const, gw_one, one_mul]

theorem heat_cont {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) : Continuous (fun p : ℝ × ℝ => heat p.1 f p.2) := by
  unfold heat
  refine continuous_of_dominated (bound := fun z => gw z * M) (fun p => (gw_bd hf hM _ _).aestronglyMeasurable) (fun p => Eventually.of_forall fun z => ?_) (gw_int.mul_const M) (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos z)]; exact mul_le_mul_of_nonneg_left (hM _) (gw_pos z).le
  · exact continuous_const.mul (hf.comp (by fun_prop))

theorem heat_le {f : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) (σ x : ℝ) : |heat σ f x| ≤ M := by
  have := norm_integral_le_of_norm_le (f := fun z => gw z * f (x + √(2 * σ) * z)) (gw_int.mul_const M) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos z)]; exact mul_le_mul_of_nonneg_left (hM _) (gw_pos z).le)
  rwa [integral_mul_const, gw_one, one_mul] at this

theorem heat_dx {f f1 : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f1 x) x) (hf1 : Continuous f1) {M M1 : ℝ} (hM : ∀ x, |f x| ≤ M) (hM1 : ∀ x, |f1 x| ≤ M1) (σ x : ℝ) :
    HasDerivAt (heat σ f) (heat σ f1 x) x := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x z => gw z * f (x + √(2 * σ) * z)) (F' := fun x z => gw z * f1 (x + √(2 * σ) * z)) (bound := fun z => gw z * M1) (s := univ) univ_mem
    (Eventually.of_forall fun x => (gw_bd hf hM _ _).aestronglyMeasurable) (gw_bd hf hM _ _) (gw_bd hf1 hM1 _ _).aestronglyMeasurable (Eventually.of_forall fun z y _ => ?_) (gw_int.mul_const M1) (Eventually.of_forall fun z y _ => ?_)).2
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos z)]; exact mul_le_mul_of_nonneg_left (hM1 _) (gw_pos z).le
  · have := (hd (y + √(2 * σ) * z)).comp y ((hasDerivAt_id y).add_const (√(2 * σ) * z))
    rw [mul_one] at this; exact this.const_mul _

theorem heat_odd {f : ℝ → ℝ} (ho : ∀ x, f (-x) = -f x) (σ x : ℝ) : heat σ f (-x) = -heat σ f x := by
  unfold heat
  rw [← integral_neg, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only; rw [gw_neg, show -x + √(2 * σ) * -z = -(x + √(2 * σ) * z) by ring, ho]; ring

/-- constant for exponential decay -/
def Kh (c : ℝ) : ℝ := ∫ z, gw z * Real.exp (2 * c * |z|)
theorem Kh_pos (c : ℝ) : 0 < Kh c := by
  refine (integral_pos_iff_support_of_nonneg (fun z => (mul_pos (gw_pos z) (Real.exp_pos _)).le) (gw_exp _)).2 ?_
  have : Function.support (fun z => gw z * Real.exp (2 * c * |z|)) = univ := by
    ext z; simp [(gw_pos z).ne']
  rw [this]; simp

theorem heat_dec {f : ℝ → ℝ} {M c : ℝ} (hM0 : 0 ≤ M) (hc : 0 ≤ c) (hM : ∀ x, |f x| ≤ M * Real.exp (-(c * |x|))) {σ : ℝ} (hσ : σ ≤ 1) (x : ℝ) :
    |heat σ f x| ≤ M * Kh c * Real.exp (-(c * |x|)) := by
  have hs : √(2 * σ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have h1 := norm_integral_le_of_norm_le (f := fun z => gw z * f (x + √(2 * σ) * z)) ((gw_exp (2 * c)).const_mul (M * Real.exp (-(c * |x|)))) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos z)]
    have h2 := hM (x + √(2 * σ) * z)
    have h3 : Real.exp (-(c * |x + √(2 * σ) * z|)) ≤ Real.exp (-(c * |x|)) * Real.exp (2 * c * |z|) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have h4 : |x| ≤ |x + √(2 * σ) * z| + 2 * |z| := by
        have := abs_sub (x + √(2 * σ) * z) (√(2 * σ) * z)
        rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at this
        have := mul_le_mul_of_nonneg_right hs (abs_nonneg z); linarith
      nlinarith
    calc _ ≤ gw z * (M * (Real.exp (-(c * |x|)) * Real.exp (2 * c * |z|))) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hM0)) (gw_pos z).le
      _ = _ := by ring)
  rw [integral_const_mul] at h1
  refine h1.trans (le_of_eq ?_); unfold Kh; ring

/-- Gaussian integration by parts -/
theorem stein {g g1 : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g1 x) x) (hg1 : Continuous g1) {M M1 : ℝ} (hM : ∀ x, |g x| ≤ M) (hM1 : ∀ x, |g1 x| ≤ M1) (x s : ℝ) :
    ∫ z, gw z * (z * g (x + s * z)) = s * ∫ z, gw z * g1 (x + s * z) := by
  have hg : Continuous g := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have i1 : Integrable fun z => gw z * (z * g (x + s * z)) := by
    refine ((gw_poly 1).mul_const M).mono' ((gw_cont.mul (continuous_id.mul (hg.comp (by fun_prop)))).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gw_pos z), pow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _) (abs_nonneg z)) (gw_pos z).le
  have i2 := (gw_bd hg1 hM1 x s).const_mul s
  have i0 := gw_bd hg hM x s
  have h1 : ∀ z, HasDerivAt (fun z => gw z * g (x + s * z)) (s * (gw z * g1 (x + s * z)) - gw z * (z * g (x + s * z))) z := fun z => by
    have a1 : HasDerivAt gw (-z * gw z) z := by
      unfold gw
      have := (((hasDerivAt_id z).pow 2).const_mul (-(1 / 2 : ℝ))).exp.const_mul (√(2 * Real.pi))⁻¹
      refine this.congr_deriv ?_; simp; ring
    have a2 : HasDerivAt (fun z => g (x + s * z)) (g1 (x + s * z) * s) z := by
      have : HasDerivAt (fun z => g (x + s * z)) _ z := (hd (x + s * z)).comp z (((hasDerivAt_id z).const_mul s).const_add x)
      refine this.congr_deriv ?_; simp
    refine (a1.mul a2).congr_deriv ?_; ring
  have := integral_eq_zero_of_hasDerivAt_of_integrable h1 (i2.sub i1) i0
  rw [integral_sub i2 i1, integral_const_mul] at this
  linarith

/-- the heat equation -/
theorem heat_dσ {f f1 f2 : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f1 x) x) (hd1 : ∀ x, HasDerivAt f1 (f2 x) x) (hf2 : Continuous f2) {M M1 M2 : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hM1 : ∀ x, |f1 x| ≤ M1) (hM2 : ∀ x, |f2 x| ≤ M2) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (fun σ => heat σ f x) (heat σ f2 x) σ := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hf1 : Continuous f1 := continuous_iff_continuousAt.2 fun x => (hd1 x).continuousAt
  have h1 : ∀ s, HasDerivAt (fun s => ∫ z, gw z * f (x + s * z)) (∫ z, gw z * (z * f1 (x + s * z))) s := fun s => by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s z => gw z * f (x + s * z)) (F' := fun s z => gw z * (z * f1 (x + s * z))) (bound := fun z => gw z * |z| ^ 1 * M1) (s := univ) univ_mem
      (Eventually.of_forall fun s => (gw_bd hf hM _ _).aestronglyMeasurable) (gw_bd hf hM _ _) ((gw_cont.mul (continuous_id.mul (hf1.comp (by fun_prop)))).aestronglyMeasurable) (Eventually.of_forall fun z y _ => ?_) ((gw_poly 1).mul_const M1) (Eventually.of_forall fun z y _ => ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gw_pos z), pow_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM1 _) (abs_nonneg z)) (gw_pos z).le
    · have := (hd (x + y * z)).comp y (((hasDerivAt_id y).mul_const z).const_add x)
      refine (this.const_mul _).congr_deriv ?_; simp only [one_mul]; ring
  have h2 : HasDerivAt (fun σ : ℝ => √(2 * σ)) (√(2 * σ))⁻¹ σ := by
    have := ((hasDerivAt_id σ).const_mul 2).sqrt (by simp; linarith)
    refine this.congr_deriv ?_; simp; field_simp
  have h3 := (h1 (√(2 * σ))).comp σ h2
  refine h3.congr_deriv ?_
  have hs : 0 < √(2 * σ) := by positivity
  rw [stein hd1 hf2 hM1 hM2]; unfold heat; field_simp

section est
variable {f f1 f2 : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f1 x) x) (hd1 : ∀ x, HasDerivAt f1 (f2 x) x) (hf2 : Continuous f2) {M M1 M2 : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hM1 : ∀ x, |f1 x| ≤ M1) (hM2 : ∀ x, |f2 x| ≤ M2)
include hd hd1 hf2 hM hM1 hM2

theorem heat_ftc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) : ∫ s in a..b, heat s f2 x = heat b f x - heat a f x := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => heat s f x) hab ((heat_cont hf hM).comp (by fun_prop : Continuous fun s : ℝ => (s, x))).continuousOn
    (fun s hs => heat_dσ hd hd1 hf2 hM hM1 hM2 (ha.trans_lt hs.1) x) (((heat_cont hf2 hM2).comp (by fun_prop : Continuous fun s : ℝ => (s, x))).intervalIntegrable _ _)

theorem heat_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) {E : ℝ} (hE : ∀ s ∈ Ioc a b, |heat s f2 x| ≤ E) : |heat b f x - heat a f x| ≤ E * (b - a) := by
  rw [← heat_ftc hd hd1 hf2 hM hM1 hM2 ha hab x]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := fun s => heat s f2 x) (C := E) fun s hs => by
    rw [uIoc_of_le hab] at hs; exact hE s hs
  rwa [abs_of_nonneg (by linarith : 0 ≤ b - a)] at this

theorem heat_taylor {a b r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) {E : ℝ} (hE : ∀ s ∈ Ioc a b, |heat s f2 x - heat r f2 x| ≤ E) :
    |heat b f x - heat a f x - (b - a) * heat r f2 x| ≤ E * (b - a) := by
  have h1 := heat_ftc hd hd1 hf2 hM hM1 hM2 ha hab x
  have h2 : (∫ s in a..b, (heat s f2 x - heat r f2 x)) = heat b f x - heat a f x - (b - a) * heat r f2 x := by
    refine (intervalIntegral.integral_sub (((heat_cont hf2 hM2).comp (by fun_prop : Continuous fun s : ℝ => (s, x))).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; exact congrArg (fun y => y - _) h1
  rw [← h2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := fun s => heat s f2 x - heat r f2 x) (C := E) fun s hs => by
    rw [uIoc_of_le hab] at hs; exact hE s hs
  rwa [abs_of_nonneg (by linarith : 0 ≤ b - a)] at this

end est

/-- uniform continuity in `σ` -/
theorem heat_unif {f : ℝ → ℝ} (hf : UniformContinuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b, |√(2 * a) - √(2 * b)| ≤ δ → ∀ x, |heat a f x - heat b f x| ≤ ε := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuous_iff.1 hf (ε / 2) (by linarith)
  set I := ∫ z, gw z * |z| ^ 1 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z => mul_nonneg (gw_pos z).le (by positivity)
  refine ⟨ε / 2 * d / (2 * M * I + 1), by positivity, fun a b hab x => ?_⟩
  have e : heat a f x - heat b f x = ∫ z, gw z * (f (x + √(2 * a) * z) - f (x + √(2 * b) * z)) := by
    unfold heat; rw [← integral_sub (gw_bd hf.continuous hM _ _) (gw_bd hf.continuous hM _ _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_); simp only; ring
  rw [e]
  set D := |√(2 * a) - √(2 * b)| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  have key : ∀ z, |f (x + √(2 * a) * z) - f (x + √(2 * b) * z)| ≤ ε / 2 + 2 * M * D / d * |z| ^ 1 := fun z => by
    have h0 : 0 ≤ 2 * M * D / d * |z| ^ 1 := by positivity
    by_cases hz : D * |z| < d
    · have := h (a := x + √(2 * a) * z) (b := x + √(2 * b) * z) (by rw [Real.dist_eq]; refine lt_of_eq_of_lt ?_ hz; rw [hD, ← abs_mul]; congr 1; ring)
      rw [Real.dist_eq] at this; linarith
    · have h1 : 1 ≤ D * |z| / d := (one_le_div hd).2 (not_lt.1 hz)
      have h2 := abs_sub (f (x + √(2 * a) * z)) (f (x + √(2 * b) * z))
      have h3 := hM (x + √(2 * a) * z); have h4 := hM (x + √(2 * b) * z)
      have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * M by positivity)
      have : 2 * M * D / d * |z| ^ 1 = 2 * M * (D * |z| / d) := by ring
      rw [this]; linarith
  have h1 := norm_integral_le_of_norm_le (f := fun z => gw z * (f (x + √(2 * a) * z) - f (x + √(2 * b) * z))) ((gw_int.const_mul (ε / 2)).add ((gw_poly 1).const_mul (2 * M * D / d))) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos z)]
    refine (mul_le_mul_of_nonneg_left (key z) (gw_pos z).le).trans (le_of_eq ?_); simp only [Pi.add_apply]; ring)
  have h2 : (∫ z, ((fun z : ℝ => ε / 2 * gw z) + (fun z : ℝ => 2 * M * D / d * (gw z * |z| ^ 1)) : ℝ → ℝ) z) = ε / 2 + 2 * M * D / d * I := by
    refine (integral_add (gw_int.const_mul (ε / 2)) ((gw_poly 1).const_mul (2 * M * D / d))).trans ?_
    rw [integral_const_mul, integral_const_mul, gw_one, mul_one]
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : 2 * M * D / d * I ≤ ε / 2 := by
    calc _ = 2 * M * I / d * D := by ring
      _ ≤ 2 * M * I / d * (ε / 2 * d / (2 * M * I + 1)) := by gcongr
      _ = ε / 2 * (2 * M * I / (2 * M * I + 1)) := by field_simp
      _ ≤ ε / 2 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := by ring
  linarith

end

end Tearing
