import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Tearing.Util

/-! # Truncated Laplace transforms `∫₀¹ g(u) e^{-uY} du` -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

/-- `∫₀¹ g(u) e^{-uY} du` -/
def Lap (g : ℝ → ℝ) (Y : ℝ) : ℝ := ∫ u in Ioo (0:ℝ) 1, g u * Real.exp (-(u * Y))

theorem integrable_mul_exp {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) (Y : ℝ) :
    IntegrableOn (fun u => g u * Real.exp (-(u * Y))) (Ioo 0 1) := by
  refine Integrable.mul_bdd (c := Real.exp |Y|) hg (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  have : |u * Y| ≤ |Y| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [hu.1], hu.2.le⟩)
  exact (neg_le_abs _).trans this

theorem integrable_id_mul {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) :
    IntegrableOn (fun u => u * g u) (Ioo 0 1) := by
  refine Integrable.bdd_mul (c := 1) hg (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith [hu.1], hu.2.le⟩

theorem Lap_hasDerivAt {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) (Y : ℝ) :
    HasDerivAt (Lap g) (-Lap (fun u => u * g u) Y) Y := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (0:ℝ) 1)) (F := fun Y u => g u * Real.exp (-(u * Y)))
    (F' := fun Y u => -(u * g u * Real.exp (-(u * Y)))) (x₀ := Y) (s := Metric.ball Y 1)
    (bound := fun u => ‖g u‖ * Real.exp (|Y| + 1)) (Metric.ball_mem_nhds Y one_pos)
    (Eventually.of_forall fun y => (integrable_mul_exp hg y).aestronglyMeasurable)
    (integrable_mul_exp hg Y)
    (integrable_mul_exp (integrable_id_mul hg) Y).neg.aestronglyMeasurable
    ?_ (hg.norm.mul_const _) ?_
  · have e : -Lap (fun u => u * g u) Y =
        ∫ u in Ioo (0:ℝ) 1, -(u * g u * Real.exp (-(u * Y))) := by
      rw [integral_neg]; rfl
    rw [e]; exact h.2
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu y hy => ?_)
    rw [norm_neg, norm_mul, norm_mul]
    have h1 : ‖u‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith [hu.1], hu.2.le⟩
    have h2 : ‖Real.exp (-(u * y))‖ ≤ Real.exp (|Y| + 1) := by
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
      have h3 : |y| ≤ |Y| + 1 := by
        have := abs_sub_abs_le_abs_sub y Y
        rw [Metric.mem_ball, Real.dist_eq] at hy; linarith
      have h4 : |u * y| ≤ |y| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1
      exact (neg_le_abs _).trans (h4.trans h3)
    calc ‖u‖ * ‖g u‖ * ‖Real.exp (-(u * y))‖ ≤ 1 * ‖g u‖ * Real.exp (|Y| + 1) := by gcongr
      _ = _ := by ring
  · refine Eventually.of_forall fun u y _ => ?_
    have := hd_negmul u y
    refine ((this.exp).const_mul (g u)).congr_deriv ?_
    ring

/-- Integration by parts: `Y ∫ G e^{-uY} = G(0) - G(1)e^{-Y} + ∫ G' e^{-uY}`. -/
theorem Lap_ibp {G G' : ℝ → ℝ} (hc : ContinuousOn G (Icc 0 1))
    (hd : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt G (G' u) u) (hG' : IntegrableOn G' (Ioo 0 1)) (Y : ℝ) :
    Y * Lap G Y = G 0 - G 1 * Real.exp (-Y) + Lap G' Y := by
  have hGi : IntegrableOn G (Ioo 0 1) := (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have ii : IntegrableOn (fun u => G' u * Real.exp (-(u * Y)) - Y * (G u * Real.exp (-(u * Y))))
      (Ioo 0 1) := (integrable_mul_exp hG' Y).sub ((integrable_mul_exp hGi Y).const_mul Y)
  have key : ∫ u in (0:ℝ)..1, (G' u * Real.exp (-(u * Y)) - Y * (G u * Real.exp (-(u * Y)))) =
      G 1 * Real.exp (-(1 * Y)) - G 0 * Real.exp (-(0 * Y)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (f := fun u => G u * Real.exp (-(u * Y)))
    · exact hc.mul (by fun_prop)
    · intro u hu
      have h1 := hd_negmul' Y u
      refine ((hd u hu).mul h1.exp).congr_deriv ?_
      ring
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]; exact ii
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_sub (integrable_mul_exp hG' Y) ((integrable_mul_exp hGi Y).const_mul Y),
    integral_const_mul] at key
  simp only [one_mul, zero_mul, neg_zero, Real.exp_zero, mul_one] at key
  unfold Lap
  linarith

theorem integral_exp_neg_mul_sq {u : ℝ} (hu : 0 < u) :
    ∫ r in Ioi (0:ℝ), Real.exp (-(u * r ^ 2)) = √Real.pi / 2 * u ^ (-(1/2) : ℝ) := by
  have := integral_gaussian_Ioi u
  simp only [neg_mul] at this
  rw [this, Real.sqrt_div Real.pi_pos.le, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
  ring

/-- Fubini for `∫₀^∞ (∫₀¹ g(u) e^{-u r²} du) dr`. -/
theorem integral_Lap_sq {g : ℝ → ℝ} (hg : IntegrableOn (fun u => g u * u ^ (-(1/2) : ℝ)) (Ioo 0 1)) :
    IntegrableOn (fun r => Lap g (r ^ 2)) (Ioi 0) ∧
    ∫ r in Ioi (0:ℝ), Lap g (r ^ 2) =
      √Real.pi / 2 * ∫ u in Ioo (0:ℝ) 1, g u * u ^ (-(1/2) : ℝ) := by
  have hgm : AEStronglyMeasurable g (volume.restrict (Ioo (0:ℝ) 1)) := by
    have h1 : AEStronglyMeasurable (fun u : ℝ => u ^ ((1/2) : ℝ)) (volume.restrict (Ioo (0:ℝ) 1)) := by
      fun_prop
    refine (hg.aestronglyMeasurable.mul h1).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← Real.rpow_add hu.1]; norm_num
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * Real.exp (-(p.1 * p.2 ^ 2)))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    refine (hgm.comp_fst).mul ?_
    fun_prop
  have hi : Integrable (fun p : ℝ × ℝ => g p.1 * Real.exp (-(p.1 * p.2 ^ 2)))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    rw [integrable_prod_iff hm]
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
      have := (integrable_exp_neg_mul_sq hu.1).integrableOn (s := Ioi 0)
      simp only [neg_mul] at this
      exact this.const_mul (g u)
    · refine (hg.norm.const_mul (√Real.pi / 2)).congr ?_
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
      simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
      rw [integral_const_mul, integral_exp_neg_mul_sq hu.1,
        abs_of_nonneg (Real.rpow_nonneg hu.1.le _)]
      ring
  constructor
  · exact hi.integral_prod_right
  · have := integral_integral_swap (f := fun (u r : ℝ) => g u * Real.exp (-(u * r ^ 2))) hi
    unfold Lap
    rw [← this, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    simp only
    rw [integral_const_mul, integral_exp_neg_mul_sq hu.1]
    ring

/-- crude decay bound -/
theorem Lap_abs_le {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) {Y : ℝ} (hY : 0 ≤ Y) :
    |Lap g Y| ≤ ∫ u in Ioo (0:ℝ) 1, |g u| := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hg.norm
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
  simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith [hu.1]))

theorem Lap_mul_id_abs_le {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) {Y : ℝ} (hY : 0 ≤ Y) :
    Y * |Lap (fun u => u * g u) Y| ≤ ∫ u in Ioo (0:ℝ) 1, |g u| := by
  have e : Y * |Lap (fun u => u * g u) Y| = |∫ u in Ioo (0:ℝ) 1,
      g u * (u * Y * Real.exp (-(u * Y)))| := by
    rw [← abs_of_nonneg hY, ← abs_mul, abs_of_nonneg hY]
    unfold Lap
    rw [← integral_const_mul]
    congr 2; ext u; ring
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hg.norm
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
  have h0 : 0 ≤ u * Y := mul_nonneg hu.1.le hY
  simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_of_nonneg hu.1.le, abs_of_nonneg hY, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (u * Y)]

theorem Lap_one {Y : ℝ} : Y * Lap (fun _ => 1) Y = 1 - Real.exp (-Y) := by
  have := Lap_ibp (G := fun _ => 1) (G' := fun _ => 0) continuousOn_const
    (fun u _ => hasDerivAt_const u 1) integrableOn_zero Y
  rw [this]; simp [Lap]

theorem Lap_id {Y : ℝ} : Y ^ 2 * Lap (fun u => u) Y = 1 - Real.exp (-Y) - Y * Real.exp (-Y) := by
  have := Lap_ibp (G := fun u => u) (G' := fun _ => 1) continuousOn_id
    (fun u _ => hasDerivAt_id u) (integrableOn_const (by simp)) Y
  have h2 := Lap_one (Y := Y)
  calc Y ^ 2 * Lap (fun u => u) Y = Y * (Y * Lap (fun u => u) Y) := by ring
    _ = Y * Lap (fun _ => 1) Y - Y * Real.exp (-Y) := by rw [this]; ring
    _ = _ := by rw [h2]

theorem mul_exp_neg_le_one (t : ℝ) : t * Real.exp (-t) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp t]

theorem sq_mul_exp_neg_le_one {t : ℝ} (ht : 0 ≤ t) : t ^ 2 * Real.exp (-t) ≤ 1 := by
  have h := mul_exp_neg_le_one (t / 2)
  have h0 : 0 ≤ t / 2 * Real.exp (-(t / 2)) := by positivity
  have e : t ^ 2 * Real.exp (-t) = 4 * (t / 2 * Real.exp (-(t / 2))) ^ 2 := by
    rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
  -- `t/2 e^{-t/2} ≤ 1/2`
  have h' : t / 2 * Real.exp (-(t / 2)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := Real.add_one_le_exp (t / 2 - 1)
    have e1 : Real.exp (t / 2) = Real.exp (t / 2 - 1) * Real.exp 1 := by
      rw [← Real.exp_add]; ring_nf
    rw [e1]
    have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have h3 : t / 2 ≤ Real.exp (t / 2 - 1) := by linarith
    nlinarith [Real.exp_pos (t / 2 - 1)]
  rw [e]; nlinarith

theorem pow_mul_exp_neg_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : t ^ n * Real.exp (-t) ≤ n.factorial := by
  have h := Real.pow_div_factorial_le_exp t ht n
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ (by positivity)] at h
  linarith

theorem Lap_pow_le (n : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    Y ^ (n + 1) * Lap (fun u => u ^ n) Y ≤ n.factorial := by
  induction n with
  | zero =>
    have := Lap_one (Y := Y)
    simp only [pow_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one]
    rw [this]; linarith [Real.exp_pos (-Y)]
  | succ n ih =>
    have := Lap_ibp (G := fun u => u ^ (n + 1)) (G' := fun u => ((n + 1 : ℕ) : ℝ) * u ^ n)
      (by fun_prop) (fun u _ => by simpa using hasDerivAt_pow (n + 1) u)
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self) Y
    have e : Lap (fun u => ((n + 1 : ℕ) : ℝ) * u ^ n) Y = ((n + 1 : ℕ) : ℝ) * Lap (fun u => u ^ n) Y := by
      unfold Lap; rw [← integral_const_mul]; congr 1; ext u; ring
    rw [e] at this
    have h0 : 0 ≤ Y ^ (n + 1) * Real.exp (-Y) := by positivity
    calc Y ^ (n + 1 + 1) * Lap (fun u => u ^ (n + 1)) Y
        = Y ^ (n + 1) * (Y * Lap (fun u => u ^ (n + 1)) Y) := by ring
      _ = ((n + 1 : ℕ) : ℝ) * (Y ^ (n + 1) * Lap (fun u => u ^ n) Y) -
          Y ^ (n + 1) * Real.exp (-Y) := by rw [this]; simp; ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * n.factorial := by
          have := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) (n + 1))
          linarith
      _ = _ := by rw [Nat.factorial_succ]; push_cast; ring

/-- `Y^{n+1} |∫ uⁿ g e^{-uY}|` is bounded if `g` is integrable and bounded near `0`. -/
theorem Lap_decay {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ u ∈ Ioo (0:ℝ) (1/2), |g u| ≤ A) (n : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    Y ^ (n + 1) * |Lap (fun u => u ^ n * g u) Y| ≤
      n.factorial * A + 2 * (n + 1).factorial * ∫ u in Ioo (0:ℝ) 1, |g u| := by
  have i1 : IntegrableOn (fun u => A * (Y ^ (n + 1) * (u ^ n * Real.exp (-(u * Y))))) (Ioo 0 1) :=
    ((integrable_mul_exp (g := fun u => u ^ n)
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self) Y).const_mul _).const_mul A
  have i2 : IntegrableOn (fun u => 2 * ((n + 1).factorial : ℝ) * |g u|) (Ioo 0 1) := hg.norm.const_mul _
  have e : Y ^ (n + 1) * |Lap (fun u => u ^ n * g u) Y| =
      ‖∫ u in Ioo (0:ℝ) 1, Y ^ (n + 1) * (u ^ n * g u * Real.exp (-(u * Y)))‖ := by
    rw [integral_const_mul, norm_mul, Real.norm_of_nonneg (by positivity)]; rfl
  rw [e]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ u in Ioo (0:ℝ) 1, ‖Y ^ (n + 1) * (u ^ n * g u * Real.exp (-(u * Y)))‖
      ≤ ∫ u in Ioo (0:ℝ) 1, (A * (Y ^ (n + 1) * (u ^ n * Real.exp (-(u * Y)))) +
          2 * ((n + 1).factorial : ℝ) * |g u|) := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (i1.add i2)
        refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
        simp only [norm_mul, norm_pow, Real.norm_eq_abs, Real.abs_exp, abs_of_nonneg hY,
          abs_of_nonneg hu.1.le, Pi.add_apply]
        have hu0 := hu.1
        have h0 : 0 ≤ Y ^ (n + 1) * (u ^ n * Real.exp (-(u * Y))) := by positivity
        have e2 : Y ^ (n + 1) * (u ^ n * |g u| * Real.exp (-(u * Y))) =
          |g u| * (Y ^ (n + 1) * (u ^ n * Real.exp (-(u * Y)))) := by ring
        rw [e2]
        have hf : (0:ℝ) < (n + 1).factorial := by positivity
        rcases lt_or_ge u (1/2) with h | h
        · have := hA u ⟨hu.1, h⟩
          have : |g u| * (Y ^ (n + 1) * (u ^ n * Real.exp (-(u * Y)))) ≤
            A * (Y ^ (n + 1) * (u ^ n * Real.exp (-(u * Y)))) := by gcongr
          have : 0 ≤ 2 * ((n + 1).factorial : ℝ) * |g u| := by positivity
          linarith
        · have h1 := pow_mul_exp_neg_le (mul_nonneg hu.1.le hY) (n + 1)
          have h2 : Y ^ (n + 1) * (u ^ n * Real.exp (-(u * Y))) ≤ 2 * ((n + 1).factorial : ℝ) := by
            have : u * (Y ^ (n + 1) * (u ^ n * Real.exp (-(u * Y)))) ≤ (n + 1).factorial := by
              calc _ = (u * Y) ^ (n + 1) * Real.exp (-(u * Y)) := by ring
                _ ≤ _ := h1
            nlinarith
          have : |g u| * (Y ^ (n + 1) * (u ^ n * Real.exp (-(u * Y)))) ≤
            |g u| * (2 * ((n + 1).factorial : ℝ)) := by gcongr
          have := mul_nonneg hA0 h0
          linarith
    _ = A * (Y ^ (n + 1) * Lap (fun u => u ^ n) Y) +
        2 * ((n + 1).factorial : ℝ) * ∫ u in Ioo (0:ℝ) 1, |g u| := by
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]; rfl
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (Lap_pow_le n hY) hA0
        linarith

theorem Lap_decay0 {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ u ∈ Ioo (0:ℝ) (1/2), |g u| ≤ A) {Y : ℝ} (hY : 0 ≤ Y) :
    Y * |Lap g Y| ≤ A + 2 * ∫ u in Ioo (0:ℝ) 1, |g u| := by
  simpa using Lap_decay hg hA0 hA 0 hY

theorem Lap_decay1 {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ u ∈ Ioo (0:ℝ) (1/2), |g u| ≤ A) {Y : ℝ} (hY : 0 ≤ Y) :
    Y ^ 2 * |Lap (fun u => u * g u) Y| ≤ A + 4 * ∫ u in Ioo (0:ℝ) 1, |g u| := by
  have := Lap_decay hg hA0 hA 1 hY
  norm_num [Nat.factorial] at this
  linarith

theorem Lap_congr {g h : ℝ → ℝ} (e : ∀ u ∈ Ioo (0:ℝ) 1, g u = h u) (Y : ℝ) : Lap g Y = Lap h Y := by
  unfold Lap
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu; simp only; rw [e u hu]

theorem Lap_add {g h : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) (hh : IntegrableOn h (Ioo 0 1))
    (Y : ℝ) : Lap (fun u => g u + h u) Y = Lap g Y + Lap h Y := by
  unfold Lap
  rw [← integral_add (integrable_mul_exp hg Y) (integrable_mul_exp hh Y)]
  congr 1; ext u; ring

theorem Lap_smul (c : ℝ) (g : ℝ → ℝ) (Y : ℝ) : Lap (fun u => c * g u) Y = c * Lap g Y := by
  unfold Lap; rw [← integral_const_mul]; congr 1; ext u; ring

end

end Tearing
