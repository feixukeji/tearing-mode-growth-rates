import Tearing.LayerC0
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The constant-flux layer with a complex width

`Vb β` solves `V'' = -β² x (1 - x V)`, `V(0)=0`; for real `β = ℓ⁻²` it is `v₀(x/ℓ)/ℓ`. -/

open MeasureTheory Set Filter Topology Complex

namespace Tearing

noncomputable section

/-- `∫₀¹ g(u) e^{-uY} du` for complex `Y` -/
def LapC (g : ℝ → ℝ) (Y : ℂ) : ℂ := ∫ u in Ioo (0:ℝ) 1, (g u : ℂ) * cexp (-(u * Y))

theorem norm_kernel (g : ℝ → ℝ) (Y : ℂ) (u : ℝ) :
    ‖(g u : ℂ) * cexp (-(u * Y))‖ = |g u| * Real.exp (-(u * Y.re)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  simp

theorem LapC_integrable {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) (Y : ℂ) :
    IntegrableOn (fun u : ℝ => (g u : ℂ) * cexp (-(u * Y))) (Ioo 0 1) := by
  refine Integrable.mono' (integrable_mul_exp hg.abs Y.re) ?_
    (Eventually.of_forall fun u => (norm_kernel g Y u).le)
  exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
    (by fun_prop)

theorem LapC_norm_le (g : ℝ → ℝ) (Y : ℂ) : ‖LapC g Y‖ ≤ Lap (fun u => |g u|) Y.re := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  unfold Lap; congr 1; ext u; exact norm_kernel g Y u

theorem LapC_hasDerivAt {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) (Y : ℂ) :
    HasDerivAt (LapC g) (-LapC (fun u => u * g u) Y) Y := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (0:ℝ) 1)) (F := fun (Y : ℂ) (u : ℝ) => (g u : ℂ) * cexp (-(u * Y)))
    (F' := fun (Y : ℂ) (u : ℝ) => -(((u * g u : ℝ) : ℂ) * cexp (-(u * Y)))) (x₀ := Y)
    (s := Metric.ball Y 1)
    (bound := fun u => |g u| * Real.exp (‖Y‖ + 1)) (Metric.ball_mem_nhds Y one_pos)
    (Eventually.of_forall fun y => (LapC_integrable hg y).aestronglyMeasurable)
    (LapC_integrable hg Y)
    (LapC_integrable (integrable_id_mul hg) Y).neg.aestronglyMeasurable
    ?_ (hg.abs.mul_const _) ?_
  · have e : -LapC (fun u => u * g u) Y =
        ∫ u in Ioo (0:ℝ) 1, -(((u * g u : ℝ) : ℂ) * cexp (-(u * Y))) := by
      rw [integral_neg]; rfl
    rw [e]; exact h.2
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu y hy => ?_)
    rw [norm_neg, norm_kernel (fun u => u * g u) y u, abs_mul, abs_of_pos hu.1]
    have h2 : Real.exp (-(u * y.re)) ≤ Real.exp (‖Y‖ + 1) := by
      rw [Real.exp_le_exp]
      have h3 : ‖y‖ ≤ ‖Y‖ + 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hy
        have := norm_sub_norm_le y Y; linarith
      have h4 : |u * y.re| ≤ ‖y‖ := by
        rw [abs_mul, abs_of_pos hu.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hu.2.le).trans (Complex.abs_re_le_norm y)
      exact (neg_le_abs _).trans (h4.trans h3)
    calc u * |g u| * Real.exp (-(u * y.re)) ≤ 1 * |g u| * Real.exp (‖Y‖ + 1) := by
          gcongr; exact hu.2.le
      _ = _ := by ring
  · refine Eventually.of_forall fun u y _ => ?_
    have h1 : HasDerivAt (fun y : ℂ => -((u:ℂ) * y)) (-(u:ℂ)) y :=
      (((hasDerivAt_id' y).const_mul (u:ℂ)).fun_neg).congr_deriv (by ring)
    refine ((h1.cexp).const_mul (g u : ℂ)).congr_deriv ?_
    push_cast; ring

/-- the basic identity for complex argument -/
theorem g0_identityC (Y : ℂ) :
    3 / 2 * LapC (fun u => u * g0 u) Y + Y * (LapC g0 Y - LapC (fun u => u * (u * g0 u)) Y) = 1 := by
  have h1 := integrable_id_mul g0_integrable
  have h2 := integrable_id_mul h1
  let G : ℝ → ℂ := fun u => (((1 - u ^ 2) ^ ((3/4) : ℝ) : ℝ) : ℂ) * cexp (-(u * Y))
  have hG : ContinuousOn G (Icc 0 1) := by
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_) (by fun_prop)
    apply ContinuousOn.rpow_const (by fun_prop)
    intro x _; right; norm_num
  have ii : IntegrableOn (fun u : ℝ => -(3/2 : ℂ) * (((u * g0 u : ℝ) : ℂ) * cexp (-(u * Y))) -
      Y * ((g0 u : ℂ) * cexp (-(u * Y)) - ((u * (u * g0 u) : ℝ) : ℂ) * cexp (-(u * Y)))) (Ioo 0 1) :=
    ((LapC_integrable h1 Y).const_mul _).sub (((LapC_integrable g0_integrable Y).sub
      (LapC_integrable h2 Y)).const_mul Y)
  have key : ∫ u in (0:ℝ)..1, (-(3/2 : ℂ) * (((u * g0 u : ℝ) : ℂ) * cexp (-(u * Y))) -
      Y * ((g0 u : ℂ) * cexp (-(u * Y)) - ((u * (u * g0 u) : ℝ) : ℂ) * cexp (-(u * Y)))) = G 1 - G 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG
    · intro u hu
      have h3 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have e1 : HasDerivAt (fun u : ℝ => (1 - u ^ 2) ^ ((3/4) : ℝ)) (-(3/2) * (u * g0 u)) u := by
        refine ((hd_one_sub_sq u).rpow_const (p := 3/4) (Or.inl h3.ne')).congr_deriv ?_
        unfold g0; norm_num; ring
      have e2 : HasDerivAt (fun u : ℝ => cexp (-(u * Y))) (cexp (-(u * Y)) * (-Y)) u := by
        have : HasDerivAt (fun u : ℝ => -((u:ℂ) * Y)) (-Y) u :=
          ((((hasDerivAt_id' u).ofReal_comp).mul_const Y).fun_neg).congr_deriv (by simp)
        exact this.cexp
      refine (e1.ofReal_comp.mul e2).congr_deriv ?_
      have : (1 - u ^ 2) ^ ((3/4) : ℝ) = (1 - u ^ 2) * g0 u := by
        unfold g0; nth_rewrite 2 [← Real.rpow_one (1 - u ^ 2)]
        rw [← Real.rpow_add h3]; norm_num
      rw [this]; push_cast; ring
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]; exact ii
  have i3 : IntegrableOn (fun u : ℝ => Y * ((g0 u : ℂ) * cexp (-(u * Y)) -
      ((u * (u * g0 u) : ℝ) : ℂ) * cexp (-(u * Y)))) (Ioo 0 1) :=
    ((LapC_integrable g0_integrable Y).sub (LapC_integrable h2 Y)).const_mul Y
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_sub ((LapC_integrable h1 Y).const_mul _) i3, integral_const_mul, integral_const_mul,
    integral_sub (LapC_integrable g0_integrable Y) (LapC_integrable h2 Y)] at key
  have g1 : G 1 = 0 := by simp [G]
  have g2 : G 0 = 1 := by simp [G]
  rw [g1, g2] at key
  unfold LapC
  linear_combination -key

/-- the layer displacement -/
def Vb (β : ℂ) (x : ℝ) : ℂ := β * x / 2 * LapC g0 (β * x ^ 2 / 2)
/-- its derivative -/
def Vb' (β : ℂ) (x : ℝ) : ℂ :=
  β / 2 * LapC g0 (β * x ^ 2 / 2) - β ^ 2 * x ^ 2 / 2 * LapC (fun u => u * g0 u) (β * x ^ 2 / 2)
/-- the layer slip `q = 1 - x V` -/
def qb (β : ℂ) (x : ℝ) : ℂ := 1 - x * Vb β x

theorem hd_bsq (β : ℂ) (x : ℝ) : HasDerivAt (fun x : ℝ => β * (x:ℂ) ^ 2 / 2) (β * x) x := by
  have h : HasDerivAt (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) ((2 * x : ℝ) : ℂ) x := (hd_sq x).ofReal_comp
  have := (h.const_mul β).div_const 2
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · push_cast; ring
  · push_cast; ring

theorem LapC_comp {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) (β : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => LapC g (β * x ^ 2 / 2))
      (-LapC (fun u => u * g u) (β * x ^ 2 / 2) * (β * x)) x :=
  HasDerivAt.comp (h₂ := LapC g) (h := fun x : ℝ => β * (x:ℂ) ^ 2 / 2) x
    (LapC_hasDerivAt hg (β * x ^ 2 / 2)) (hd_bsq β x)

theorem Vb_hasDerivAt (β : ℂ) (x : ℝ) : HasDerivAt (Vb β) (Vb' β x) x := by
  have h1 : HasDerivAt (fun x : ℝ => β * (x:ℂ) / 2) (β / 2) x :=
    ((((hasDerivAt_id' x).ofReal_comp).const_mul β).div_const 2).congr_deriv (by simp)
  refine (h1.mul (LapC_comp g0_integrable β x)).congr_deriv ?_
  unfold Vb'; ring

theorem Vb'_hasDerivAt (β : ℂ) (x : ℝ) : HasDerivAt (Vb' β) (-(β ^ 2 * x * qb β x)) x := by
  have h1 := integrable_id_mul g0_integrable
  have h2 : HasDerivAt (fun x : ℝ => β ^ 2 * (x:ℂ) ^ 2 / 2) (β ^ 2 * x) x := by
    have := hd_bsq (β ^ 2) x; exact this
  refine (((LapC_comp g0_integrable β x).const_mul (β/2)).fun_sub
    (h2.fun_mul (LapC_comp h1 β x))).congr_deriv ?_
  have key := g0_identityC (β * x ^ 2 / 2)
  simp only [qb, Vb]
  linear_combination (-β ^ 2 * x) * key

theorem Vb_zero (β : ℂ) : Vb β 0 = 0 := by simp [Vb]

theorem qb_eq (β : ℂ) (x : ℝ) : qb β x = 3 / 2 * LapC (fun u => u * g0 u) (β * x ^ 2 / 2) -
    β * x ^ 2 / 2 * LapC (fun u => u * (u * g0 u)) (β * x ^ 2 / 2) := by
  have key := g0_identityC (β * x ^ 2 / 2)
  simp only [qb, Vb]; linear_combination -key

theorem Vb_continuous (β : ℂ) : Continuous (Vb β) :=
  continuous_iff_continuousAt.2 fun x => (Vb_hasDerivAt β x).continuousAt
theorem Vb'_continuous (β : ℂ) : Continuous (Vb' β) :=
  continuous_iff_continuousAt.2 fun x => (Vb'_hasDerivAt β x).continuousAt
theorem qb_continuous (β : ℂ) : Continuous (qb β) :=
  continuous_const.sub (Complex.continuous_ofReal.mul (Vb_continuous β))

/-- absolute layer constant -/
def KL : ℝ := 10000 * (1 + m0)

theorem KL_pos : 0 < KL := by have := m0_nonneg; unfold KL; positivity

/-- the sector of admissible `β` -/
structure Sec (β : ℂ) : Prop where
  re_pos : 0 < β.re
  le : ‖β‖ ≤ 2 * β.re

theorem Sec.norm_pos {β : ℂ} (h : Sec β) : 0 < ‖β‖ :=
  norm_pos_iff.2 fun h0 => by have := h.re_pos; simp [h0] at this

theorem lap_abs_pow (n : ℕ) (Y : ℝ) (g : ℝ → ℝ) (e : ∀ u ∈ Ioo (0:ℝ) 1, g u = u ^ n * g0 u) :
    Lap (fun u => |g u|) Y = |Lap (fun u => u ^ n * g0 u) Y| := by
  have h : ∀ u ∈ Ioo (0:ℝ) 1, |g u| = u ^ n * g0 u := fun u hu => by
    rw [e u hu, abs_of_nonneg (mul_nonneg (pow_nonneg hu.1.le _) (g0_nonneg hu))]
  rw [Lap_congr h, abs_of_nonneg]
  exact setIntegral_nonneg measurableSet_Ioo fun u hu =>
    mul_nonneg (mul_nonneg (pow_nonneg hu.1.le _) (g0_nonneg hu)) (Real.exp_pos _).le

/-- decay of the three Laplace integrals -/
theorem LapC_bounds {Y : ℂ} (hY : 0 ≤ Y.re) :
    ‖LapC g0 Y‖ ≤ m0 ∧ Y.re * ‖LapC g0 Y‖ ≤ 2 + 2 * m0 ∧
    ‖LapC (fun u => u * g0 u) Y‖ ≤ m0 ∧ Y.re ^ 2 * ‖LapC (fun u => u * g0 u) Y‖ ≤ 2 + 4 * m0 ∧
    ‖LapC (fun u => u * (u * g0 u)) Y‖ ≤ m0 ∧
    Y.re ^ 3 * ‖LapC (fun u => u * (u * g0 u)) Y‖ ≤ 4 + 12 * m0 := by
  have i0 := g0_integrable
  have i1 := integrable_id_mul i0
  have i2 := integrable_id_mul i1
  have hg0 : ∀ u ∈ Ioo (0:ℝ) 1, g0 u = u ^ 0 * g0 u := fun u _ => by simp
  have hg1 : ∀ u ∈ Ioo (0:ℝ) 1, u * g0 u = u ^ 1 * g0 u := fun u _ => by simp
  have hg2 : ∀ u ∈ Ioo (0:ℝ) 1, u * (u * g0 u) = u ^ 2 * g0 u := fun u _ => by ring
  have n0 := LapC_norm_le g0 Y
  have n1 := LapC_norm_le (fun u => u * g0 u) Y
  have n2 := LapC_norm_le (fun u => u * (u * g0 u)) Y
  rw [lap_abs_pow 0 _ g0 hg0] at n0
  rw [lap_abs_pow 1 _ _ hg1] at n1
  rw [lap_abs_pow 2 _ _ hg2] at n2
  have d0 := Lap_decay i0 (by norm_num : (0:ℝ) ≤ 2) (fun u hu => g0_le hu) 0 hY
  have d1 := Lap_decay i0 (by norm_num : (0:ℝ) ≤ 2) (fun u hu => g0_le hu) 1 hY
  have d2 := Lap_decay i0 (by norm_num : (0:ℝ) ≤ 2) (fun u hu => g0_le hu) 2 hY
  have b1 : ∫ u in Ioo (0:ℝ) 1, |u * g0 u| ≤ m0 := m0_ug0
  have b2 : ∫ u in Ioo (0:ℝ) 1, |u * (u * g0 u)| ≤ m0 := by
    refine le_trans ?_ b1
    refine setIntegral_mono_on i2.abs i1.abs measurableSet_Ioo fun u hu => ?_
    rw [abs_mul u (u * g0 u), abs_of_pos hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2.le
  have c0 := Lap_abs_le i0 hY
  have c1 := Lap_abs_le i1 hY
  have c2 := Lap_abs_le i2 hY
  rw [Lap_congr hg0] at c0
  rw [Lap_congr hg1] at c1
  rw [Lap_congr hg2] at c2
  norm_num [Nat.factorial] at d0 d1 d2
  have hm : m0 = ∫ u in Ioo (0:ℝ) 1, |g0 u| := rfl
  rw [← hm] at c0 d0 d1 d2
  refine ⟨n0.trans c0, ?_, n1.trans (c1.trans b1), ?_, n2.trans (c2.trans b2), ?_⟩
  · refine (mul_le_mul_of_nonneg_left n0 hY).trans ?_
    norm_num; linarith
  · refine (mul_le_mul_of_nonneg_left n1 (by positivity)).trans ?_
    norm_num; linarith
  · refine (mul_le_mul_of_nonneg_left n2 (by positivity)).trans ?_
    linarith

theorem bound_aux {t y a K0 K1 : ℝ} (n : ℕ) (hn : n ≤ 3) (ht : 0 ≤ t) (hy : t ≤ 4 * y) (ha : 0 ≤ a)
    (h0 : a ≤ K0) (h1 : y ^ n * a ≤ K1) : (1 + t) ^ n * a ≤ 8 * K0 + 8 * 4 ^ n * K1 := by
  have hy0 : 0 ≤ y := by linarith
  have hK1 : 0 ≤ K1 := le_trans (by positivity) h1
  have h2 : (1 + t) ^ n ≤ 8 + 8 * t ^ n := by
    rcases le_total t 1 with h | h
    · calc (1 + t) ^ n ≤ 2 ^ n := by gcongr; linarith
        _ ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hn
        _ ≤ _ := by have := pow_nonneg ht n; linarith
    · calc (1 + t) ^ n ≤ (2 * t) ^ n := by gcongr; linarith
        _ = 2 ^ n * t ^ n := by rw [mul_pow]
        _ ≤ 2 ^ 3 * t ^ n := by gcongr; norm_num
        _ ≤ _ := by linarith
  have h3 : t ^ n ≤ 4 ^ n * y ^ n := by rw [← mul_pow]; gcongr
  calc (1 + t) ^ n * a ≤ (8 + 8 * (4 ^ n * y ^ n)) * a := by gcongr; linarith
    _ = 8 * a + 8 * 4 ^ n * (y ^ n * a) := by ring
    _ ≤ _ := by gcongr

/-- decay of the layer functions, uniformly in the sector -/
theorem layer_bounds {β : ℂ} (h : Sec β) (x : ℝ) :
    (1 + ‖β‖ * x ^ 2) ^ 2 * ‖qb β x‖ ≤ KL ∧ (1 + ‖β‖ * x ^ 2) * ‖Vb' β x‖ ≤ KL * ‖β‖ ∧
    ‖Vb β x‖ ≤ KL * ‖β‖ * |x| ∧ |x| * ‖Vb β x‖ ≤ KL := by
  set Y : ℂ := β * x ^ 2 / 2 with hYd
  set t := ‖β‖ * x ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have hYre : Y.re = β.re * x ^ 2 / 2 := by
    have : Y = ((x ^ 2 / 2 : ℝ) : ℂ) * β := by rw [hYd]; push_cast; ring
    rw [this, Complex.re_ofReal_mul]; ring
  have hYn : ‖Y‖ = t / 2 := by
    have : Y = ((x ^ 2 / 2 : ℝ) : ℂ) * β := by rw [hYd]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
  have hy : t ≤ 4 * Y.re := by
    rw [hYre, ht]; have := mul_le_mul_of_nonneg_right h.le (sq_nonneg x); linarith
  have hY0 : 0 ≤ Y.re := by linarith
  have hm := m0_nonneg
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := LapC_bounds hY0
  have A := bound_aux 1 (by norm_num) ht0 hy (norm_nonneg _) a0 (by simpa using a1)
  have B := bound_aux 2 (by norm_num) ht0 hy (norm_nonneg _) b0 b1
  have D := bound_aux 3 (by norm_num) ht0 hy (norm_nonneg _) c0 c1
  norm_num at A B D
  have hβ := h.norm_pos
  have hKL : KL = 10000 + 10000 * m0 := by unfold KL; ring
  have hq : (1 + t) ^ 2 * ‖qb β x‖ ≤ KL := by
    rw [qb_eq]
    calc _ ≤ (1 + t) ^ 2 * (3 / 2 * ‖LapC (fun u => u * g0 u) Y‖ +
          t / 2 * ‖LapC (fun u => u * (u * g0 u)) Y‖) := by
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [← hYd, norm_mul, norm_mul, hYn]; norm_num
      _ ≤ 3 / 2 * ((1 + t) ^ 2 * ‖LapC (fun u => u * g0 u) Y‖) +
          1 / 2 * ((1 + t) ^ 3 * ‖LapC (fun u => u * (u * g0 u)) Y‖) := by
          have h1 : 0 ≤ (1 + t) ^ 2 * ‖LapC (fun u => u * (u * g0 u)) Y‖ := by positivity
          generalize ‖LapC (fun u => u * (u * g0 u)) Y‖ = p at h1 ⊢
          generalize ‖LapC (fun u => u * g0 u) Y‖ = p'
          linear_combination (1/2) * h1
      _ ≤ KL := by rw [hKL]; linarith
  refine ⟨hq, ?_, ?_, ?_⟩
  · have e : Vb' β x = β * (1 / 2 * LapC g0 Y - Y * LapC (fun u => u * g0 u) Y) := by
      unfold Vb'; rw [← hYd, hYd]; ring
    rw [e, norm_mul]
    calc _ ≤ ‖β‖ * ((1 + t) * (1 / 2 * ‖LapC g0 Y‖ + t / 2 * ‖LapC (fun u => u * g0 u) Y‖)) := by
          have : ‖1 / 2 * LapC g0 Y - Y * LapC (fun u => u * g0 u) Y‖ ≤
              1 / 2 * ‖LapC g0 Y‖ + t / 2 * ‖LapC (fun u => u * g0 u) Y‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_mul, hYn]; norm_num
          have h5 : 0 ≤ ‖β‖ * (1 + t) := by positivity
          have := mul_le_mul_of_nonneg_left this h5
          linarith
      _ ≤ ‖β‖ * (1 / 2 * ((1 + t) * ‖LapC g0 Y‖) +
          1 / 2 * ((1 + t) ^ 2 * ‖LapC (fun u => u * g0 u) Y‖)) := by
          have h6 : 0 ≤ (1 + t) * ‖LapC (fun u => u * g0 u) Y‖ := by positivity
          gcongr; nlinarith
      _ ≤ ‖β‖ * KL := by gcongr; rw [hKL]; linarith
      _ = _ := by ring
  · unfold Vb
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ‖LapC g0 Y‖ ≤ KL := a0.trans (by rw [hKL]; linarith)
    calc ‖β‖ * |x| / ‖(2:ℂ)‖ * ‖LapC g0 Y‖ ≤ ‖β‖ * |x| / 2 * KL := by
          rw [show ‖(2:ℂ)‖ = 2 by simp]; gcongr
      _ ≤ _ := by have := mul_nonneg (mul_nonneg KL_pos.le hβ.le) (abs_nonneg x); linarith
  · have e : (x:ℂ) * Vb β x = Y * LapC g0 Y := by unfold Vb; rw [← hYd, hYd]; ring
    have e2 : |x| * ‖Vb β x‖ = ‖Y * LapC g0 Y‖ := by
      rw [← e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [e2, norm_mul, hYn]
    have h7 : t * ‖LapC g0 Y‖ ≤ (1 + t) * ‖LapC g0 Y‖ := by
      have := norm_nonneg (LapC g0 Y); nlinarith
    rw [hKL]; linarith

theorem integrable_of_boundC {f : ℝ → ℂ} (hf : Continuous f) {a K : ℝ} (ha : 0 < a)
    (h : ∀ x, (1 + a * x ^ 2) * ‖f x‖ ≤ K) : Integrable f := by
  have h1 : Integrable (fun x : ℝ => K * (1 + (√a * x) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' (Real.sqrt_pos.2 ha).ne').const_mul K
  refine Integrable.mono' h1 hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_pow, Real.sq_sqrt ha.le]
  linarith [h x]

theorem qb_integrable {β : ℂ} (h : Sec β) : Integrable (qb β) := by
  refine integrable_of_boundC (qb_continuous β) h.norm_pos (K := KL) fun x => ?_
  refine le_trans ?_ (layer_bounds h x).1
  have : 1 ≤ 1 + ‖β‖ * x ^ 2 := by have := h.norm_pos; nlinarith [sq_nonneg x]
  gcongr; nlinarith

theorem gauss_half {β : ℂ} (h : 0 < β.re) {u : ℝ} (hu : 0 < u) :
    ∫ x in Ioi (0:ℝ), cexp (-(u * (β * x ^ 2 / 2))) =
      (√(2 * Real.pi) / 2 * u ^ (-(1/2) : ℝ) : ℝ) * β ^ (-(1/2) : ℂ) := by
  have h0 : 0 < ((u / 2 : ℝ) * β).re := by
    rw [Complex.re_ofReal_mul]; positivity
  have := integral_gaussian_complex_Ioi h0
  have e : ∀ x : ℝ, cexp (-(u * (β * x ^ 2 / 2))) = cexp (-((u / 2 : ℝ) * β) * (x:ℂ) ^ 2) := by
    intro x; congr 1; push_cast; ring
  simp_rw [e]
  rw [this]
  have hβ0 : β ≠ 0 := fun h' => by simp [h'] at h
  have harg : β.arg ≠ Real.pi := by
    intro h'; rw [Complex.arg_eq_pi_iff] at h'; linarith [h'.1]
  have e1 : (Real.pi : ℂ) / ((u / 2 : ℝ) * β) = ((2 * Real.pi / u : ℝ) : ℂ) * β⁻¹ := by
    have : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    push_cast; field_simp
  have e0 : (((2 * Real.pi / u : ℝ) : ℂ)).arg + (β⁻¹).arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (by positivity), zero_add]; exact Complex.arg_mem_Ioc _
  rw [e1, Complex.mul_cpow e0, Complex.inv_cpow _ _ harg,
    ← Complex.cpow_neg]
  have e2 : (((2 * Real.pi / u : ℝ) : ℂ)) ^ (1/2 : ℂ) = ((√(2 * Real.pi) * u ^ (-(1/2) : ℝ) : ℝ) : ℂ) := by
    have : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
    ring
  rw [e2]; push_cast; ring

/-- `∫₀^∞ q dx = C₀ β^{-1/2}` -/
theorem integral_qb {β : ℂ} (h : Sec β) :
    ∫ x in Ioi (0:ℝ), qb β x = C0 * β ^ (-(1/2) : ℂ) := by
  have i1 := integrable_id_mul g0_integrable
  have hb := h.norm_pos
  set L1 : ℝ → ℂ := fun x => LapC (fun u => u * g0 u) (β * x ^ 2 / 2) with hL1
  set L2 : ℝ → ℂ := fun x => LapC (fun u => u * (u * g0 u)) (β * x ^ 2 / 2) with hL2
  set R : ℝ → ℂ := fun x => x * L1 x with hR
  have hRd : ∀ x, HasDerivAt R (L1 x - β * x ^ 2 * L2 x) x := by
    intro x
    refine (((hasDerivAt_id' x).ofReal_comp).mul (LapC_comp i1 β x)).congr_deriv ?_
    simp only [hL1, hL2]; push_cast; ring
  have eq : ∀ x, qb β x = L1 x + 1 / 2 * (L1 x - β * x ^ 2 * L2 x) := by
    intro x; rw [qb_eq]; ring
  have hy : ∀ x : ℝ, (β * (x:ℂ) ^ 2 / 2).re = β.re * x ^ 2 / 2 := by
    intro x
    have : β * (x:ℂ) ^ 2 / 2 = ((x ^ 2 / 2 : ℝ) : ℂ) * β := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]; ring
  have bL1 : ∀ x : ℝ, (1 + ‖β‖ * x ^ 2) * ‖L1 x‖ ≤ 8 * m0 + 8 * 4 ^ 2 * (2 + 4 * m0) := by
    intro x
    have hre := h.re_pos
    obtain ⟨-, -, b0, b1, -, -⟩ := LapC_bounds (Y := β * x ^ 2 / 2) (by rw [hy]; positivity)
    have := bound_aux (t := ‖β‖ * x ^ 2) 2 (by norm_num) (by positivity) (by
      rw [hy]; have := mul_le_mul_of_nonneg_right h.le (sq_nonneg x); linarith) (norm_nonneg _) b0 b1
    refine le_trans ?_ this
    have h1 : 1 ≤ 1 + ‖β‖ * x ^ 2 := by nlinarith [sq_nonneg x]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  have cL1 : Continuous L1 := continuous_iff_continuousAt.2 fun x => (LapC_comp i1 β x).continuousAt
  have iL1 : Integrable L1 := integrable_of_boundC cL1 hb bL1
  have iq := qb_integrable h
  have iR' : IntegrableOn (fun x : ℝ => L1 x - β * x ^ 2 * L2 x) (Ioi 0) := by
    refine ((iq.integrableOn.sub iL1.integrableOn).const_mul 2).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; rw [eq]; ring
  have hRlim : Tendsto R atTop (𝓝 0) := by
    set K := 8 * m0 + 8 * 4 ^ 2 * (2 + 4 * m0)
    refine squeeze_zero_norm' (a := fun x => K / ‖β‖ * x⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul (K / ‖β‖))
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [hR]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, div_mul_eq_mul_div,
      le_div_iff₀ hb, ← div_eq_mul_inv, le_div_iff₀ hx]
    have := bL1 x
    nlinarith [norm_nonneg (L1 x)]
  have hR0 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun x _ => hRd x) iR' hRlim
  -- Fubini
  have hF : ∫ x in Ioi (0:ℝ), L1 x = C0 * β ^ (-(1/2) : ℂ) := by
    have iw : IntegrableOn (fun u => u * g0 u * u ^ (-(1/2) : ℝ)) (Ioo 0 1) := by
      refine Integrable.congr (f := fun u => g0 u * u ^ ((1/2) : ℝ)) ?_ ?_
      · refine Integrable.mul_bdd (c := 1) g0_integrable (by fun_prop) ?_
        refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
        exact Real.rpow_le_one hu.1.le hu.2.le (by norm_num)
      · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
        simp only
        have : u ^ ((1/2) : ℝ) = u * u ^ (-(1/2) : ℝ) := by
          nth_rewrite 2 [← Real.rpow_one u]
          rw [← Real.rpow_add hu.1]; norm_num
        rw [this]; ring
    have hre := h.re_pos
    have hn : ∀ (u x : ℝ), ‖cexp (-(u * (β * x ^ 2 / 2)))‖ = Real.exp (-(u * (β.re / 2) * x ^ 2)) := by
      intro u x
      rw [Complex.norm_exp]; congr 1
      rw [Complex.neg_re, Complex.re_ofReal_mul, hy]; ring
    have hi : Integrable (fun p : ℝ × ℝ => ((p.1 * g0 p.1 : ℝ) : ℂ) * cexp (-(p.1 * (β * p.2 ^ 2 / 2))))
        ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => ((p.1 * g0 p.1 : ℝ) : ℂ) *
          cexp (-(p.1 * (β * p.2 ^ 2 / 2))))
          ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
        refine AEStronglyMeasurable.mul ?_ (by fun_prop)
        exact (Complex.continuous_ofReal.comp_aestronglyMeasurable i1.aestronglyMeasurable).comp_fst
      rw [integrable_prod_iff hm]
      constructor
      · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
        have hh : Integrable (fun x : ℝ => cexp (-((u:ℂ) * (β * x ^ 2 / 2))))
            (volume.restrict (Ioi 0)) := ?_
        · exact hh.const_mul ((u * g0 u : ℝ) : ℂ)
        refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := u * (β.re/2))
          (mul_pos hu.1 (by linarith))).integrableOn (s := Ioi 0)) (by fun_prop)
          (Eventually.of_forall fun x => ?_)
        rw [hn]; exact le_of_eq (by congr 1; ring)
      · refine (iw.const_mul (√Real.pi / 2 * (β.re / 2) ^ (-(1/2) : ℝ))).congr ?_
        refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
        simp only [norm_mul, hn, Complex.norm_real]
        rw [integral_const_mul, integral_exp_neg_mul_sq (mul_pos hu.1 (by linarith)),
          Real.mul_rpow hu.1.le (by linarith), Real.norm_of_nonneg hu.1.le,
          Real.norm_of_nonneg (g0_nonneg hu)]
        ring
    have hsw := integral_integral_swap (f := fun (u x : ℝ) => ((u * g0 u : ℝ) : ℂ) *
      cexp (-(u * (β * x ^ 2 / 2)))) hi
    have : ∫ x in Ioi (0:ℝ), L1 x = ∫ x in Ioi (0:ℝ), ∫ u in Ioo (0:ℝ) 1, ((u * g0 u : ℝ) : ℂ) *
      cexp (-(u * (β * x ^ 2 / 2))) := rfl
    rw [this, ← hsw]
    have e3 : ∫ u in Ioo (0:ℝ) 1, ∫ x in Ioi (0:ℝ), ((u * g0 u : ℝ) : ℂ) *
        cexp (-(u * (β * x ^ 2 / 2))) = ∫ u in Ioo (0:ℝ) 1, (√(2 * Real.pi) / 2 * β ^ (-(1/2) : ℂ)) *
          ((u * g0 u * u ^ (-(1/2) : ℝ) : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      simp only
      rw [integral_const_mul, gauss_half h.re_pos hu.1]; push_cast; ring
    rw [e3, integral_const_mul, integral_complex_ofReal, integral_g0, C0_eq]
    have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have e4 : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) _
    have e5 : √(2 * Real.pi) / 2 * (Real.Gamma (3/4) ^ 2 / √Real.pi) = Real.Gamma (3/4) ^ 2 / √2 := by
      have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h3 : 0 < √2 := by positivity
      rw [e4]; field_simp; linear_combination h2
    rw [← e5]; push_cast; ring
  simp_rw [eq]
  rw [integral_add iL1.integrableOn (iR'.const_mul _), integral_const_mul, hR0, hF]
  simp [hR]

end

end Tearing
