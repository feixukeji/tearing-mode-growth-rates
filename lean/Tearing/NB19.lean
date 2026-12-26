import Tearing.NB18
import Mathlib.Analysis.Fourier.AddCircle

/-! # Theorem F: a classical growing eigenfunction gives nonlinear instability -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate ContDiff

namespace Tearing

noncomputable section

/-- `(v, h, q) e^{λt}` solves the linearization of the MHD system about `(0, F e_y)` (constant resistivity `η`, viscosity `ν`), and `(v, h) ≠ 0` is
`2π/k`-periodic in `y` and lies in `H²(Ω)`: a classical eigenfunction with eigenvalue `λ` -/
structure IsEigenmode (F : ℝ → ℝ) (k ν η : ℝ) (lam0 : ℂ) (v1 v2 h1 h2 q : ℝ → ℝ → ℂ) : Prop where
  s1 : ContDiff ℝ 2 fun z : ℝ × ℝ => v1 z.1 z.2
  s2 : ContDiff ℝ 2 fun z : ℝ × ℝ => v2 z.1 z.2
  s3 : ContDiff ℝ 2 fun z : ℝ × ℝ => h1 z.1 z.2
  s4 : ContDiff ℝ 2 fun z : ℝ × ℝ => h2 z.1 z.2
  s5 : ContDiff ℝ 1 fun z : ℝ × ℝ => q z.1 z.2
  per : ∀ x y, v1 x (y + 2 * Real.pi / k) = v1 x y ∧ v2 x (y + 2 * Real.pi / k) = v2 x y ∧ h1 x (y + 2 * Real.pi / k) = h1 x y ∧
    h2 x (y + 2 * Real.pi / k) = h2 x y ∧ q x (y + 2 * Real.pi / k) = q x y
  fin : H2sq k v1 < ⊤ ∧ H2sq k v2 < ⊤ ∧ H2sq k h1 < ⊤ ∧ H2sq k h2 < ⊤
  div_v : ∀ x y, pX v1 x y + pY v2 x y = 0
  div_h : ∀ x y, pX h1 x y + pY h2 x y = 0
  mom1 : ∀ x y, lam0 * v1 x y = -pX q x y - (curJ h1 h2 x y * F x + deriv F x * h2 x y) + ν * lap v1 x y
  mom2 : ∀ x y, lam0 * v2 x y = -pY q x y + deriv F x * h1 x y + ν * lap v2 x y
  ind1 : ∀ x y, lam0 * h1 x y = pY (fun x y => (F x : ℂ) * v1 x y - η * curJ h1 h2 x y) x y
  ind2 : ∀ x y, lam0 * h2 x y = -pX (fun x y => (F x : ℂ) * v1 x y - η * curJ h1 h2 x y) x y
  ne : ∃ x y, v1 x y ≠ 0 ∨ v2 x y ≠ 0 ∨ h1 x y ≠ 0 ∨ h2 x y ≠ 0

variable {k : ℝ}

/-! ### smoothness of partial derivatives -/

theorem pX_fd {g : ℝ → ℝ → ℂ} (h : ContDiff ℝ 1 fun z : ℝ × ℝ => g z.1 z.2) (x y : ℝ) : HasDerivAt (fun s => g s y) (fderiv ℝ (fun z : ℝ × ℝ => g z.1 z.2) (x, y) (1, 0)) x :=
  HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, y)) x ((h.differentiable (by norm_num)) (x, y)).hasFDerivAt ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
theorem pY_fd {g : ℝ → ℝ → ℂ} (h : ContDiff ℝ 1 fun z : ℝ × ℝ => g z.1 z.2) (x y : ℝ) : HasDerivAt (fun s => g x s) (fderiv ℝ (fun z : ℝ × ℝ => g z.1 z.2) (x, y) (0, 1)) y :=
  HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (x, s)) y ((h.differentiable (by norm_num)) (x, y)).hasFDerivAt ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

theorem pX_has {g : ℝ → ℝ → ℂ} (h : ContDiff ℝ 1 fun z : ℝ × ℝ => g z.1 z.2) (x y : ℝ) : HasDerivAt (fun s => g s y) (pX g x y) x := (pX_fd h x y).differentiableAt.hasDerivAt
theorem pY_has {g : ℝ → ℝ → ℂ} (h : ContDiff ℝ 1 fun z : ℝ × ℝ => g z.1 z.2) (x y : ℝ) : HasDerivAt (fun s => g x s) (pY g x y) y := (pY_fd h x y).differentiableAt.hasDerivAt

theorem pX_C0 {g : ℝ → ℝ → ℂ} (h : ContDiff ℝ 1 fun z : ℝ × ℝ => g z.1 z.2) : Continuous fun z : ℝ × ℝ => pX g z.1 z.2 := by
  have e : (fun z : ℝ × ℝ => pX g z.1 z.2) = fun z => fderiv ℝ (fun z : ℝ × ℝ => g z.1 z.2) z (1, 0) := funext fun z => (pX_fd h z.1 z.2).deriv
  rw [e]; exact (h.continuous_fderiv (by norm_num)).clm_apply continuous_const
theorem pY_C0 {g : ℝ → ℝ → ℂ} (h : ContDiff ℝ 1 fun z : ℝ × ℝ => g z.1 z.2) : Continuous fun z : ℝ × ℝ => pY g z.1 z.2 := by
  have e : (fun z : ℝ × ℝ => pY g z.1 z.2) = fun z => fderiv ℝ (fun z : ℝ × ℝ => g z.1 z.2) z (0, 1) := funext fun z => (pY_fd h z.1 z.2).deriv
  rw [e]; exact (h.continuous_fderiv (by norm_num)).clm_apply continuous_const
theorem pX_C1 {g : ℝ → ℝ → ℂ} (h : ContDiff ℝ 2 fun z : ℝ × ℝ => g z.1 z.2) : ContDiff ℝ 1 fun z : ℝ × ℝ => pX g z.1 z.2 := by
  have h1 : ContDiff ℝ 1 fun z : ℝ × ℝ => g z.1 z.2 := h.of_le (by norm_num)
  have e : (fun z : ℝ × ℝ => pX g z.1 z.2) = fun z => fderiv ℝ (fun z : ℝ × ℝ => g z.1 z.2) z (1, 0) := funext fun z => (pX_fd h1 z.1 z.2).deriv
  rw [e]; exact (h.fderiv_right (by norm_num)).clm_apply contDiff_const
theorem pY_C1 {g : ℝ → ℝ → ℂ} (h : ContDiff ℝ 2 fun z : ℝ × ℝ => g z.1 z.2) : ContDiff ℝ 1 fun z : ℝ × ℝ => pY g z.1 z.2 := by
  have h1 : ContDiff ℝ 1 fun z : ℝ × ℝ => g z.1 z.2 := h.of_le (by norm_num)
  have e : (fun z : ℝ × ℝ => pY g z.1 z.2) = fun z => fderiv ℝ (fun z : ℝ × ℝ => g z.1 z.2) z (0, 1) := funext fun z => (pY_fd h1 z.1 z.2).deriv
  rw [e]; exact (h.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem sec {g : ℝ → ℝ → ℂ} (h : Continuous fun z : ℝ × ℝ => g z.1 z.2) (x : ℝ) : Continuous (g x) := h.comp (continuous_const.prodMk continuous_id)

/-! ### Fourier coefficients in `y` -/

/-- `e^{-ikny}` -/
def em (k : ℝ) (n : ℤ) (y : ℝ) : ℂ := Complex.exp (-(((k * n : ℝ) : ℂ) * Complex.I * y))
theorem em_cont (n : ℤ) : Continuous (em k n) := by unfold em; fun_prop
theorem em_norm (n : ℤ) (y : ℝ) : ‖em k n y‖ = 1 := by
  unfold em; rw [show -(((k * n : ℝ) : ℂ) * Complex.I * y) = ((-(k * n * y) : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
theorem em_deriv (n : ℤ) (y : ℝ) : HasDerivAt (em k n) (-(((k * n : ℝ) : ℂ) * Complex.I) * em k n y) y := by
  have h : HasDerivAt (fun y : ℝ => -(((k * n : ℝ) : ℂ) * Complex.I * y)) (-(((k * n : ℝ) : ℂ) * Complex.I)) y := by
    refine ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (((k * n : ℝ) : ℂ) * Complex.I)).neg.congr_deriv ?_
    simp
  refine h.cexp.congr_deriv ?_; unfold em; ring

/-- `n`-th coefficient -/
def co (k : ℝ) (n : ℤ) (g : ℝ → ℝ → ℂ) (x : ℝ) : ℂ := ∫ y in (0:ℝ)..(2 * Real.pi / k), g x y * em k n y

variable {n : ℤ}

theorem co_ii {g : ℝ → ℝ → ℂ} (h : Continuous fun z : ℝ × ℝ => g z.1 z.2) (x a b : ℝ) : IntervalIntegrable (fun y => g x y * em k n y) volume a b :=
  ((sec h x).mul (em_cont n)).intervalIntegrable _ _

theorem co_add {g j : ℝ → ℝ → ℂ} (hg : Continuous fun z : ℝ × ℝ => g z.1 z.2) (hj : Continuous fun z : ℝ × ℝ => j z.1 z.2) (x : ℝ) :
    co k n (fun x y => g x y + j x y) x = co k n g x + co k n j x := by
  unfold co; rw [← intervalIntegral.integral_add (co_ii hg x _ _) (co_ii hj x _ _)]; congr 1; funext y; ring
theorem co_smul (a : ℝ → ℂ) (g : ℝ → ℝ → ℂ) (x : ℝ) : co k n (fun x y => a x * g x y) x = a x * co k n g x := by
  unfold co; rw [← intervalIntegral.integral_const_mul]; congr 1; funext y; ring
theorem co_congr {g j : ℝ → ℝ → ℂ} {x : ℝ} (h : ∀ y, g x y = j x y) : co k n g x = co k n j x := by unfold co; congr 1; funext y; rw [h]

theorem co_dx {g : ℝ → ℝ → ℂ} (h : ContDiff ℝ 1 fun z : ℝ × ℝ => g z.1 z.2) (x : ℝ) : HasDerivAt (co k n g) (co k n (pX g) x) x := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc : IsCompact (Icc (x - 1) (x + 1) ×ˢ uIcc 0 (2 * Real.pi / k))).exists_bound_of_continuousOn (pX_C0 h).continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume) (a := 0) (b := 2 * Real.pi / k) (F := fun x y => g x y * em k n y) (F' := fun x y => pX g x y * em k n y)
    (x₀ := x) (s := Icc (x - 1) (x + 1)) (bound := fun _ => C) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun x => ((sec h.continuous x).mul (em_cont n)).aestronglyMeasurable) (co_ii h.continuous x _ _) (((sec (pX_C0 h) x).mul (em_cont n)).aestronglyMeasurable)
    (Eventually.of_forall fun y hy s hs => by rw [norm_mul, em_norm, mul_one]; exact hC (s, y) ⟨hs, uIoc_subset_uIcc hy⟩) intervalIntegrable_const
    (Eventually.of_forall fun y _ s _ => (pX_has h s y).mul_const _)
  exact key.2

theorem em_per (hk : 0 < k) (n : ℤ) : em k n (2 * Real.pi / k) = 1 := by
  unfold em
  rw [Complex.exp_eq_one_iff]
  refine ⟨-n, ?_⟩
  have : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast; field_simp

theorem co_dy (hk : 0 < k) {g : ℝ → ℝ → ℂ} (h : ContDiff ℝ 1 fun z : ℝ × ℝ => g z.1 z.2) (hp : ∀ x y, g x (y + 2 * Real.pi / k) = g x y) (x : ℝ) :
    co k n (pY g) x = ((k * n : ℝ) : ℂ) * Complex.I * co k n g x := by
  have h1 := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := 2 * Real.pi / k) (u := g x) (v := em k n) (u' := pY g x) (v' := fun y => -(((k * n : ℝ) : ℂ) * Complex.I) * em k n y)
    (fun y _ => pY_has h x y) (fun y _ => em_deriv n y) ((sec (pY_C0 h) x).intervalIntegrable _ _) ((continuous_const.mul (em_cont n)).intervalIntegrable _ _)
  have h2 := hp x 0
  rw [zero_add] at h2
  rw [h2, em_per hk, show em k n 0 = 1 by unfold em; simp, sub_self] at h1
  have h4 := intervalIntegral.integral_add (co_ii (k := k) (n := n) (pY_C0 h) x 0 (2 * Real.pi / k)) (((sec h.continuous x).mul ((continuous_const (y := -(((k * n : ℝ) : ℂ) * Complex.I))).mul (em_cont (k := k) n))).intervalIntegrable (μ := volume) 0 (2 * Real.pi / k))
  replace h1 := h4.symm.trans h1
  have h3 : ∫ y in (0:ℝ)..(2 * Real.pi / k), g x y * (-(((k * n : ℝ) : ℂ) * Complex.I) * em k n y) = -(((k * n : ℝ) : ℂ) * Complex.I) * co k n g x := by
    unfold co; rw [← intervalIntegral.integral_const_mul]; congr 1; funext y; ring
  replace h1 := (congrArg (fun t => _ + t) h3).symm.trans h1
  unfold co at h1 ⊢; linear_combination h1

theorem co_L2 (hk : 0 < k) {g : ℝ → ℝ → ℂ} (h : Continuous fun z : ℝ × ℝ => g z.1 z.2) (hf : L2sq k g < ⊤) : MemLp (co k n g) 2 volume := by
  have hc : Continuous (co k n g) := by
    unfold co
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by unfold Function.uncurry; exact h.mul ((em_cont n).comp continuous_snd)) _ _
  have hpi := Real.pi_pos
  have hL : 0 ≤ 2 * Real.pi / k := by positivity
  rw [eL2 _ hc.aestronglyMeasurable]
  have h1 : ∀ x, ‖co k n g x‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * Real.pi / k) * ∫⁻ y in Ioc 0 (2 * Real.pi / k), ‖g x y‖ₑ ^ 2 := fun x => by
    have a1 : ‖co k n g x‖ₑ ≤ ∫⁻ y in Ioc 0 (2 * Real.pi / k), ‖g x y‖ₑ := by
      unfold co; rw [intervalIntegral.integral_of_le hL]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      refine lintegral_congr fun y => ?_
      rw [enorm_mul, ← ofReal_norm (em k n y), em_norm, ENNReal.ofReal_one, mul_one]
    have a2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc 0 (2 * Real.pi / k))) (Real.HolderConjugate.two_two) (f := fun _ => 1) (g := fun y => ‖g x y‖ₑ)
      aemeasurable_const (sec h x).measurable.enorm.aemeasurable
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero] at a2
    calc _ ≤ (∫⁻ y in Ioc 0 (2 * Real.pi / k), ‖g x y‖ₑ) ^ 2 := by gcongr
      _ ≤ (ENNReal.ofReal (2 * Real.pi / k) ^ (1 / 2 : ℝ) * (∫⁻ y in Ioc 0 (2 * Real.pi / k), ‖g x y‖ₑ ^ (2:ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
      _ = _ := by
        have e : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        rw [mul_pow, e, e]; simp
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (2 * Real.pi / k) * ∫⁻ y in Ioc 0 (2 * Real.pi / k), ‖g x y‖ₑ ^ 2 := lintegral_mono h1
    _ = ENNReal.ofReal (2 * Real.pi / k) * L2sq k g := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

/-- a continuous periodic function with vanishing coefficients vanishes -/
theorem co_inj (hk : 0 < k) {g : ℝ → ℝ → ℂ} (h : Continuous fun z : ℝ × ℝ => g z.1 z.2) (hp : ∀ x y, g x (y + 2 * Real.pi / k) = g x y) (x : ℝ) (h0 : ∀ n, co k n g x = 0) (y : ℝ) : g x y = 0 := by
  have hpi := Real.pi_pos
  haveI : Fact (0 < 2 * Real.pi / k) := ⟨by positivity⟩
  have hper : Function.Periodic (g x) (2 * Real.pi / k) := hp x
  set G : C(AddCircle (2 * Real.pi / k), ℂ) := ⟨hper.lift, continuous_quot_lift _ (sec h x)⟩ with hG
  have hGy : ∀ y : ℝ, G (y : AddCircle (2 * Real.pi / k)) = g x y := fun y => hper.lift_coe y
  have hc : ∀ n : ℤ, AddCircle.fourierCoeff G n = 0 := fun n => by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
    have e : ∫ y in (0:ℝ)..(0 + 2 * Real.pi / k), AddCircle.fourier (-n) (y : AddCircle (2 * Real.pi / k)) • G (y : AddCircle (2 * Real.pi / k)) = co k n g x := by
      unfold co; rw [zero_add]; congr 1; funext y
      rw [hGy, smul_eq_mul, mul_comm, AddCircle.fourier_coe_apply]; congr 1
      unfold em; congr 1
      have : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      have h2 : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      push_cast; field_simp
    rw [e, h0, smul_zero]
  have hs := AddCircle.hasSum_fourier_series_of_summable (f := G) (by rw [show AddCircle.fourierCoeff (G : AddCircle (2 * Real.pi / k) → ℂ) = 0 from funext hc]; exact summable_zero)
  simp only [hc, zero_smul] at hs
  have hG0 : G = 0 := hs.unique hasSum_zero
  rw [← hGy, hG0]; rfl

/-! ### the theorem -/

variable {F F1 F2 F3 : ℝ → ℝ} {ν η : ℝ} {lam0 : ℂ} {v1 v2 h1 h2 q : ℝ → ℝ → ℂ}

theorem H2_parts {g : ℝ → ℝ → ℂ} (h : H2sq k g < ⊤) : L2sq k g < ⊤ ∧ L2sq k (pX g) < ⊤ ∧ L2sq k (pX (pX g)) < ⊤ := by
  unfold H2sq at h
  simp only [ENNReal.add_lt_top] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.2⟩

theorem pX_per {g : ℝ → ℝ → ℂ} {L : ℝ} (hp : ∀ x y, g x (y + L) = g x y) (x y : ℝ) : pX g x (y + L) = pX g x y := by unfold pX; simp only [hp]
theorem pY_per {g : ℝ → ℝ → ℂ} {L : ℝ} (hp : ∀ x y, g x (y + L) = g x y) (x y : ℝ) : pY g x (y + L) = pY g x y := by
  unfold pY; have := deriv_comp_add_const (g x) L y; rw [← this]; simp only [hp]

/-- the coefficients of an eigenfunction solve the mode system -/
theorem IsEigenmode.mode (hk : 0 < k) (c1 : C2b F F1 F2) (c2 : C2b F1 F2 F3) (E : IsEigenmode F k ν η lam0 v1 v2 h1 h2 q) (n : ℤ) :
    ModeSys F F1 ν η (((k * n : ℝ) : ℂ) * Complex.I) lam0 (fun i => co k n (![v1, v2, h1, h2] i)) (fun i => co k n (pX (![v1, v2, h1, h2] i))) (fun i => co k n (pX (pX (![v1, v2, h1, h2] i))))
      (co k n q) (co k n (pX q)) := by
  set c := ((k * n : ℝ) : ℂ) * Complex.I with hc
  have S : ∀ i, ContDiff ℝ 2 fun z : ℝ × ℝ => ![v1, v2, h1, h2] i z.1 z.2 := fun i => by fin_cases i <;> [exact E.s1; exact E.s2; exact E.s3; exact E.s4]
  have T : ∀ i, H2sq k (![v1, v2, h1, h2] i) < ⊤ := fun i => by fin_cases i <;> [exact E.fin.1; exact E.fin.2.1; exact E.fin.2.2.1; exact E.fin.2.2.2]
  have P : ∀ i x y, ![v1, v2, h1, h2] i x (y + 2 * Real.pi / k) = ![v1, v2, h1, h2] i x y := fun i x y => by
    fin_cases i <;> [exact (E.per x y).1; exact (E.per x y).2.1; exact (E.per x y).2.2.1; exact (E.per x y).2.2.2.1]
  have S1 : ∀ i, ContDiff ℝ 1 fun z : ℝ × ℝ => ![v1, v2, h1, h2] i z.1 z.2 := fun i => (S i).of_le (by norm_num)
  have d1 : ∀ i x, HasDerivAt (co k n (![v1, v2, h1, h2] i)) (co k n (pX (![v1, v2, h1, h2] i)) x) x := fun i x => co_dx (S1 i) x
  have d2 : ∀ i x, HasDerivAt (co k n (pX (![v1, v2, h1, h2] i))) (co k n (pX (pX (![v1, v2, h1, h2] i))) x) x := fun i x => co_dx (pX_C1 (S i)) x
  have eF : ∀ x, deriv F x = F1 x := fun x => (c1.d1 x).deriv
  have cF : Continuous fun z : ℝ × ℝ => (F z.1 : ℂ) := Complex.continuous_ofReal.comp (c1.h0.1.comp continuous_fst)
  have cF1 : Continuous fun z : ℝ × ℝ => (F1 z.1 : ℂ) := Complex.continuous_ofReal.comp (c1.h1.1.comp continuous_fst)
  -- transforms of `y`-derivatives
  have y1 : ∀ i x, co k n (pY (![v1, v2, h1, h2] i)) x = c * co k n (![v1, v2, h1, h2] i) x := fun i x => co_dy hk (S1 i) (P i) x
  have y2 : ∀ i x, co k n (pY (pY (![v1, v2, h1, h2] i))) x = c ^ 2 * co k n (![v1, v2, h1, h2] i) x := fun i x => by
    rw [co_dy hk (pY_C1 (S i)) (pY_per (P i)), y1 i x]; ring
  have t0 : ContDiff ℝ 1 fun z : ℝ × ℝ => v1 z.1 z.2 := S1 0
  have t1 : ContDiff ℝ 1 fun z : ℝ × ℝ => v2 z.1 z.2 := S1 1
  have t2 : ContDiff ℝ 1 fun z : ℝ × ℝ => h1 z.1 z.2 := S1 2
  have t3 : ContDiff ℝ 1 fun z : ℝ × ℝ => h2 z.1 z.2 := S1 3
  have y11 : ∀ x, co k n (pY v2) x = c * co k n v2 x := y1 1
  have y12 : ∀ x, co k n (pY h1) x = c * co k n h1 x := y1 2
  have y13 : ∀ x, co k n (pY h2) x = c * co k n h2 x := y1 3
  have divu : ∀ x, co k n (pX v1) x + c * co k n v2 x = 0 := fun x => by
    rw [← y11 x, ← co_add (pX_C0 t0) (pY_C0 t1), co_congr (j := fun _ _ => 0) (fun y => E.div_v x y)]; unfold co; simp
  have divh : ∀ x, co k n (pX h1) x + c * co k n h2 x = 0 := fun x => by
    rw [← y13 x, ← co_add (pX_C0 t2) (pY_C0 t3), co_congr (j := fun _ _ => 0) (fun y => E.div_h x y)]; unfold co; simp
  -- the current and the electric field
  have jC : ContDiff ℝ 1 fun z : ℝ × ℝ => curJ h1 h2 z.1 z.2 := (pX_C1 E.s4).sub (pY_C1 E.s3)
  have jco : ∀ x, co k n (curJ h1 h2) x = co k n (pX h2) x - c * co k n h1 x := fun x => by
    have a : co k n (curJ h1 h2) x = co k n (fun x y => pX h2 x y + (-1) * pY h1 x y) x := co_congr fun y => by unfold curJ; ring
    rw [a, co_add (pX_C0 t3) (continuous_const.mul (pY_C0 t2)), co_smul (fun _ => -1) (pY h1) x]
    have := y12 x
    rw [show co k n (pY h1) x = c * co k n h1 x from this]; ring
  set G : ℝ → ℝ → ℂ := fun x y => (F x : ℂ) * v1 x y - η * curJ h1 h2 x y with hG
  have GC : ContDiff ℝ 1 fun z : ℝ × ℝ => G z.1 z.2 := by
    refine ContDiff.sub (ContDiff.mul ?_ t0) (contDiff_const.mul jC)
    exact Complex.ofRealCLM.contDiff.comp (((c1.C2 c2).of_le (by norm_num)).comp contDiff_fst)
  have Gco : ∀ x, co k n G x = F x * co k n v1 x - η * (co k n (pX h2) x - c * co k n h1 x) := fun x => by
    have a : co k n G x = co k n (fun x y => (F x : ℂ) * v1 x y + (-(η:ℂ)) * curJ h1 h2 x y) x := co_congr fun y => by rw [hG]; ring
    rw [a, co_add (cF.mul t0.continuous) (continuous_const.mul jC.continuous), co_smul (fun x => (F x : ℂ)) v1 x, co_smul (fun _ => -(η:ℂ)) (curJ h1 h2) x, jco]; ring
  have Gp : ∀ x y, G x (y + 2 * Real.pi / k) = G x y := fun x y => by
    have p1 := pX_per (P 3) x y
    have p2 := pY_per (P 2) x y
    have p3 := P 0 x y
    simp only [hG, curJ]
    rw [show v1 x (y + 2 * Real.pi / k) = v1 x y from p3, show pX h2 x (y + 2 * Real.pi / k) = pX h2 x y from p1, show pY h1 x (y + 2 * Real.pi / k) = pY h1 x y from p2]
  have lapco : ∀ i x, co k n (lap (![v1, v2, h1, h2] i)) x = co k n (pX (pX (![v1, v2, h1, h2] i))) x + c ^ 2 * co k n (![v1, v2, h1, h2] i) x := fun i x => by
    rw [← y2 i x, ← co_add (pX_C0 (pX_C1 (S i))) (pY_C0 (pY_C1 (S i)))]; rfl
  have lapC : ∀ i, Continuous fun z : ℝ × ℝ => lap (![v1, v2, h1, h2] i) z.1 z.2 := fun i => (pX_C0 (pX_C1 (S i))).add (pY_C0 (pY_C1 (S i)))
  refine ⟨d1, d2, fun i => co_L2 hk (S1 i).continuous (H2_parts (T i)).1, fun i => co_L2 hk (pX_C0 (S1 i)) (H2_parts (T i)).2.1,
    fun i => co_L2 hk (pX_C0 (pX_C1 (S i))) (H2_parts (T i)).2.2, fun x => co_dx E.s5 x, divu, divh, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · change lam0 * co k n v1 x = -co k n (pX q) x - (F x * (co k n (pX h2) x - c * co k n h1 x) + F1 x * co k n h2 x) + ν * (co k n (pX (pX v1)) x + c ^ 2 * co k n v1 x)
    have l0 : co k n (lap v1) x = _ := lapco 0 x
    have a : co k n (fun x y => lam0 * v1 x y) x = co k n (fun x y => (-1) * pX q x y + ((-(F x : ℂ)) * curJ h1 h2 x y + ((-(F1 x : ℂ)) * h2 x y + (ν:ℂ) * lap v1 x y))) x :=
      co_congr fun y => by rw [E.mom1, eF]; ring
    rw [co_smul (fun _ => lam0) v1 x, co_add (continuous_const.mul (pX_C0 E.s5)) ((cF.neg.mul jC.continuous).add ((cF1.neg.mul t3.continuous).add (continuous_const.mul (lapC 0)))),
      co_add (cF.neg.mul jC.continuous) ((cF1.neg.mul t3.continuous).add (continuous_const.mul (lapC 0))), co_add (cF1.neg.mul t3.continuous) (continuous_const.mul (lapC 0)),
      co_smul (fun _ => -1) (pX q) x, co_smul (fun x => -(F x : ℂ)) (curJ h1 h2) x, co_smul (fun x => -(F1 x : ℂ)) h2 x, co_smul (fun _ => (ν:ℂ)) (lap v1) x, l0, jco] at a
    rw [a]; simp only [Matrix.cons_val_zero]; ring
  · change lam0 * co k n v2 x = -(c * co k n q x) + F1 x * co k n h1 x + ν * (co k n (pX (pX v2)) x + c ^ 2 * co k n v2 x)
    have l0 : co k n (lap v2) x = _ := lapco 1 x
    have qy := co_dy (n := n) hk E.s5 (fun x y => (E.per x y).2.2.2.2) x
    have a : co k n (fun x y => lam0 * v2 x y) x = co k n (fun x y => (-1) * pY q x y + ((F1 x : ℂ) * h1 x y + (ν:ℂ) * lap v2 x y)) x :=
      co_congr fun y => by rw [E.mom2, eF]; ring
    rw [co_smul (fun _ => lam0) v2 x, co_add (continuous_const.mul (pY_C0 E.s5)) ((cF1.mul t2.continuous).add (continuous_const.mul (lapC 1))),
      co_add (cF1.mul t2.continuous) (continuous_const.mul (lapC 1)),
      co_smul (fun _ => -1) (pY q) x, co_smul (fun x => (F1 x : ℂ)) h1 x, co_smul (fun _ => (ν:ℂ)) (lap v2) x, l0, qy] at a
    rw [a]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · change lam0 * co k n h1 x = c * (F x * co k n v1 x) + η * (co k n (pX (pX h1)) x + c ^ 2 * co k n h1 x)
    have a : co k n (fun x y => lam0 * h1 x y) x = co k n (pY G) x := co_congr fun y => E.ind1 x y
    rw [co_smul (fun _ => lam0) h1 x, co_dy hk GC Gp, Gco] at a
    have e1 : co k n (pX h1) = fun x => -(c * co k n h2 x) := funext fun x => by linear_combination divh x
    have e2 : co k n (pX (pX h1)) x = -(c * co k n (pX h2) x) := by
      have b1 := d2 2 x
      have b2 : HasDerivAt (co k n (pX h1)) (-(c * co k n (pX h2) x)) x := by rw [e1]; exact ((d1 3 x).const_mul c).neg
      exact b1.unique b2
    rw [a, e2, ← hc]; ring
  · change lam0 * co k n h2 x = -(F1 x * co k n v1 x + F x * co k n (pX v1) x) + η * (co k n (pX (pX h2)) x + c ^ 2 * co k n h2 x)
    have a : co k n (fun x y => lam0 * h2 x y) x = co k n (fun x y => (-1) * pX G x y) x := co_congr fun y => by rw [E.ind2]; ring
    rw [co_smul (fun _ => lam0) h2 x, co_smul (fun _ => -1) (pX G) x] at a
    have e1 : co k n (pX G) x = F1 x * co k n v1 x + F x * co k n (pX v1) x - η * (co k n (pX (pX h2)) x - c * co k n (pX h1) x) := by
      have b1 := co_dx (k := k) (n := n) GC x
      have b2 : HasDerivAt (co k n G) (F1 x * co k n v1 x + F x * co k n (pX v1) x - η * (co k n (pX (pX h2)) x - c * co k n (pX h1) x)) x := by
        rw [show co k n G = _ from funext Gco]
        exact ((c1.d1 x).ofReal_comp.mul (d1 0 x)).sub (((d2 3 x).sub ((d1 2 x).const_mul c)).const_mul _)
      exact b1.unique b2
    rw [a, e1]; linear_combination (-(η:ℂ) * c) * divh x

/-- **Theorem F.** If the linearization of the MHD system (constant resistivity `η > 0`, viscosity `ν > 0`) about `(0, F e_y)` has an eigenvalue with positive real part, then
arbitrarily small `H²` perturbations grow to a fixed size in `L²` within a time `O(log(1/ε))`. -/
theorem ThmF' (hk : 0 < k) (hν : 0 < ν) (hη : 0 < η) (c1 : C2b F F1 F2) (c2 : C2b F1 F2 F3) (hl : 0 < lam0.re) (E : IsEigenmode F k ν η lam0 v1 v2 h1 h2 q) :
    NonlinearInstability F k ν η := by
  obtain ⟨x, y, hxy⟩ := E.ne
  have key : ∃ n : ℤ, ∃ i, co k n (![v1, v2, h1, h2] i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have z : ∀ (i : Fin 4) (x y : ℝ), ![v1, v2, h1, h2] i x y = 0 := fun i x y => by
      have S : ContDiff ℝ 2 fun z : ℝ × ℝ => ![v1, v2, h1, h2] i z.1 z.2 := by fin_cases i <;> [exact E.s1; exact E.s2; exact E.s3; exact E.s4]
      have P : ∀ x y, ![v1, v2, h1, h2] i x (y + 2 * Real.pi / k) = ![v1, v2, h1, h2] i x y := fun x y => by
        fin_cases i <;> [exact (E.per x y).1; exact (E.per x y).2.1; exact (E.per x y).2.2.1; exact (E.per x y).2.2.2.1]
      exact co_inj hk S.continuous P x (fun n => congrFun (hcon n i) x) y
    rcases hxy with h | h | h | h
    · exact h (z 0 x y)
    · exact h (z 1 x y)
    · exact h (z 2 x y)
    · exact h (z 3 x y)
  obtain ⟨n, hn⟩ := key
  exact (E.mode hk c1 c2 n).instab hk c1 c2 hν hη hl hn

end

end Tearing
