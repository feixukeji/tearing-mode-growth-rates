import Tearing.HFun
import Tearing.LayerC0
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Lemma 3.4: the variational characterization of `C₀`, with cut-off -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace Tearing

noncomputable section

/-! ### The cut-off `θ_R(X)`: `1` for `X ≤ R`, `0` for `X ≥ 2R` -/

def sT (t : ℝ) : ℝ := Real.smoothTransition t
def sT' (t : ℝ) : ℝ := deriv Real.smoothTransition t

theorem sT_deriv (t : ℝ) : HasDerivAt sT (sT' t) t :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) t).hasDerivAt
theorem sT'_cont : Continuous sT' := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

theorem sT'_out {t : ℝ} (h : t < 0 ∨ 1 < t) : sT' t = 0 := by
  rcases h with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    unfold sT'; rw [this.deriv_eq, deriv_const]
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with y hy using Real.smoothTransition.one_of_one_le (le_of_lt hy)
    unfold sT'; rw [this.deriv_eq, deriv_const]

theorem sT'_bdd : ∃ M, 0 < M ∧ ∀ t, |sT' t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn sT'_cont.continuousOn
  refine ⟨max M 1, lt_max_of_lt_right one_pos, fun t => ?_⟩
  by_cases h : t ∈ Icc (0:ℝ) 1
  · exact (hM t h).trans (le_max_left _ _)
  · rw [sT'_out (by by_contra hh; push Not at hh; exact h ⟨hh.1, hh.2⟩), abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

def thR (R X : ℝ) : ℝ := sT (2 - X / R)
def thR' (R X : ℝ) : ℝ := -(sT' (2 - X / R) / R)

theorem thR_deriv (R X : ℝ) : HasDerivAt (thR R) (thR' R X) X := by
  have h1 : HasDerivAt (fun X : ℝ => 2 - X / R) (-(1 / R)) X := ((hasDerivAt_id X).div_const R).const_sub 2
  have := (sT_deriv (2 - X / R)).comp X h1
  have e : thR' R X = sT' (2 - X / R) * -(1 / R) := by unfold thR'; ring
  rw [e]; exact this

theorem thR_cont (R : ℝ) : Continuous (thR R) := continuous_iff_continuousAt.2 fun X => (thR_deriv R X).continuousAt
theorem thR'_cont (R : ℝ) : Continuous (thR' R) := by
  unfold thR'; exact ((sT'_cont.comp (continuous_const.sub (continuous_id.div_const R))).div_const R).neg

theorem thR_mem (R X : ℝ) : 0 ≤ thR R X ∧ thR R X ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem thR_one {R X : ℝ} (hR : 0 < R) (h : X ≤ R) : thR R X = 1 :=
  Real.smoothTransition.one_of_one_le (by have : X / R ≤ 1 := (div_le_one hR).2 h
                                          linarith)
theorem thR_zero {R X : ℝ} (hR : 0 < R) (h : 2 * R ≤ X) : thR R X = 0 :=
  Real.smoothTransition.zero_of_nonpos (by have : 2 ≤ X / R := (le_div_iff₀ hR).2 h
                                           linarith)
theorem thR'_out {R X : ℝ} (hR : 0 < R) (h : X < R) : thR' R X = 0 := by
  unfold thR'; rw [sT'_out (Or.inr (by have : X / R < 1 := (div_lt_one hR).2 h
                                       linarith))]; simp
theorem thR'_le {M R X : ℝ} (hM : ∀ t, |sT' t| ≤ M) (hR : 0 < R) (hX : 0 < X) : |thR' R X| ≤ 2 * M / X := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  by_cases h : X ≤ 2 * R
  · unfold thR'; rw [abs_neg, abs_div, abs_of_pos hR, div_le_div_iff₀ hR hX]
    have := hM (2 - X / R); have := abs_nonneg (sT' (2 - X / R)); nlinarith
  · push Not at h
    unfold thR'; rw [sT'_out (Or.inl (by have : 2 < X / R := (lt_div_iff₀ hR).2 h
                                         linarith))]
    simp; positivity

/-! ### The variational problem -/

/-- a function `v ∈ H¹_loc[0,∞)`, `v(0) = 0`, given by its derivative `q`, with `∫(|v'|² + |1 - Xv|²) < ∞` -/
structure LayV where
  q : ℝ → ℂ
  hq : MemLp q 2 μp
  hw : MemLp (fun X : ℝ => (1 : ℂ) - X * ∫ t in (0:ℝ)..X, q t) 2 μp

def LayV.v (U : LayV) (X : ℝ) : ℂ := ∫ t in (0:ℝ)..X, U.q t

/-- `∫(|v'|² + |1 - Xv|²) dX` -/
def JC0 (U : LayV) : ℝ := ∫ X in Ioi (0:ℝ), (‖U.q X‖ ^ 2 + ‖(1 : ℂ) - X * U.v X‖ ^ 2)

theorem v0_mem : MemLp (fun X => (v0' X : ℂ)) 2 μp ∧ MemLp (fun X => (q0 X : ℂ)) 2 μp := by
  have h : ∀ (f : ℝ → ℝ) (K : ℝ), (∀ X, (1 + X ^ 2) * |f X| ≤ K) → ∀ X, 0 ≤ X → (1 + X) * |f X| ≤ 2 * K := fun f K hf X _ => by
    have h1 := hf X
    have : (1 + X) * |f X| ≤ (2 * (1 + X ^ 2)) * |f X| := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (X - 1)]) (abs_nonneg _)
    linarith
  exact ⟨memLp_of_bound v0'_continuous (h _ _ v0'_bound), memLp_of_bound q0_continuous (h _ _ q0_bound)⟩

theorem v0_cast (X : ℝ) : (v0 X : ℂ) = ∫ t in (0:ℝ)..X, (v0' t : ℂ) := by
  have := prim_cast v0_hasDerivAt v0'_continuous X
  rwa [v0_zero, Complex.ofReal_zero, zero_add] at this

/-- integration by parts against the minimiser -/
theorem lay_cross {b : ℝ → ℂ} (hb : MemLp b 2 μp) (hw : MemLp (fun X : ℝ => (X : ℂ) * ∫ t in (0:ℝ)..X, b t) 2 μp) :
    IntegrableOn (fun X => (v0' X : ℂ) * b X - q0 X * (X * ∫ t in (0:ℝ)..X, b t)) (Ioi 0) ∧
    ∫ X in Ioi (0:ℝ), ((v0' X : ℂ) * b X - q0 X * (X * ∫ t in (0:ℝ)..X, b t)) = 0 := by
  obtain ⟨m1, m2⟩ := v0_mem
  have hi : IntegrableOn (fun X => (v0' X : ℂ) * b X - q0 X * (X * ∫ t in (0:ℝ)..X, b t)) (Ioi 0) :=
    (m1.integrable_mul hb).sub (m2.integrable_mul hw)
  refine ⟨hi, tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id) ?_⟩
  have hR : ∀ R, 0 ≤ R → ∫ X in (0:ℝ)..R, ((v0' X : ℂ) * b X - q0 X * (X * ∫ t in (0:ℝ)..X, b t)) = v0' R * ∫ t in (0:ℝ)..R, b t := by
    intro R hR
    have ib := intInt_of_memLp hb le_rfl hR
    have c2 : Continuous fun X => -(X * q0 X) := (continuous_id.mul q0_continuous).neg
    have e2 := prim_cast v0'_hasDerivAt c2
    have p2 := prim_mul hR ((Complex.continuous_ofReal.comp c2).intervalIntegrable 0 R) ib (v0' 0 : ℂ) 0
    simp only [Function.comp] at p2
    simp_rw [← e2] at p2
    simp only [zero_add, mul_zero] at p2
    rw [p2]
    apply intervalIntegral.integral_congr
    intro X _
    simp only; push_cast; ring
  have hN : 0 ≤ ∫ x in Ioi (0:ℝ), ‖b x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have t0 : Tendsto (fun R : ℝ => (2 * (10 + 12 * m0) * √(∫ x in Ioi (0:ℝ), ‖b x‖ ^ 2)) / (1 + R)) atTop (𝓝 0) :=
    (tendsto_const_nhds).div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  refine squeeze_zero_norm' ?_ t0
  filter_upwards [eventually_ge_atTop 0] with R hR0
  have hR1 : 0 < 1 + R := by linarith
  simp only [id]
  rw [hR R hR0, le_div_iff₀ hR1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have g1 := prim_growth hb 0 hR0
  rw [norm_zero, zero_add, zero_add] at g1
  have g2 := v0'_bound R
  have g3 : (1 + R) ^ 2 * |v0' R| ≤ 2 * (10 + 12 * m0) := by
    have : (1 + R) ^ 2 * |v0' R| ≤ (2 * (1 + R ^ 2)) * |v0' R| := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (R - 1)]) (abs_nonneg _)
    linarith
  calc _ ≤ |v0' R| * (√(∫ x in Ioi (0:ℝ), ‖b x‖ ^ 2) * (1 + R)) * (1 + R) := by gcongr
    _ = ((1 + R) ^ 2 * |v0' R|) * √(∫ x in Ioi (0:ℝ), ‖b x‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

theorem sq_intA {f : ℝ → ℂ} (hf : MemLp f 2 μp) : IntegrableOn (fun X => ‖f X‖ ^ 2) (Ioi 0) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

/-- `∫(v₀'² + q₀²) = C₀` -/
theorem lay_self : ∫ X in Ioi (0:ℝ), (v0' X ^ 2 + q0 X ^ 2) = C0 := by
  obtain ⟨m1, m2⟩ := v0_mem
  have e : ∀ X : ℝ, (X : ℂ) * ∫ t in (0:ℝ)..X, (v0' t : ℂ) = ((X * v0 X : ℝ) : ℂ) := fun X => by rw [← v0_cast]; push_cast; ring
  have hX : Tendsto (fun R : ℝ => ∫ X in (0:ℝ)..R, (v0' X ^ 2 - q0 X * (X * v0 X))) atTop (𝓝 0) := by
    have hR : ∀ R, ∫ X in (0:ℝ)..R, (v0' X ^ 2 - q0 X * (X * v0 X)) = v0' R * v0 R := fun R => by
      have hd : ∀ X ∈ uIcc 0 R, HasDerivAt (fun X => v0' X * v0 X) (v0' X ^ 2 - q0 X * (X * v0 X)) X := fun X _ => by
        convert (v0'_hasDerivAt X).mul (v0_hasDerivAt X) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd, v0_zero, mul_zero, sub_zero]
      exact ((v0'_continuous.pow 2).sub (q0_continuous.mul (continuous_id.mul v0_continuous))).intervalIntegrable _ _
    simp_rw [hR]
    have t0 : Tendsto (fun R : ℝ => ((10 + 12 * m0) * (50 + 50 * m0)) / (1 + R)) atTop (𝓝 0) :=
      (tendsto_const_nhds).div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    refine squeeze_zero_norm' ?_ t0
    filter_upwards [eventually_ge_atTop 0] with R hR0
    have a1 := v0'_bound R; have a2 := v0_bound R
    rw [abs_of_nonneg hR0] at a2
    have a3 : |v0' R| ≤ 10 + 12 * m0 := le_trans (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith)) a1
    have := m0_nonneg
    rw [le_div_iff₀ (by linarith), Real.norm_eq_abs, abs_mul]
    calc _ = |v0' R| * ((1 + R) * |v0 R|) := by ring
      _ ≤ _ := by gcongr
  have i0 : IntegrableOn (fun X => v0' X ^ 2 + q0 X ^ 2) (Ioi 0) := by
    refine ((sq_intA m1).add (sq_intA m2)).congr (Eventually.of_forall fun X => ?_)
    simp only [Pi.add_apply]; rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have i1 : IntegrableOn (fun X => v0' X ^ 2 - q0 X * (X * v0 X)) (Ioi 0) := by
    refine (i0.sub integral_q0.1).congr (Eventually.of_forall fun X => ?_)
    simp only [Pi.sub_apply]; unfold q0; ring
  have h1 := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 i1 tendsto_id) hX
  have h2 : ∫ X in Ioi (0:ℝ), (v0' X ^ 2 - q0 X * (X * v0 X)) = (∫ X in Ioi (0:ℝ), (v0' X ^ 2 + q0 X ^ 2)) - ∫ X in Ioi (0:ℝ), q0 X := by
    rw [← integral_sub i0 integral_q0.1]
    apply integral_congr_ae; refine Eventually.of_forall fun X => ?_
    simp only; unfold q0; ring
  rw [h1, integral_q0.2] at h2; linarith

/-- exact expansion about the minimiser -/
theorem JC0_eq (U : LayV) : JC0 U = C0 + ∫ X in Ioi (0:ℝ), (‖U.q X - v0' X‖ ^ 2 + ‖(X : ℂ) * (U.v X - v0 X)‖ ^ 2) := by
  obtain ⟨m1, m2⟩ := v0_mem
  have mb := U.hq.sub m1
  have ev : ∀ X, 0 ≤ X → ∫ t in (0:ℝ)..X, (U.q t - v0' t) = U.v X - v0 X := fun X hX => by
    rw [v0_cast]; exact intervalIntegral.integral_sub (intInt_of_memLp U.hq le_rfl hX) (intInt_of_memLp m1 le_rfl hX)
  have mw : MemLp (fun X : ℝ => (X : ℂ) * ∫ t in (0:ℝ)..X, (U.q t - v0' t)) 2 μp := by
    refine (memLp_congr_ae (ae_μp fun X hX => ?_)).1 (m2.sub U.hw)
    simp only [Pi.sub_apply]
    rw [ev X hX.le]; unfold q0 LayV.v; push_cast; ring
  obtain ⟨c1, c2⟩ := lay_cross mb mw
  have mw' : MemLp (fun X : ℝ => (X : ℂ) * (U.v X - v0 X)) 2 μp := (memLp_congr_ae (ae_μp fun X hX => by rw [ev X hX.le])).1 mw
  have i1 : IntegrableOn (fun X => v0' X ^ 2 + q0 X ^ 2) (Ioi 0) := by
    refine ((sq_intA m1).add (sq_intA m2)).congr (Eventually.of_forall fun X => ?_)
    simp only [Pi.add_apply]; rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have i3 := (sq_intA mb).add (sq_intA mw')
  have key : ∀ X > 0, ‖U.q X‖ ^ 2 + ‖(1 : ℂ) - X * U.v X‖ ^ 2 = (v0' X ^ 2 + q0 X ^ 2) +
      (2 * ((v0' X : ℂ) * (U.q X - v0' X) - q0 X * (X * ∫ t in (0:ℝ)..X, (U.q t - v0' t))).re) +
      (‖U.q X - v0' X‖ ^ 2 + ‖(X : ℂ) * (U.v X - v0 X)‖ ^ 2) := fun X hX => by
    rw [ev X hX.le]
    unfold q0
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.one_re, Complex.one_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  unfold JC0
  rw [setIntegral_congr_fun measurableSet_Ioi (fun X (hX : X ∈ Ioi (0:ℝ)) => key X hX)]
  refine (integral_add (i1.add (c1.re.const_mul 2)) i3).trans ?_
  congr 1
  refine (integral_add i1 (c1.re.const_mul 2)).trans ?_
  rw [lay_self, integral_const_mul]
  have := integral_re c1
  rw [c2] at this
  simp only [RCLike.re_to_complex, Complex.zero_re] at this
  simp only [RCLike.re_to_complex]
  rw [this, mul_zero, add_zero]

/-- the function `v_R = θ_R v₀ + (1-θ_R)/X`, equal to `1/X` for `X ≥ 2R` -/
def vcut (R X : ℝ) : ℝ := v0 X + (1 - thR R X) * q0 X / X
def vcut' (R X : ℝ) : ℝ := v0' X + (-thR' R X * q0 X / X + (1 - thR R X) * ((-v0 X - X * v0' X) / X - q0 X / X ^ 2))

theorem vcut_deriv {R : ℝ} (hR : 0 < R) (X : ℝ) : HasDerivAt (vcut R) (vcut' R X) X := by
  rcases lt_or_ge X R with h | h
  · -- near such points `v_R = v₀`
    have e : vcut R =ᶠ[𝓝 X] v0 := by
      filter_upwards [Iio_mem_nhds h] with Y hY
      unfold vcut; rw [thR_one hR (le_of_lt hY)]; ring
    have : vcut' R X = v0' X := by unfold vcut'; rw [thR_one hR h.le, thR'_out hR h]; ring
    rw [this]; exact (v0_hasDerivAt X).congr_of_eventuallyEq e
  · have hX : 0 < X := hR.trans_le h
    have h1 : HasDerivAt q0 (-v0 X - X * v0' X) X :=
      (((hasDerivAt_id' X).fun_mul (v0_hasDerivAt X)).const_sub 1).congr_deriv (by ring)
    exact ((v0_hasDerivAt X).fun_add ((((thR_deriv R X).const_sub 1).fun_mul h1).fun_div (hasDerivAt_id' X) hX.ne')).congr_deriv
      (by unfold vcut'; field_simp; ring)

theorem vcut_eq {R : ℝ} (X : ℝ) (hX : 0 < X) : 1 - X * vcut R X = thR R X * q0 X := by
  unfold vcut; field_simp; unfold q0; ring

theorem vcut_far {R X : ℝ} (hR : 0 < R) (h : 2 * R ≤ X) : X * vcut R X = 1 := by
  have := vcut_eq (R := R) X (by linarith)
  rw [thR_zero hR h] at this; linarith

/-- the deviation of `v_R'` is `O(1/X²)` beyond `R`, and vanishes before -/
theorem vcut'_dev : ∃ K, 0 < K ∧ ∀ R ≥ 1, ∀ X > 0, |vcut' R X - v0' X| ≤ (Ici R).indicator (fun _ => K / X ^ 2) X := by
  obtain ⟨M, hM, hM'⟩ := sT'_bdd
  have hm := m0_nonneg
  set K0 := 50 + 50 * m0 with hK0
  have hK00 : 0 < K0 := by positivity
  refine ⟨2 * M * K0 + 3 * K0, by positivity, fun R hR X hX => ?_⟩
  have hR0 : 0 < R := by linarith
  by_cases h : R ≤ X
  · rw [indicator_of_mem (mem_Ici.2 h)]
    have hX1 : 1 ≤ X := hR.trans h
    have a1 : |v0 X| ≤ K0 / X := by
      have := v0_bound X; rw [abs_of_pos hX] at this
      rw [le_div_iff₀ hX]; nlinarith [abs_nonneg (v0 X)]
    have a2 : |v0' X| ≤ K0 / X ^ 2 := by
      have := v0'_bound X
      rw [le_div_iff₀ (by positivity)]; nlinarith [abs_nonneg (v0' X)]
    have a3 : |q0 X| ≤ K0 / X ^ 2 := by
      have := q0_bound X
      rw [le_div_iff₀ (by positivity)]; nlinarith [abs_nonneg (q0 X)]
    have a4 := thR'_le hM' hR0 hX
    obtain ⟨b1, b2⟩ := thR_mem R X
    have a5 : |1 - thR R X| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have e : vcut' R X - v0' X = -thR' R X * q0 X / X + (1 - thR R X) * ((-v0 X - X * v0' X) / X - q0 X / X ^ 2) := by unfold vcut'; ring
    have c1 : |-thR' R X * q0 X / X| ≤ 2 * M * K0 / X ^ 2 := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos hX]
      calc _ ≤ 2 * M / X * (K0 / X ^ 2) / X := by gcongr
        _ = 2 * M * K0 / X ^ 2 * (1 / X ^ 2) := by field_simp
        _ ≤ 2 * M * K0 / X ^ 2 * 1 := by gcongr; rw [div_le_one (by positivity)]; nlinarith
        _ = _ := mul_one _
    have c2 : |(-v0 X - X * v0' X) / X - q0 X / X ^ 2| ≤ 3 * K0 / X ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_div, abs_of_pos hX, abs_of_pos (by positivity : 0 < X ^ 2)]
      have d1 : |-v0 X - X * v0' X| ≤ K0 / X + X * (K0 / X ^ 2) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_pos hX]; gcongr
      calc _ ≤ (K0 / X + X * (K0 / X ^ 2)) / X + K0 / X ^ 2 / X ^ 2 := by gcongr
        _ = 2 * K0 / X ^ 2 + K0 / X ^ 2 * (1 / X ^ 2) := by field_simp; ring
        _ ≤ 2 * K0 / X ^ 2 + K0 / X ^ 2 * 1 := by gcongr; rw [div_le_one (by positivity)]; nlinarith
        _ = _ := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc _ ≤ 2 * M * K0 / X ^ 2 + 1 * (3 * K0 / X ^ 2) := by gcongr
      _ = _ := by ring
  · rw [indicator_of_notMem (by simpa using h)]
    push Not at h
    unfold vcut'; rw [thR_one hR0 h.le, thR'_out hR0 h]; simp

theorem vcut'_meas {R : ℝ} (hR : 0 < R) : ContinuousOn (vcut' R) (Ioi 0) := by
  have h1 : ContinuousOn (fun X : ℝ => X⁻¹) (Ioi 0) := continuousOn_inv₀.mono fun X hX => (ne_of_gt hX)
  have h2 : ContinuousOn (fun X : ℝ => (X ^ 2)⁻¹) (Ioi 0) := (continuous_pow 2).continuousOn.inv₀ fun X hX => pow_ne_zero 2 (ne_of_gt hX)
  unfold vcut'
  simp only [div_eq_mul_inv]
  exact v0'_continuous.continuousOn.add ((((thR'_cont R).neg.mul q0_continuous).continuousOn.mul h1).add
    ((continuous_const.sub (thR_cont R)).continuousOn.mul (((v0_continuous.neg.sub (continuous_id.mul v0'_continuous)).continuousOn.mul h1).sub
      (q0_continuous.continuousOn.mul h2))))

theorem tail_sq (K : ℝ) {R : ℝ} (hR : 0 < R) : IntegrableOn ((Ici R).indicator fun X : ℝ => (K / X ^ 2) ^ 2) (Ioi 0) ∧
    ∫ X in Ioi (0:ℝ), (Ici R).indicator (fun X : ℝ => (K / X ^ 2) ^ 2) X = K ^ 2 / (3 * R ^ 3) := by
  have e : ∀ X ∈ Ioi R, (K / X ^ 2) ^ 2 = K ^ 2 * X ^ (-4:ℝ) := fun X hX => by
    have hX0 : 0 < X := hR.trans hX
    rw [Real.rpow_neg hX0.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]; field_simp
  have i1 : IntegrableOn (fun X : ℝ => (K / X ^ 2) ^ 2) (Ioi R) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-4:ℝ) < -1) hR).const_mul (K ^ 2)) (fun X hX => (e X hX).symm) measurableSet_Ioi
  have i2 : IntegrableOn (fun X : ℝ => (K / X ^ 2) ^ 2) (Ici R) := (integrableOn_Ici_iff_integrableOn_Ioi).2 i1
  have hs : Ici R ⊆ Ioi (0:ℝ) := fun X hX => hR.trans_le hX
  constructor
  · exact ((integrable_indicator_iff measurableSet_Ici).2 i2).integrableOn
  · rw [setIntegral_indicator measurableSet_Ici, inter_eq_self_of_subset_right hs, integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hR]
    rw [show (-4:ℝ) + 1 = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
    push_cast; field_simp

theorem vcut'_cont {R : ℝ} (hR : 0 < R) : Continuous (vcut' R) := by
  rw [continuous_iff_continuousAt]
  intro X
  rcases lt_or_ge X R with h | h
  · refine v0'_continuous.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds h] with Y hY
    unfold vcut'; rw [thR_one hR (le_of_lt hY), thR'_out hR hY]; ring
  · exact (vcut'_meas hR).continuousAt (Ioi_mem_nhds (hR.trans_le h))

theorem vcut_cast {R : ℝ} (hR : 0 < R) (X : ℝ) : (vcut R X : ℂ) = ∫ t in (0:ℝ)..X, (vcut' R t : ℂ) := by
  have := prim_cast (vcut_deriv hR) (vcut'_cont hR) X
  have h0 : vcut R 0 = 0 := by unfold vcut; rw [v0_zero]; simp
  rwa [h0, Complex.ofReal_zero, zero_add] at this

theorem q0_far : ∃ K, 0 < K ∧ ∀ X > 0, |q0 X| ≤ K / X ^ 2 := by
  have := m0_nonneg
  refine ⟨20 + 20 * m0, by positivity, fun X hX => ?_⟩
  have := q0_bound X
  rw [le_div_iff₀ (by positivity)]; nlinarith [abs_nonneg (q0 X)]

/-- **Lemma 3.4**: `C₀ = πΓ(3/4)/Γ(1/4)` is the minimum of `∫(|v'|² + |1-Xv|²)` over `v ∈ H¹_loc[0,∞)`, `v(0) = 0` (functions for which
the integral is infinite do not matter), and the limit of the values on functions with `Xv = 1` for large `X`. -/
theorem Lem34 : IsLeast (range JC0) (Real.pi * Real.Gamma (3/4) / Real.Gamma (1/4)) ∧
    ∀ ε > 0, ∃ U : LayV, (∃ X0, ∀ X ≥ X0, X * U.v X = 1) ∧ JC0 U ≤ Real.pi * Real.Gamma (3/4) / Real.Gamma (1/4) + ε := by
  change IsLeast (range JC0) C0 ∧ ∀ ε > 0, ∃ U : LayV, (∃ X0, ∀ X ≥ X0, X * U.v X = 1) ∧ JC0 U ≤ C0 + ε
  obtain ⟨m1, m2⟩ := v0_mem
  refine ⟨⟨?_, ?_⟩, fun ε hε => ?_⟩
  · have e : ∀ X : ℝ, (1 : ℂ) - X * ∫ t in (0:ℝ)..X, (v0' t : ℂ) = q0 X := fun X => by rw [← v0_cast]; unfold q0; push_cast; ring
    refine ⟨⟨fun X => v0' X, m1, by simp_rw [e]; exact m2⟩, ?_⟩
    rw [JC0_eq]
    have : ∀ X : ℝ, LayV.v ⟨fun X => v0' X, m1, by simp_rw [e]; exact m2⟩ X = v0 X := fun X => (v0_cast X).symm
    simp [this]
  · rintro _ ⟨U, rfl⟩
    rw [JC0_eq]
    have : 0 ≤ ∫ X in Ioi (0:ℝ), (‖U.q X - v0' X‖ ^ 2 + ‖(X : ℂ) * (U.v X - v0 X)‖ ^ 2) := integral_nonneg fun X => by positivity
    linarith
  · obtain ⟨K1, hK1, h1⟩ := vcut'_dev
    obtain ⟨K2, hK2, h2⟩ := q0_far
    set R := max 1 ((K1 ^ 2 + K2 ^ 2) / ε) with hR
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR0 : 0 < R := by linarith
    have hRε : (K1 ^ 2 + K2 ^ 2) ≤ ε * R := by have := le_max_right 1 ((K1 ^ 2 + K2 ^ 2) / ε); rw [← hR, div_le_iff₀ hε] at this; linarith
    obtain ⟨i1, j1⟩ := tail_sq K1 hR0
    obtain ⟨i2, j2⟩ := tail_sq K2 hR0
    have d1 : ∀ X > 0, ‖(vcut' R X : ℂ) - v0' X‖ ^ 2 ≤ (Ici R).indicator (fun X : ℝ => (K1 / X ^ 2) ^ 2) X := fun X hX => by
      have := h1 R hR1 X hX
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      by_cases h : X ∈ Ici R
      · rw [indicator_of_mem h] at this ⊢; gcongr
      · rw [indicator_of_notMem h] at this ⊢
        have := le_antisymm this (abs_nonneg _); rw [this]; norm_num
    have d2 : ∀ X : ℝ, X > 0 → ‖(X : ℂ) * (vcut R X - v0 X)‖ ^ 2 ≤ (Ici R).indicator (fun X : ℝ => (K2 / X ^ 2) ^ 2) X := fun X hX => by
      have e : (X : ℂ) * (vcut R X - v0 X) = (((1 - thR R X) * q0 X : ℝ) : ℂ) := by
        have : X * (vcut R X - v0 X) = (1 - thR R X) * q0 X := by unfold vcut; field_simp; ring
        rw [← this]; push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      by_cases h : X ∈ Ici R
      · rw [indicator_of_mem h]
        obtain ⟨b1, b2⟩ := thR_mem R X
        have : |(1 - thR R X) * q0 X| ≤ 1 * (K2 / X ^ 2) := by
          rw [abs_mul]; gcongr
          · rw [abs_le]; constructor <;> linarith
          · exact h2 X hX
        rw [one_mul] at this; gcongr
      · rw [indicator_of_notMem h, thR_one hR0 (le_of_lt (by simpa using h))]; simp
    have mdev : MemLp (fun X => (vcut' R X : ℂ) - v0' X) 2 μp := by
      refine (memLp_two_iff_integrable_sq_norm ((Complex.continuous_ofReal.comp (vcut'_cont hR0)).sub (Complex.continuous_ofReal.comp v0'_continuous)).aestronglyMeasurable).2 ?_
      refine Integrable.mono' i1 (((Complex.continuous_ofReal.comp (vcut'_cont hR0)).sub (Complex.continuous_ofReal.comp v0'_continuous)).norm.pow 2).aestronglyMeasurable (ae_μp fun X hX => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact d1 X hX
    have mq : MemLp (fun X => (vcut' R X : ℂ)) 2 μp := by
      refine (memLp_congr_ae (Eventually.of_forall fun X => ?_)).1 (mdev.add m1)
      simp
    have mw : MemLp (fun X : ℝ => (1 : ℂ) - X * ∫ t in (0:ℝ)..X, (vcut' R t : ℂ)) 2 μp := by
      have : MemLp (fun X : ℝ => ((thR R X * q0 X : ℝ) : ℂ)) 2 μp := by
        have hm := m0_nonneg
        refine memLp_of_bound (K := 2 * (20 + 20 * m0)) ((thR_cont R).mul q0_continuous) fun X hX => ?_
        obtain ⟨b1, b2⟩ := thR_mem R X
        have h3 := q0_bound X
        rw [abs_mul, abs_of_nonneg b1]
        calc _ ≤ (1 + X) * (1 * |q0 X|) := by gcongr
          _ ≤ (2 * (1 + X ^ 2)) * |q0 X| := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (X - 1)]) (abs_nonneg _)
          _ ≤ _ := by linarith
      refine (memLp_congr_ae (ae_μp fun X hX => ?_)).1 this
      rw [← vcut_cast hR0, ← vcut_eq X hX]; push_cast; ring
    refine ⟨⟨fun X => vcut' R X, mq, mw⟩, ⟨2 * R, fun X hX => ?_⟩, ?_⟩
    · unfold LayV.v; rw [← vcut_cast hR0]
      have := vcut_far hR0 hX; exact_mod_cast this
    · rw [JC0_eq]
      have hv : ∀ X, LayV.v ⟨fun X => vcut' R X, mq, mw⟩ X = vcut R X := fun X => (vcut_cast hR0 X).symm
      simp only [hv]
      have : ∫ X in Ioi (0:ℝ), (‖(vcut' R X : ℂ) - v0' X‖ ^ 2 + ‖(X : ℂ) * (vcut R X - v0 X)‖ ^ 2) ≤ K1 ^ 2 / (3 * R ^ 3) + K2 ^ 2 / (3 * R ^ 3) := by
        rw [← j1, ← j2, ← integral_add i1 i2]
        refine integral_mono_of_nonneg (Eventually.of_forall fun X => by positivity) (i1.add i2) (ae_μp fun X hX => ?_)
        exact add_le_add (d1 X hX) (d2 X hX)
      have h3 : K1 ^ 2 / (3 * R ^ 3) + K2 ^ 2 / (3 * R ^ 3) ≤ ε := by
        rw [← add_div, div_le_iff₀ (by positivity)]
        have : R ≤ 3 * R ^ 3 := by nlinarith [mul_le_mul hR1 hR1 zero_le_one hR0.le, mul_pos hR0 hR0, pow_pos hR0 3]
        exact hRε.trans (by gcongr)
      linarith

end

end Tearing
