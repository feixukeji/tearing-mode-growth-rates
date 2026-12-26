import Tearing.LW4

/-! # First-order linear equations on the half-line, bounded data -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

theorem H1_int0 (u : H1) {X : ℝ} (hX : 0 ≤ X) : IntervalIntegrable (H1.d u) volume 0 X := L2.intInt _ le_rfl hX

theorem prod_exp (u : H1) (β : ℂ) {X : ℝ} (hX : 0 ≤ X) :
    H1.f u X * Complex.exp (-(β * X)) = H1.f u 0 + ∫ t in (0:ℝ)..X, (H1.d u t - β * H1.f u t) * Complex.exp (-(β * t)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-(β * t))) (-β * Complex.exp (-(β * t))) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => -(β * (t:ℂ))) (-(β * 1)) t := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul β).fun_neg
    convert h1.cexp using 1; ring
  have hc : Continuous fun t : ℝ => -β * Complex.exp (-(β * t)) := by fun_prop
  have he : ∀ y : ℝ, 0 ≤ y → 1 + ∫ t in (0:ℝ)..y, -β * Complex.exp (-(β * t)) = Complex.exp (-(β * y)) := fun y _ => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]; simp
  have h := prim_mul hX (H1_int0 u hX) (hc.intervalIntegrable 0 X) (H1.f u 0) 1
  rw [he X hX, ← H1.f_eq_int u hX, mul_one] at h
  rw [h]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hX] at ht
  change _ * (1 + ∫ t in (0:ℝ)..t, -β * Complex.exp (-(β * t))) + (H1.f u 0 + ∫ t in (0:ℝ)..t, H1.d u t) * _ = _
  rw [he t ht.1, ← H1.f_eq_int u ht.1]; ring

theorem nexp (β : ℂ) (t : ℝ) : ‖Complex.exp (-(β * t))‖ = Real.exp (-(β.re * t)) := by
  rw [Complex.norm_exp]; simp

theorem fo_int {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) {X : ℝ} (hX : x ≤ X) {G : ℝ → ℝ} (hG : IntegrableOn G (Ioi 0)) (hG0 : ∀ y > 0, 0 ≤ G y) {M I : ℝ}
    (hM : 0 ≤ M) (hI : ∫ y in Ioi (0:ℝ), G y ≤ I) {h : ℝ → ℂ} (hh : ∀ᵐ y ∂μp, ‖h y‖ ≤ G y + M) (β : ℂ) (hβ : β.re = r) :
    ‖∫ t in x..X, h t * Complex.exp (-(β * t))‖ ≤ Real.exp (-(r * x)) * (I + M / r) := by
  have i1 := (exp_int r hr x).1
  have hsub : Ioc x X ⊆ Ioi 0 := fun y hy => lt_of_le_of_lt hx hy.1
  have iG : IntegrableOn G (Ioc x X) := hG.mono_set hsub
  have i2 : IntegrableOn (fun t => Real.exp (-(r * x)) * G t + M * Real.exp (-(r * t))) (Ioc x X) :=
    (iG.const_mul _).add ((i1.mono_set Ioc_subset_Ioi_self).const_mul _)
  rw [intervalIntegral.integral_of_le hX]
  have hae : ∀ᵐ t ∂volume.restrict (Ioc x X), ‖h t * Complex.exp (-(β * t))‖ ≤ Real.exp (-(r * x)) * G t + M * Real.exp (-(r * t)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hh, ae_restrict_mem measurableSet_Ioc] with t h1 ht
    rw [norm_mul, nexp, hβ]
    have e1 : Real.exp (-(r * t)) ≤ Real.exp (-(r * x)) := Real.exp_le_exp.2 (by nlinarith [ht.1])
    have := hG0 t (hsub ht)
    calc _ ≤ (G t + M) * Real.exp (-(r * t)) := by gcongr
      _ = Real.exp (-(r * t)) * G t + M * Real.exp (-(r * t)) := by ring
      _ ≤ _ := by gcongr
  refine (norm_integral_le_of_norm_le i2 hae).trans ?_
  rw [integral_add (iG.const_mul _) ((i1.mono_set Ioc_subset_Ioi_self).const_mul _), integral_const_mul, integral_const_mul]
  have a1 : ∫ t in Ioc x X, G t ≤ I := by
    refine le_trans ?_ hI
    exact setIntegral_mono_set hG ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => hG0 y hy) (sub_ae hsub)
  have a2 : ∫ t in Ioc x X, Real.exp (-(r * t)) ≤ Real.exp (-(r * x)) / r := by
    rw [← (exp_int r hr x).2]
    exact setIntegral_mono_set i1 (Eventually.of_forall fun y => (Real.exp_pos _).le) (sub_ae Ioc_subset_Ioi_self)
  calc _ ≤ Real.exp (-(r * x)) * I + M * (Real.exp (-(r * x)) / r) := by gcongr
    _ = _ := by ring

/-- `u' = βu + h`, `Re β > 0`, `u → 0`: `|u| ≤ I + M/Re β` -/
theorem fo1 {u : H1} {β : ℂ} (hr : 0 < β.re) {h : ℝ → ℂ} (e : ∀ᵐ x ∂μp, H1.d u x = β * H1.f u x + h x)
    {G : ℝ → ℝ} (hG : IntegrableOn G (Ioi 0)) (hG0 : ∀ y > 0, 0 ≤ G y) {M I : ℝ}
    (hM : 0 ≤ M) (hI : ∫ y in Ioi (0:ℝ), G y ≤ I) (hh : ∀ᵐ y ∂μp, ‖h y‖ ≤ G y + M) {x : ℝ} (hx : 0 ≤ x) :
    ‖H1.f u x‖ ≤ I + M / β.re := by
  have hc : ∀ X, x ≤ X → Real.exp (-(β.re * x)) * ‖H1.f u x‖ ≤ ‖H1.f u X‖ * Real.exp (-(β.re * X)) + Real.exp (-(β.re * x)) * (I + M / β.re) := by
    intro X hX
    have h1 := prod_exp u β (hx.trans hX)
    have h2 := prod_exp u β hx
    have ii : ∀ y, 0 ≤ y → IntervalIntegrable (fun t => (H1.d u t - β * H1.f u t) * Complex.exp (-(β * t))) volume 0 y := fun y hy => by
      refine IntervalIntegrable.mul_continuousOn ?_ (by fun_prop)
      exact (H1_int0 u hy).sub (((H1.f_continuous u).const_mul β).intervalIntegrable _ _)
    have h3 : H1.f u X * Complex.exp (-(β * X)) - H1.f u x * Complex.exp (-(β * x)) = ∫ t in x..X, h t * Complex.exp (-(β * t)) := by
      rw [h1, h2, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (ii X (hx.trans hX)) (ii x hx)]
      rw [intervalIntegral.integral_of_le hX, intervalIntegral.integral_of_le hX]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have := (ae_restrict_iff' measurableSet_Ioi).1 e
      filter_upwards [this] with t ht hm
      rw [ht (lt_of_le_of_lt hx hm.1)]; ring
    have h4 := fo_int hr hx hX hG hG0 hM hI hh β rfl
    rw [← h3] at h4
    have h5 : ‖H1.f u x * Complex.exp (-(β * x))‖ ≤ ‖H1.f u X * Complex.exp (-(β * X))‖ + ‖H1.f u X * Complex.exp (-(β * X)) - H1.f u x * Complex.exp (-(β * x))‖ := by
      have := norm_sub_le (H1.f u X * Complex.exp (-(β * X))) (H1.f u X * Complex.exp (-(β * X)) - H1.f u x * Complex.exp (-(β * x)))
      rwa [sub_sub_cancel] at this
    rw [norm_mul, norm_mul, nexp, nexp] at h5
    linarith
  have ht : Tendsto (fun X => ‖H1.f u X‖ * Real.exp (-(β.re * X)) + Real.exp (-(β.re * x)) * (I + M / β.re)) atTop
      (𝓝 (0 * 0 + Real.exp (-(β.re * x)) * (I + M / β.re))) := by
    refine Tendsto.add (Tendsto.mul ?_ ?_) tendsto_const_nhds
    · simpa using (H1.f_tendsto u).norm
    · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  have := ge_of_tendsto ht ((eventually_ge_atTop x).mono hc)
  rw [zero_mul, zero_add] at this
  exact le_of_mul_le_mul_left this (Real.exp_pos _)

/-- `u' = -βu + h`, `Re β > 0`: `|u| ≤ |u(0)| + I + M/Re β` -/
theorem fo2 {u : H1} {β : ℂ} (hr : 0 < β.re) {h : ℝ → ℂ} (e : ∀ᵐ x ∂μp, H1.d u x = -(β * H1.f u x) + h x)
    {G : ℝ → ℝ} (hG : IntegrableOn G (Ioi 0)) (hG0 : ∀ y > 0, 0 ≤ G y) {M I : ℝ}
    (hM : 0 ≤ M) (hI : ∫ y in Ioi (0:ℝ), G y ≤ I) (hh : ∀ᵐ y ∂μp, ‖h y‖ ≤ G y + M) {x : ℝ} (hx : 0 ≤ x) :
    ‖H1.f u x‖ ≤ ‖H1.f u 0‖ + I + M / β.re := by
  have h1 := prod_exp u (-β) hx
  have hsub : Ioc 0 x ⊆ Ioi 0 := fun y hy => hy.1
  set r := β.re with hrd
  have h2 : ∫ t in (0:ℝ)..x, (H1.d u t - -β * H1.f u t) * Complex.exp (-(-β * t)) = ∫ t in (0:ℝ)..x, h t * Complex.exp (-(-β * t)) := by
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have := (ae_restrict_iff' measurableSet_Ioi).1 e
    filter_upwards [this] with t ht hm
    rw [ht hm.1]; ring
  rw [h2] at h1
  have iE : ∀ y, IntervalIntegrable (fun t => Real.exp (r * t)) volume 0 y := fun y => (by fun_prop : Continuous fun t => Real.exp (r * t)).intervalIntegrable _ _
  have eE : ∫ t in (0:ℝ)..x, Real.exp (r * t) ≤ Real.exp (r * x) / r := by
    have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (fun t => Real.exp (r * t) / r) (Real.exp (r * t)) t := fun t _ => by
      have h1 : HasDerivAt (fun t => r * t) (r * 1) t := (hasDerivAt_id t).const_mul r
      convert h1.exp.div_const r using 1; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (iE x)]
    have : 0 ≤ Real.exp (r * 0) / r := by positivity
    linarith
  have iG : IntegrableOn G (Ioc 0 x) := hG.mono_set hsub
  have i3 : IntegrableOn (fun t => Real.exp (r * t)) (Ioc 0 x) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 (iE x)
  have h3 : ‖∫ t in (0:ℝ)..x, h t * Complex.exp (-(-β * t))‖ ≤ Real.exp (r * x) * (I + M / r) := by
    rw [intervalIntegral.integral_of_le hx]
    have i2 : IntegrableOn (fun t => Real.exp (r * x) * G t + M * Real.exp (r * t)) (Ioc 0 x) := (iG.const_mul _).add (i3.const_mul _)
    have hae : ∀ᵐ t ∂volume.restrict (Ioc 0 x), ‖h t * Complex.exp (-(-β * t))‖ ≤ Real.exp (r * x) * G t + M * Real.exp (r * t) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hh, ae_restrict_mem measurableSet_Ioc] with t h1 ht
      rw [norm_mul, nexp, Complex.neg_re, ← hrd, neg_mul, neg_neg]
      have e1 : Real.exp (r * t) ≤ Real.exp (r * x) := Real.exp_le_exp.2 (by nlinarith [ht.2])
      have := hG0 t ht.1
      calc _ ≤ (G t + M) * Real.exp (r * t) := by gcongr
        _ = Real.exp (r * t) * G t + M * Real.exp (r * t) := by ring
        _ ≤ _ := by gcongr
    refine (norm_integral_le_of_norm_le i2 hae).trans ?_
    rw [integral_add (iG.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul]
    have a1 : ∫ t in Ioc 0 x, G t ≤ I := by
      refine le_trans ?_ hI
      exact setIntegral_mono_set hG ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => hG0 y hy) (sub_ae hsub)
    rw [intervalIntegral.integral_of_le hx] at eE
    calc _ ≤ Real.exp (r * x) * I + M * (Real.exp (r * x) / r) := by gcongr
      _ = _ := by ring
  have h4 : ‖H1.f u x‖ * Real.exp (r * x) ≤ ‖H1.f u 0‖ + Real.exp (r * x) * (I + M / r) := by
    have h5 := congrArg norm h1
    rw [norm_mul, nexp, Complex.neg_re, ← hrd, neg_mul, neg_neg] at h5
    rw [h5]; exact (norm_add_le _ _).trans (by gcongr)
  have h6 : 1 ≤ Real.exp (r * x) := Real.one_le_exp (by positivity)
  have h7 : ‖H1.f u 0‖ ≤ ‖H1.f u 0‖ * Real.exp (r * x) := le_mul_of_one_le_right (norm_nonneg _) h6
  refine le_of_mul_le_mul_right (a := Real.exp (r * x)) ?_ (Real.exp_pos _)
  linarith

end

end Tearing
