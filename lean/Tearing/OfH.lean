import Tearing.Num2

/-! # Hypothesis (H) implies the quantitative class -/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Tearing

noncomputable section

namespace HypH

variable {F : ℝ → ℝ} {B : ℝ} (h : HypH F B)
include h

theorem d1 (x : ℝ) : HasDerivAt F (deriv F x) x := (h.smooth.differentiable (by simp) x).hasDerivAt
theorem s1 : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.1 h.smooth).2
theorem d2 (x : ℝ) : HasDerivAt (deriv F) (deriv (deriv F) x) x := (h.s1.differentiable (by simp) x).hasDerivAt
theorem s2 : ContDiff ℝ ∞ (deriv (deriv F)) := (contDiff_infty_iff_deriv.1 h.s1).2
theorem d3 (x : ℝ) : HasDerivAt (deriv (deriv F)) (deriv (deriv (deriv F)) x) x := (h.s2.differentiable (by simp) x).hasDerivAt

omit h in
theorem it2 : iteratedDeriv 2 F = deriv (deriv F) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
omit h in
theorem it3 : iteratedDeriv 3 F = deriv (deriv (deriv F)) := by rw [iteratedDeriv_succ, it2]

theorem F_zero : F 0 = 0 := by have := h.odd 0; rw [neg_zero] at this; linarith
theorem even1 (x : ℝ) : deriv F (-x) = deriv F x := by
  have h1 : HasDerivAt (fun y => F (-y)) (-(deriv F (-x))) x := by
    have := hd_comp (g := fun y => -y) (h.d1 (-x)) (hasDerivAt_neg x); convert this using 1; ring
  have h2 : HasDerivAt (fun y => F (-y)) (-(deriv F x)) x := by
    have e : (fun y => F (-y)) = fun y => -F y := funext h.odd
    rw [e]; exact (h.d1 x).neg
  linarith [h1.unique h2]
theorem F2_zero : deriv (deriv F) 0 = 0 := by
  have h1 : HasDerivAt (fun y => deriv F (-y)) (-(deriv (deriv F) (-0))) 0 := by
    have := hd_comp (g := fun y => -y) (h.d2 (-0)) (hasDerivAt_neg 0); convert this using 1; ring
  have h2 : HasDerivAt (fun y => deriv F (-y)) (deriv (deriv F) 0) 0 := by
    have e : (fun y => deriv F (-y)) = deriv F := funext h.even1
    rw [e]; exact h.d2 0
  have := h1.unique h2
  rw [neg_zero] at this; linarith

theorem smono : StrictMonoOn F (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) h.smooth.continuous.continuousOn fun x hx => ?_
  rw [interior_Ici] at hx; exact h.deriv_pos x (le_of_lt hx)
theorem F_pos {x : ℝ} (hx : 0 < x) : 0 < F x := by
  have := h.smono (self_mem_Ici (a := (0:ℝ))) (show x ∈ Ici (0:ℝ) from hx.le) hx
  rwa [h.F_zero] at this
theorem F_le {x : ℝ} (hx : 0 ≤ x) : F x ≤ B :=
  ge_of_tendsto h.lim ((eventually_ge_atTop x).mono fun y hy => h.smono.monotoneOn hx (hx.trans hy) hy)
theorem B_pos : 0 < B := (h.F_pos one_pos).trans_le (h.F_le zero_le_one)

theorem anti1 : AntitoneOn (deriv F) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h.s1.continuous.continuousOn (h.s1.differentiable (by simp)).differentiableOn fun x hx => ?_
  rw [interior_Ici] at hx
  have := h.deriv2_nonpos x (le_of_lt hx); rwa [it2] at this

theorem F1_small {y : ℝ} (hy : 0 < y) : deriv F y ≤ B / y := by
  obtain ⟨t, ht, e⟩ := exists_deriv_eq_slope F hy h.smooth.continuous.continuousOn (h.smooth.differentiable (by simp)).differentiableOn
  have h1 := h.anti1 (show t ∈ Ici (0:ℝ) from ht.1.le) (show y ∈ Ici (0:ℝ) from hy.le) ht.2.le
  rw [e, h.F_zero, sub_zero, sub_zero] at h1
  exact h1.trans (by gcongr; exact h.F_le hy.le)

theorem F1_lim : Tendsto (deriv F) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun y : ℝ => B / y) atTop (𝓝 0)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with y hy; exact (h.deriv_pos y hy).le
  · filter_upwards [eventually_gt_atTop 0] with y hy; exact h.F1_small hy

theorem V_eq {x : ℝ} (hx : 0 < x) : deriv (deriv F) x = -(Vof F x * F x) := by
  have := (h.F_pos hx).ne'
  unfold Vof; rw [if_neg hx.ne', it2]; field_simp

theorem V_even (x : ℝ) : Vof F (-x) = Vof F x := by
  unfold Vof
  by_cases hx : x = 0
  · simp [hx]
  · have hx' : -x ≠ 0 := neg_ne_zero.2 hx
    rw [if_neg hx, if_neg hx', it2, h.odd x]
    have h1 : HasDerivAt (fun y => deriv F (-y)) (-(deriv (deriv F) (-x))) x := by
      have := hd_comp (g := fun y => -y) (h.d2 (-x)) (hasDerivAt_neg x); convert this using 1; ring
    have h2 : HasDerivAt (fun y => deriv F (-y)) (deriv (deriv F) x) x := by
      have e : (fun y => deriv F (-y)) = deriv F := funext h.even1
      rw [e]; exact h.d2 x
    have := h1.unique h2
    rw [show deriv (deriv F) (-x) = -deriv (deriv F) x by linarith, neg_div_neg_eq]

theorem V_cont : Continuous (Vof F) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · rw [hx]
    have hb := (h.deriv_pos 0 le_rfl).ne'
    have e0 : Vof F 0 = -deriv (deriv (deriv F)) 0 / deriv F 0 := by unfold Vof; rw [if_pos rfl, it3]
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, e0]
    have t1 := (hasDerivAt_iff_tendsto_slope.1 (h.d3 0)).neg.div (hasDerivAt_iff_tendsto_slope.1 (h.d1 0)) hb
    refine t1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : y ≠ 0 := hy
    simp only [Pi.div_apply]
    rw [slope_def_field, slope_def_field, h.F2_zero, h.F_zero]
    unfold Vof; rw [if_neg hy, it2]
    simp only [sub_zero]
    rw [← neg_div, div_div_div_cancel_right₀ hy]
  · have hF : F x ≠ 0 := by
      rcases lt_or_gt_of_ne hx with h1 | h1
      · have := h.F_pos (neg_pos.2 h1); rw [h.odd] at this; linarith
      · exact (h.F_pos h1).ne'
    have : ContinuousAt (fun y => -deriv (deriv F) y / F y) x := h.s2.continuous.continuousAt.neg.div h.smooth.continuous.continuousAt hF
    refine this.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    unfold Vof; rw [if_neg hy, it2]

theorem V_diff {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (Vof F) x := by
  have h1 : DifferentiableAt ℝ (fun y => -deriv (deriv F) y / F y) x :=
    ((h.d3 x).differentiableAt.neg).div (h.d1 x).differentiableAt (h.F_pos hx).ne'
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx.ne'] with y hy
  unfold Vof; rw [if_neg hy, it2]

theorem V_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Vof F x := by
  have h1 : ∀ y, 0 < y → 0 ≤ Vof F y := fun y hy => by
    have h2 := h.deriv2_nonpos y hy.le
    have h3 := h.F_pos hy
    unfold Vof; rw [if_neg hy.ne']; exact div_nonneg (by linarith) h3.le
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]
    refine ge_of_tendsto (h.V_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto (Vof F) (𝓝[>] 0) _) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy; exact h1 y hy
  · exact h1 x h0

/-- the profile of class `Prof` given by (H) -/
theorem exists_prof : ∃ (c C : ℝ) (P : Prof c C), P.F = F ∧ P.F1 = deriv F ∧ P.V = Vof F ∧ P.b = deriv F 0 ∧ P.B = B ∧ P.Mono ∧
    ∃ L, 0 ≤ L ∧ ∀ x, 0 < x → |P.V x - P.V 0| ≤ L * x := by
  obtain ⟨C0, c0, hC0, hc0, hdec⟩ := h.decay
  have hB := h.B_pos
  have hb := h.deriv_pos 0 le_rfl
  have hF1 := h.F_pos one_pos
  have dV : ∀ x, 0 ≤ x → |Vof F x| ≤ C0 * Real.exp (-(c0 * x)) := fun x hx => by
    have := hdec x; rw [abs_of_nonneg hx, neg_mul] at this
    linarith [abs_nonneg (deriv (Vof F) x)]
  -- decay of `F'`
  have dF1 : ∀ x, 0 ≤ x → |deriv F x| ≤ C0 * B / c0 * Real.exp (-(c0 * x)) := fun x hx => by
    rw [abs_of_pos (h.deriv_pos x hx)]
    -- `F' - (C₀B/c₀)e^{-c₀x}` is nondecreasing and tends to `0`
    have hm : MonotoneOn (fun x => deriv F x - C0 * B / c0 * Real.exp (-(c0 * x))) (Ici 0) := by
      have hd : ∀ x : ℝ, HasDerivAt (fun x => deriv F x - C0 * B / c0 * Real.exp (-(c0 * x))) (deriv (deriv F) x - C0 * B / c0 * (-c0 * Real.exp (-(c0 * x)))) x :=
        fun x => (h.d2 x).sub ((hexp c0 x).const_mul _)
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      have ht : 0 < t := ht
      rw [(hd t).deriv, h.V_eq ht]
      have h1 := (le_abs_self _).trans (dV t ht.le)
      have h2 := h.F_le ht.le; have h3 := h.F_pos ht
      have h4 := Real.exp_pos (-(c0 * t))
      have h5 : Vof F t * F t ≤ C0 * Real.exp (-(c0 * t)) * B := by
        calc _ ≤ C0 * Real.exp (-(c0 * t)) * F t := by gcongr
          _ ≤ _ := by gcongr
      have e : C0 * B / c0 * (-c0 * Real.exp (-(c0 * t))) = -(C0 * Real.exp (-(c0 * t)) * B) := by field_simp
      rw [e]; linarith
    have hl : Tendsto (fun x => deriv F x - C0 * B / c0 * Real.exp (-(c0 * x))) atTop (𝓝 (0 - C0 * B / c0 * 0)) := by
      refine h.F1_lim.sub (Tendsto.const_mul _ ?_)
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc0)
    have := ge_of_tendsto hl ((eventually_ge_atTop x).mono fun y hy => hm hx (hx.trans hy) hy)
    simp only [mul_zero, sub_zero] at this; linarith
  have dFB : ∀ x, 0 ≤ x → |F x - B| ≤ C0 * B / c0 / c0 * Real.exp (-(c0 * x)) := fun x hx => by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [h.F_le hx])]
    have hm : AntitoneOn (fun x => F x + C0 * B / c0 / c0 * Real.exp (-(c0 * x))) (Ici 0) := by
      have hd : ∀ x : ℝ, HasDerivAt (fun x => F x + C0 * B / c0 / c0 * Real.exp (-(c0 * x))) (deriv F x + C0 * B / c0 / c0 * (-c0 * Real.exp (-(c0 * x)))) x :=
        fun x => (h.d1 x).add ((hexp c0 x).const_mul _)
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      have ht : 0 < t := ht
      rw [(hd t).deriv]
      have h1 := (le_abs_self _).trans (dF1 t ht.le)
      have e : C0 * B / c0 / c0 * (-c0 * Real.exp (-(c0 * t))) = -(C0 * B / c0 * Real.exp (-(c0 * t))) := by field_simp
      rw [e]; linarith
    have hl : Tendsto (fun x => F x + C0 * B / c0 / c0 * Real.exp (-(c0 * x))) atTop (𝓝 (B + C0 * B / c0 / c0 * 0)) := by
      refine h.lim.add (Tendsto.const_mul _ ?_)
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc0)
    have := le_of_tendsto hl ((eventually_ge_atTop x).mono fun y hy => hm hx (hx.trans hy) hy)
    simp only [mul_zero, add_zero] at this; linarith
  set c := min (min c0 1) (min (deriv F 0) (F 1)) with hc
  set C := max (max 1 B) (max C0 (max (C0 * B / c0) (C0 * B / c0 / c0))) with hC
  have hcp : 0 < c := lt_min (lt_min hc0 one_pos) (lt_min hb hF1)
  have c1 : c ≤ c0 := (min_le_left _ _).trans (min_le_left _ _)
  have c2 : c ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have c3 : c ≤ deriv F 0 := (min_le_right _ _).trans (min_le_left _ _)
  have c4 : c ≤ F 1 := (min_le_right _ _).trans (min_le_right _ _)
  have C1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have C2 : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have C3 : C0 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have C4 : C0 * B / c0 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have C5 : C0 * B / c0 / c0 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hexpl : ∀ x, 0 ≤ x → Real.exp (-(c0 * x)) ≤ Real.exp (-(c * x)) := fun x hx => Real.exp_le_exp.2 (by nlinarith)
  have hconc : ConcaveOn ℝ (Ici 0) F := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) h.smooth.continuous.continuousOn (h.smooth.differentiable (by simp)).differentiableOn ?_
    exact h.anti1.mono interior_subset
  let P : Prof c C :=
    { F := F, F1 := deriv F, V := Vof F, b := deriv F 0, B := B
      F_cont := h.smooth.continuous, F1_cont := h.s1.continuous, V_cont := h.V_cont
      F0 := h.F_zero, F1_0 := rfl
      hF := fun x _ => h.d1 x
      hF1 := fun x hx => by rw [← h.V_eq hx]; exact h.d2 x
      c_pos := hcp, c_le := c2, C_ge := C1, b_ge := c3
      F_ge := fun x hx => by
        rcases le_total x 1 with h1 | h1
        · rw [min_eq_left h1]
          have := hconc.2 (mem_Ici.2 (zero_le_one (α := ℝ))) (self_mem_Ici (a := (0:ℝ))) hx (sub_nonneg.2 h1) (by ring)
          simp only [smul_eq_mul, mul_one, mul_zero, add_zero, h.F_zero] at this
          nlinarith
        · rw [min_eq_right h1, mul_one]
          exact c4.trans (h.smono.monotoneOn (mem_Ici.2 (zero_le_one (α := ℝ))) (show x ∈ Ici (0:ℝ) from hx) h1)
      F_le := fun x hx => (h.F_le hx).trans C2
      F_lim := fun x hx => (dFB x hx).trans (by gcongr ?_ * ?_; exact hexpl x hx)
      F1_dec := fun x hx => (dF1 x hx).trans (by gcongr ?_ * ?_; exact hexpl x hx)
      V_dec := fun x hx => (dV x hx).trans (by gcongr ?_ * ?_; exact hexpl x hx) }
  refine ⟨c, C, P, rfl, rfl, rfl, rfl, rfl, ⟨h.deriv_pos, fun x hx => h.V_nonneg hx⟩, C0, hC0.le, fun x hx => ?_⟩
  change |Vof F x - Vof F 0| ≤ C0 * x
  obtain ⟨t, ht, e⟩ := exists_deriv_eq_slope (Vof F) hx h.V_cont.continuousOn (fun t ht => (h.V_diff ht.1).differentiableWithinAt)
  have h1 : |deriv (Vof F) t| ≤ C0 := by
    have := hdec t
    have h2 : Real.exp (-c0 * |t|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
    have h3 := mul_le_mul_of_nonneg_left h2 hC0.le
    linarith [abs_nonneg (Vof F t)]
  rw [sub_zero] at e
  have : Vof F x - Vof F 0 = deriv (Vof F) t * x := by rw [e]; field_simp
  rw [this, abs_mul, abs_of_pos hx]; gcongr

end HypH

end

end Tearing
