import Tearing.OfH

/-! # Odd sheets that are not monotone (Proposition 11.2): the hypothesis and the quantitative class -/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Tearing

noncomputable section

/-- hypotheses of Proposition 11.2: odd, smooth, positive on `(0,∞)`, `F'(0) > 0`, `F(∞) = B > 0`, exponential decay of
`V = -F''/F` and `V'`; no sign condition on `F'` or `F''`. -/
structure HypN (F : ℝ → ℝ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  odd : ∀ x, F (-x) = -F x
  F_pos : ∀ x, 0 < x → 0 < F x
  b_pos : 0 < deriv F 0
  lim : Tendsto F atTop (𝓝 B)
  B_pos : 0 < B
  decay : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x, |Vof F x| + |deriv (Vof F) x| ≤ C * Real.exp (-c * |x|)

theorem HypH.toN {F : ℝ → ℝ} {B : ℝ} (h : HypH F B) : HypN F B :=
  ⟨h.smooth, h.odd, fun _ hx => h.F_pos hx, h.deriv_pos 0 le_rfl, h.lim, h.B_pos, h.decay⟩

namespace HypN

variable {F : ℝ → ℝ} {B : ℝ} (h : HypN F B)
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

theorem V_eq {x : ℝ} (hx : 0 < x) : deriv (deriv F) x = -(Vof F x * F x) := by
  have := (h.F_pos x hx).ne'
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
    have hb := h.b_pos.ne'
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
      · have := h.F_pos _ (neg_pos.2 h1); rw [h.odd] at this; linarith
      · exact (h.F_pos _ h1).ne'
    have : ContinuousAt (fun y => -deriv (deriv F) y / F y) x := h.s2.continuous.continuousAt.neg.div h.smooth.continuous.continuousAt hF
    refine this.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    unfold Vof; rw [if_neg hy, it2]

theorem V_diff {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (Vof F) x := by
  have h1 : DifferentiableAt ℝ (fun y => -deriv (deriv F) y / F y) x :=
    ((h.d3 x).differentiableAt.neg).div (h.d1 x).differentiableAt (h.F_pos x hx).ne'
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx.ne'] with y hy
  unfold Vof; rw [if_neg hy, it2]


theorem F_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F x := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, h.F_zero]
  · exact (h.F_pos x h0).le

theorem F_bdd : ∃ M, 0 < M ∧ ∀ x, 0 ≤ x → F x ≤ M := by
  obtain ⟨X, hX⟩ := (h.lim.eventually_le_const (show B < B + 1 by linarith)).exists_forall_of_atTop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := X)).exists_bound_of_continuousOn h.smooth.continuous.continuousOn
  refine ⟨max (B + 1) M, lt_max_of_lt_left (by linarith [h.B_pos]), fun x hx => ?_⟩
  rcases le_total x X with h1 | h1
  · exact ((le_abs_self _).trans (hM x ⟨hx, h1⟩)).trans (le_max_right _ _)
  · exact (hX x h1).trans (le_max_left _ _)

theorem F_low : ∃ c, 0 < c ∧ ∀ x, 0 ≤ x → c * min x 1 ≤ F x := by
  -- on `[0,1]`
  have hs : ContinuousOn (dslope F 0) (Icc 0 1) :=
    ((continuousOn_dslope (s := univ) univ_mem).2 ⟨h.smooth.continuous.continuousOn, (h.d1 0).differentiableAt⟩).mono (subset_univ _)
  have hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < dslope F 0 x := fun x hx => by
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, dslope_same]; exact h.b_pos
    · rw [dslope_of_ne _ h0.ne', slope_def_field, h.F_zero, sub_zero, sub_zero]; exact div_pos (h.F_pos x h0) h0
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn (nonempty_Icc.2 zero_le_one) hs
  -- beyond `1`
  obtain ⟨X, hX⟩ := (h.lim.eventually_const_le (show B / 2 < B by linarith [h.B_pos])).exists_forall_of_atTop
  obtain ⟨x1, hx1, hmin1⟩ := (isCompact_Icc (a := (1:ℝ)) (b := max X 1)).exists_isMinOn (nonempty_Icc.2 (le_max_right _ _)) h.smooth.continuous.continuousOn
  have p0 := hpos x0 hx0
  have p1 := h.F_pos x1 (by linarith [hx1.1])
  refine ⟨min (dslope F 0 x0) (min (F x1) (B / 2)), lt_min p0 (lt_min p1 (by linarith [h.B_pos])), fun x hx => ?_⟩
  rcases le_total x 1 with h1 | h1
  · rw [min_eq_left h1]
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0, h.F_zero]; simp
    · have h2 : dslope F 0 x0 ≤ dslope F 0 x := hmin ⟨hx, h1⟩
      rw [dslope_of_ne _ h0.ne', slope_def_field, h.F_zero, sub_zero, sub_zero, le_div_iff₀ h0] at h2
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hx).trans h2
  · rw [min_eq_right h1, mul_one]
    rcases le_total x (max X 1) with h2 | h2
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hmin1 ⟨h1, h2⟩)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hX x ((le_max_left _ _).trans h2))

/-- the profile of class `Prof` given by the hypotheses of Proposition 11.2 -/
theorem exists_prof : ∃ (c C : ℝ) (P : Prof c C), P.F = F ∧ P.F1 = deriv F ∧ P.V = Vof F ∧ P.b = deriv F 0 ∧ P.B = B ∧
    ∃ L, 0 ≤ L ∧ ∀ x, 0 < x → |P.V x - P.V 0| ≤ L * x := by
  obtain ⟨C0, c0, hC0, hc0, hdec⟩ := h.decay
  obtain ⟨M, hM, hFM⟩ := h.F_bdd
  obtain ⟨m, hm, hFm⟩ := h.F_low
  have hB := h.B_pos
  have hb := h.b_pos
  have dV : ∀ x, 0 ≤ x → |Vof F x| ≤ C0 * Real.exp (-(c0 * x)) := fun x hx => by
    have := hdec x; rw [abs_of_nonneg hx, neg_mul] at this
    linarith [abs_nonneg (deriv (Vof F) x)]
  set K := C0 * M / c0 with hK
  have hK0 : 0 < K := by positivity
  have hF2 : ∀ t, 0 < t → |deriv (deriv F) t| ≤ c0 * K * Real.exp (-(c0 * t)) := fun t ht => by
    rw [h.V_eq ht, abs_neg, abs_mul, abs_of_nonneg (h.F_nonneg ht.le)]
    calc _ ≤ C0 * Real.exp (-(c0 * t)) * M := by have := h.F_nonneg ht.le; gcongr; exacts [dV t ht.le, hFM t ht.le]
      _ = _ := by rw [hK]; field_simp
  have hosc : ∀ x y, 0 ≤ x → x ≤ y → |deriv F y - deriv F x| ≤ K * Real.exp (-(c0 * x)) := fun x y hx hxy => by
    have hd1 : ∀ x : ℝ, HasDerivAt (fun x => deriv F x - K * Real.exp (-(c0 * x))) (deriv (deriv F) x - K * (-c0 * Real.exp (-(c0 * x)))) x :=
      fun x => (h.d2 x).sub ((hexp c0 x).const_mul _)
    have hd2 : ∀ x : ℝ, HasDerivAt (fun x => deriv F x + K * Real.exp (-(c0 * x))) (deriv (deriv F) x + K * (-c0 * Real.exp (-(c0 * x)))) x :=
      fun x => (h.d2 x).add ((hexp c0 x).const_mul _)
    have m1 : MonotoneOn (fun x => deriv F x - K * Real.exp (-(c0 * x))) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (hd1 t).continuousAt.continuousWithinAt) (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      rw [(hd1 t).deriv]; linarith [(abs_le.1 (hF2 t ht)).1]
    have m2 : AntitoneOn (fun x => deriv F x + K * Real.exp (-(c0 * x))) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun t _ => (hd2 t).continuousAt.continuousWithinAt) (fun t _ => (hd2 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      rw [(hd2 t).deriv]; linarith [(abs_le.1 (hF2 t ht)).2]
    have q1 := m1 hx (hx.trans hxy) hxy
    have q2 := m2 hx (hx.trans hxy) hxy
    simp only at q1 q2
    have e1 : 0 ≤ K * Real.exp (-(c0 * y)) := by positivity
    rw [abs_le]; constructor <;> linarith
  have dF1 : ∀ x, 0 ≤ x → |deriv F x| ≤ K * Real.exp (-(c0 * x)) := fun x hx => by
    have key : ∀ y > x, |deriv F x| ≤ K * Real.exp (-(c0 * x)) + 2 * M / (y - x) := fun y hy => by
      obtain ⟨t, ht, e⟩ := exists_deriv_eq_slope F hy h.smooth.continuous.continuousOn (h.smooth.differentiable (by simp)).differentiableOn
      have h1 := hosc x t hx ht.1.le
      have h2 : |deriv F t| ≤ 2 * M / (y - x) := by
        rw [e, abs_div, abs_of_pos (sub_pos.2 hy)]
        have h3 := h.F_nonneg hx; have h4 := h.F_nonneg (hx.trans hy.le); have h5 := hFM x hx; have h6 := hFM y (hx.trans hy.le)
        have : 0 < y - x := sub_pos.2 hy
        gcongr
        rw [abs_le]; constructor <;> linarith
      have h3 := abs_sub_abs_le_abs_sub (deriv F x) (deriv F t)
      rw [abs_sub_comm] at h3; linarith
    have hl : Tendsto (fun y : ℝ => K * Real.exp (-(c0 * x)) + 2 * M / (y - x)) atTop (𝓝 (K * Real.exp (-(c0 * x)) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-x) tendsto_id))
    rw [add_zero] at hl
    exact ge_of_tendsto hl ((eventually_gt_atTop x).mono key)
  have dFB : ∀ x, 0 ≤ x → |F x - B| ≤ K / c0 * Real.exp (-(c0 * x)) := fun x hx => by
    have hd1 : ∀ x : ℝ, HasDerivAt (fun x => F x + K / c0 * Real.exp (-(c0 * x))) (deriv F x + K / c0 * (-c0 * Real.exp (-(c0 * x)))) x :=
      fun x => (h.d1 x).add ((hexp c0 x).const_mul _)
    have hd2 : ∀ x : ℝ, HasDerivAt (fun x => F x - K / c0 * Real.exp (-(c0 * x))) (deriv F x - K / c0 * (-c0 * Real.exp (-(c0 * x)))) x :=
      fun x => (h.d1 x).sub ((hexp c0 x).const_mul _)
    have e : ∀ t, K / c0 * (-c0 * Real.exp (-(c0 * t))) = -(K * Real.exp (-(c0 * t))) := fun t => by field_simp
    have m1 : AntitoneOn (fun x => F x + K / c0 * Real.exp (-(c0 * x))) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun t _ => (hd1 t).continuousAt.continuousWithinAt) (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      rw [(hd1 t).deriv, e]; linarith [(abs_le.1 (dF1 t (le_of_lt ht))).2]
    have m2 : MonotoneOn (fun x => F x - K / c0 * Real.exp (-(c0 * x))) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (hd2 t).continuousAt.continuousWithinAt) (fun t _ => (hd2 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      rw [(hd2 t).deriv, e]; linarith [(abs_le.1 (dF1 t (le_of_lt ht))).1]
    have hex : Tendsto (fun x => K / c0 * Real.exp (-(c0 * x))) atTop (𝓝 (K / c0 * 0)) :=
      Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc0))
    have l1 := le_of_tendsto (h.lim.add hex) ((eventually_ge_atTop x).mono fun y hy => m1 hx (hx.trans hy) hy)
    have l2 := ge_of_tendsto (h.lim.sub hex) ((eventually_ge_atTop x).mono fun y hy => m2 hx (hx.trans hy) hy)
    simp only [mul_zero, add_zero, sub_zero] at l1 l2
    rw [abs_le]; constructor <;> linarith
  set c := min (min c0 1) (min (deriv F 0) m) with hc
  set C := max (max 1 M) (max C0 (max K (K / c0))) with hC
  have hcp : 0 < c := lt_min (lt_min hc0 one_pos) (lt_min hb hm)
  have c1 : c ≤ c0 := (min_le_left _ _).trans (min_le_left _ _)
  have c2 : c ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have c3 : c ≤ deriv F 0 := (min_le_right _ _).trans (min_le_left _ _)
  have c4 : c ≤ m := (min_le_right _ _).trans (min_le_right _ _)
  have C1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have C2 : M ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have C3 : C0 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have C4 : K ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have C5 : K / c0 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hexpl : ∀ x, 0 ≤ x → Real.exp (-(c0 * x)) ≤ Real.exp (-(c * x)) := fun x hx => Real.exp_le_exp.2 (by nlinarith)
  let P : Prof c C :=
    { F := F, F1 := deriv F, V := Vof F, b := deriv F 0, B := B
      F_cont := h.smooth.continuous, F1_cont := h.s1.continuous, V_cont := h.V_cont
      F0 := h.F_zero, F1_0 := rfl
      hF := fun x _ => h.d1 x
      hF1 := fun x hx => by rw [← h.V_eq hx]; exact h.d2 x
      c_pos := hcp, c_le := c2, C_ge := C1, b_ge := c3
      F_ge := fun x hx => (mul_le_mul_of_nonneg_right c4 (le_min hx zero_le_one)).trans (hFm x hx)
      F_le := fun x hx => (hFM x hx).trans C2
      F_lim := fun x hx => (dFB x hx).trans (by gcongr ?_ * ?_; exact hexpl x hx)
      F1_dec := fun x hx => (dF1 x hx).trans (by gcongr ?_ * ?_; exact hexpl x hx)
      V_dec := fun x hx => (dV x hx).trans (by gcongr ?_ * ?_; exact hexpl x hx) }
  refine ⟨c, C, P, rfl, rfl, rfl, rfl, rfl, C0, hC0.le, fun x hx => ?_⟩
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

end HypN

end

end Tearing
