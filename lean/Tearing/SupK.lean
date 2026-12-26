import Tearing.SupJ

/-! # The ratio `R = F_σ/F` -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

variable {c C : ℝ}

/-- `R = F_σ/F` on `(0,∞)`, continued by its limit at `0` -/
def rat (P Q : Prof c C) (x : ℝ) : ℝ := if x ≤ 0 then Q.b / P.b else Q.F x / P.F x
/-- `R'` -/
def rat1 (P Q : Prof c C) (x : ℝ) : ℝ := if x ≤ 0 then 0 else (Q.F1 x * P.F x - Q.F x * P.F1 x) / P.F x ^ 2
/-- `R''` for `x > 0` -/
def rat2 (P Q : Prof c C) (x : ℝ) : ℝ := (P.V x - Q.V x) * (Q.F x / P.F x) - 2 * ((Q.F1 x * P.F x - Q.F x * P.F1 x) / P.F x ^ 2) * (P.F1 x / P.F x)

theorem rat_of {P Q : Prof c C} {x : ℝ} (hx : 0 < x) : rat P Q x = Q.F x / P.F x := by rw [rat, if_neg (not_le.2 hx)]
theorem rat1_of {P Q : Prof c C} {x : ℝ} (hx : 0 < x) : rat1 P Q x = (Q.F1 x * P.F x - Q.F x * P.F1 x) / P.F x ^ 2 := by rw [rat1, if_neg (not_le.2 hx)]

theorem rat_deriv (P Q : Prof c C) {x : ℝ} (hx : 0 < x) : HasDerivAt (rat P Q) (rat1 P Q x) x := by
  rw [rat1_of hx]
  refine ((Q.hF x hx).fun_div (P.hF x hx) (P.F_pos hx).ne').congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy using rat_of hy

theorem rat1_deriv (P Q : Prof c C) {x : ℝ} (hx : 0 < x) : HasDerivAt (rat1 P Q) (rat2 P Q x) x := by
  have hF := (P.F_pos hx).ne'
  have h1 := (((Q.hF1 x hx).fun_mul (P.hF x hx)).fun_sub ((Q.hF x hx).fun_mul (P.hF1 x hx))).fun_div ((P.hF x hx).fun_pow 2) (pow_ne_zero 2 hF)
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hx] with y hy using rat1_of hy
  · unfold rat2; field_simp; ring

theorem F_taylor (P : Prof c C) {x : ℝ} (hx : 0 ≤ x) : |P.F x - P.b * x| ≤ C ^ 2 * x ^ 2 := by
  have hC := P.C_pos
  have h1 : ∀ t ∈ uIoc 0 x, ‖P.F1 t - P.b‖ ≤ C ^ 2 * x := fun t ht => by
    rw [uIoc_of_le hx] at ht
    rw [P.F1_eq_int ht.1.le, sub_sub_cancel_left, norm_neg]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := fun s => P.V s * P.F s) (C := C ^ 2) fun s hs => by
      rw [uIoc_of_le ht.1.le] at hs
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (P.F_nonneg hs.1.le), sq]
      exact mul_le_mul (P.V_le hs.1.le) (P.F_le s hs.1.le) (P.F_nonneg hs.1.le) hC.le
    rw [sub_zero, abs_of_pos ht.1] at this
    refine this.trans ?_; gcongr; exact ht.2
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  rw [intervalIntegral.integral_sub (P.F1_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), ← P.F_eq_int hx, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, abs_of_nonneg hx, Real.norm_eq_abs, mul_comm x] at h2
  exact h2.trans (le_of_eq (by ring))

/-- numerator of `R'` -/
theorem num_le (P Q : Prof c C) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : |Q.F1 x * P.F x - Q.F x * P.F1 x| ≤ 2 * C ^ 3 * x ^ 3 := by
  have hC := P.C_pos
  have h1 : ∀ t ∈ uIoc 0 x, ‖(P.V t - Q.V t) * (P.F t * Q.F t)‖ ≤ 2 * C ^ 3 * x ^ 2 := fun t ht => by
    rw [uIoc_of_le hx] at ht
    have a1 := P.V_le ht.1.le; have a2 := Q.V_le ht.1.le
    have a3 := P.F_le_mul ht.1.le; have a4 := Q.F_le_mul ht.1.le
    have a5 := P.F_nonneg ht.1.le; have a6 := Q.F_nonneg ht.1.le
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg a5 a6)]
    calc _ ≤ (C + C) * ((C * x) * (C * x)) := by
          gcongr
          · exact (abs_sub _ _).trans (add_le_add a1 a2)
          · exact a3.trans (by gcongr; exact ht.2)
          · exact a4.trans (by gcongr; exact ht.2)
      _ = _ := by ring
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx (f := fun t => Q.F1 t * P.F t - Q.F t * P.F1 t) (f' := fun t => (P.V t - Q.V t) * (P.F t * Q.F t))
    ((Q.F1_cont.mul P.F_cont).sub (Q.F_cont.mul P.F1_cont)).continuousOn
    (fun t ht => (((Q.hF1 t ht.1).fun_mul (P.hF t ht.1)).fun_sub ((Q.hF t ht.1).fun_mul (P.hF1 t ht.1))).congr_deriv (by ring))
    (((P.V_cont.sub Q.V_cont).mul (P.F_cont.mul Q.F_cont)).intervalIntegrable _ _)
  rw [h3, P.F0, Q.F0, sub_zero, abs_of_nonneg hx, Real.norm_eq_abs] at h2
  simp only [mul_zero, zero_mul, sub_zero] at h2
  exact h2.trans (le_of_eq (by ring))

theorem rat1_small (P Q : Prof c C) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : |rat1 P Q x| ≤ 2 * C ^ 3 / c ^ 2 * x := by
  have hc := P.c_pos; have hC := P.C_pos
  have hF := P.F_ge x hx.le
  rw [min_eq_left hx1] at hF
  rw [rat1_of hx, abs_div, abs_of_nonneg (sq_nonneg (P.F x))]
  calc _ ≤ 2 * C ^ 3 * x ^ 3 / (c * x) ^ 2 := div_le_div₀ (by positivity) (num_le P Q hx.le hx1) (by positivity) (by gcongr)
    _ = _ := by field_simp

theorem rat1_large (P Q : Prof c C) {x : ℝ} (hx1 : 1 ≤ x) : |rat1 P Q x| ≤ 2 * C ^ 2 / c ^ 2 * Real.exp (-(c * x)) := by
  have hc := P.c_pos; have hC := P.C_pos
  have hx : 0 < x := by linarith
  have hF := P.F_ge x hx.le
  rw [min_eq_right hx1, mul_one] at hF
  rw [rat1_of hx, abs_div, abs_of_nonneg (sq_nonneg (P.F x))]
  have h1 : |Q.F1 x * P.F x - Q.F x * P.F1 x| ≤ 2 * C ^ 2 * Real.exp (-(c * x)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (P.F_nonneg hx.le), abs_of_nonneg (Q.F_nonneg hx.le)]
    calc _ ≤ C * Real.exp (-(c * x)) * C + C * (C * Real.exp (-(c * x))) := by
          have b1 := P.F_nonneg hx.le; have b2 := Q.F_nonneg hx.le
          gcongr
          exacts [Q.F1_dec x hx.le, P.F_le x hx.le, Q.F_le x hx.le, P.F1_dec x hx.le]
      _ = _ := by ring
  calc _ ≤ 2 * C ^ 2 * Real.exp (-(c * x)) / c ^ 2 := div_le_div₀ (by positivity) h1 (by positivity) (by gcongr)
    _ = _ := by ring

theorem rat1_bd (P Q : Prof c C) {x : ℝ} (hx : 0 < x) : |rat1 P Q x| ≤ 2 * C ^ 3 / c ^ 2 := by
  have hc := P.c_pos; have hC := P.C_pos; have hC1 := P.C_ge
  rcases le_total x 1 with h | h
  · refine (rat1_small P Q hx h).trans (mul_le_of_le_one_right (by positivity) h)
  · refine (rat1_large P Q h).trans ?_
    have h1 := P.exp_le_one hx.le
    calc _ ≤ 2 * C ^ 2 / c ^ 2 * 1 := by gcongr
      _ ≤ 2 * C ^ 3 / c ^ 2 := by rw [mul_one]; gcongr; norm_num

theorem rat_ge (P Q : Prof c C) {x : ℝ} (hx : 0 < x) : c / C ≤ rat P Q x := by
  have hc := P.c_pos; have hC := P.C_pos
  have hF := P.F_pos hx
  rw [rat_of hx, div_le_div_iff₀ hC hF]
  have h1 := Q.F_ge x hx.le
  have h2 : P.F x ≤ C * min x 1 := by
    rcases le_total x 1 with h | h
    · rw [min_eq_left h]; exact P.F_le_mul hx.le
    · rw [min_eq_right h, mul_one]; exact P.F_le x hx.le
  nlinarith

theorem rat_cont (P Q : Prof c C) : Continuous (rat P Q) := by
  have hc := P.c_pos; have hC := P.C_pos; have hb := P.b_pos; have hqb := Q.b_pos
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with h | h | h
  · refine (continuousAt_const (y := Q.b / P.b)).congr ?_
    filter_upwards [gt_mem_nhds h] with y hy; rw [rat, if_pos (le_of_lt hy)]
  · subst h
    have h0 : rat P Q 0 = Q.b / P.b := by rw [rat, if_pos le_rfl]
    rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ => 2 * C ^ 3 / c ^ 2 * |x|) (𝓝 0) (𝓝 0) := by
      have : Continuous fun x : ℝ => 2 * C ^ 3 / c ^ 2 * |x| := by fun_prop
      simpa using this.tendsto 0
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [gt_mem_nhds (zero_lt_one' ℝ)] with y hy
    rcases le_or_gt y 0 with h1 | h1
    · rw [rat, if_pos h1, sub_self, norm_zero]; positivity
    · have hF := P.F_pos h1
      have hFge := P.F_ge y h1.le
      rw [min_eq_left (le_of_lt hy)] at hFge
      have e : rat P Q y - Q.b / P.b = ((Q.F y - Q.b * y) * P.b - Q.b * (P.F y - P.b * y)) / (P.F y * P.b) := by rw [rat_of h1]; field_simp; ring
      rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hF hb), abs_of_pos h1]
      have n1 : |(Q.F y - Q.b * y) * P.b - Q.b * (P.F y - P.b * y)| ≤ 2 * C ^ 3 * y ^ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos hqb]
        calc _ ≤ C ^ 2 * y ^ 2 * C + C * (C ^ 2 * y ^ 2) := by
              gcongr
              exacts [F_taylor Q h1.le, P.b_le, Q.b_le, F_taylor P h1.le]
          _ = _ := by ring
      calc _ ≤ 2 * C ^ 3 * y ^ 2 / (c * y * c) := div_le_div₀ (by positivity) n1 (by positivity) (by gcongr; exact P.b_ge)
        _ = _ := by field_simp
  · exact (rat_deriv P Q h).continuousAt

theorem rat1_cont (P Q : Prof c C) : Continuous (rat1 P Q) := by
  have hc := P.c_pos; have hC := P.C_pos
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with h | h | h
  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [gt_mem_nhds h] with y hy; rw [rat1, if_pos (le_of_lt hy)]
  · subst h
    have h0 : rat1 P Q 0 = 0 := by rw [rat1, if_pos le_rfl]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ => 2 * C ^ 3 / c ^ 2 * |x|) (𝓝 0) (𝓝 0) := by
      have : Continuous fun x : ℝ => 2 * C ^ 3 / c ^ 2 * |x| := by fun_prop
      simpa using this.tendsto 0
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [gt_mem_nhds (zero_lt_one' ℝ)] with y hy
    rcases le_or_gt y 0 with h1 | h1
    · rw [rat1, if_pos h1, norm_zero]; positivity
    · rw [abs_of_pos h1]; exact rat1_small P Q h1 (le_of_lt hy)
  · exact (rat1_deriv P Q h).continuousAt

theorem rat_le (P Q : Prof c C) {x : ℝ} (hx : 0 < x) : |rat P Q x| ≤ C / c := by
  rw [abs_of_nonneg (le_trans (by have := P.c_pos; have := P.C_pos; positivity) (rat_ge P Q hx))]
  have h := rat_ge Q P hx
  have hc := P.c_pos; have hC := P.C_pos
  have h1 := P.F_pos hx; have h2 := Q.F_pos hx
  rw [rat_of hx] at h ⊢
  rw [div_le_div_iff₀ hC h2] at h
  rw [div_le_div_iff₀ h1 hc]; linarith

theorem rat_C1b (P Q : Prof c C) : C1b (rat P Q) (rat1 P Q) :=
  ⟨.of_continuous (rat_cont P Q) ⟨C / c, fun _ hx => rat_le P Q hx⟩, .of_continuous (rat1_cont P Q) ⟨_, fun _ hx => rat1_bd P Q hx⟩, rat_cont P Q, rat1_cont P Q,
    fun _ hx => rat_deriv P Q hx⟩

/-- `|R - 1| ≤ K σ` -/
theorem rat_sub_one (P Q : Prof c C) {s : ℝ} (hs : 0 ≤ s) (h0 : ∀ x, 0 ≤ x → |Q.F x - P.F x| ≤ C * s * Real.exp (-(c * x)))
    (h1 : ∀ x, 0 ≤ x → |Q.F1 x - P.F1 x| ≤ C * s * Real.exp (-(c * x))) {x : ℝ} (hx : 0 < x) : |rat P Q x - 1| ≤ C / c * s := by
  have hc := P.c_pos; have hC := P.C_pos
  have hF := P.F_pos hx
  have hFge := P.F_ge x hx.le
  have key : |Q.F x - P.F x| ≤ C * s * min x 1 := by
    rcases le_total x 1 with h | h
    · rw [min_eq_left h]
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := fun t => Q.F1 t - P.F1 t) (C := C * s) fun t ht => by
        rw [uIoc_of_le hx.le] at ht
        exact (h1 t ht.1.le).trans (mul_le_of_le_one_right (by positivity) (P.exp_le_one ht.1.le))
      rwa [intervalIntegral.integral_sub (Q.F1_cont.intervalIntegrable _ _) (P.F1_cont.intervalIntegrable _ _), ← P.F_eq_int hx.le, ← Q.F_eq_int hx.le, sub_zero,
        abs_of_pos hx] at h2
    · rw [min_eq_right h, mul_one]
      exact (h0 x hx.le).trans (mul_le_of_le_one_right (by positivity) (P.exp_le_one hx.le))
  have e : rat P Q x - 1 = (Q.F x - P.F x) / P.F x := by rw [rat_of hx]; field_simp
  have hm : 0 < min x 1 := lt_min hx one_pos
  rw [e, abs_div, abs_of_pos hF]
  calc _ ≤ C * s * min x 1 / (c * min x 1) := div_le_div₀ (by positivity) key (by positivity) hFge
    _ = _ := by field_simp

/-- `β = R''/R - F_σ''/F_σ` -/
def betS (P Q : Prof c C) (x : ℝ) : ℝ := P.V x - 2 * (rat1 P Q x / rat P Q x) * (P.F1 x / P.F x)

theorem betS_eq (P Q : Prof c C) {x : ℝ} (hx : 0 < x) : betS P Q x = rat2 P Q x / rat P Q x + Q.V x := by
  have h1 := (P.F_pos hx).ne'; have h2 := (Q.F_pos hx).ne'
  unfold betS rat2; rw [rat1_of hx, rat_of hx]; field_simp; ring

theorem betS_le (P Q : Prof c C) {x : ℝ} (hx : 0 < x) : |betS P Q x| ≤ (C + 4 * C ^ 5 / c ^ 4 * Real.exp c) * Real.exp (-(c * x)) := by
  have hc := P.c_pos; have hC := P.C_pos; have hC1 := P.C_ge; have hc1 := P.c_le
  have hR := rat_ge P Q hx
  have hR0 : 0 < rat P Q x := lt_of_lt_of_le (by positivity) hR
  have hF := P.F_pos hx
  have hFge := P.F_ge x hx.le
  have hex : 1 ≤ Real.exp c := Real.one_le_exp hc.le
  have hE := Real.exp_pos (-(c * x))
  have key : |2 * (rat1 P Q x / rat P Q x) * (P.F1 x / P.F x)| ≤ 4 * C ^ 5 / c ^ 4 * Real.exp c * Real.exp (-(c * x)) := by
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hR0, abs_of_pos hF, abs_two]
    rcases le_total x 1 with h | h
    · rw [min_eq_left h] at hFge
      have h1 : 1 ≤ Real.exp c * Real.exp (-(c * x)) := by rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      calc _ ≤ 2 * ((2 * C ^ 3 / c ^ 2 * x) / (c / C)) * (C / (c * x)) := by
            gcongr
            exacts [rat1_small P Q hx h, P.F1_le hx.le]
        _ = 4 * C ^ 5 / c ^ 4 * 1 := by field_simp; ring
        _ ≤ 4 * C ^ 5 / c ^ 4 * (Real.exp c * Real.exp (-(c * x))) := by gcongr
        _ = _ := by ring
    · rw [min_eq_right h, mul_one] at hFge
      calc _ ≤ 2 * ((2 * C ^ 2 / c ^ 2 * Real.exp (-(c * x))) / (c / C)) * (C / c) := by
            gcongr
            exacts [rat1_large P Q h, P.F1_le hx.le]
        _ = 4 * C ^ 4 / c ^ 4 * 1 * Real.exp (-(c * x)) := by field_simp; ring
        _ ≤ 4 * C ^ 5 / c ^ 4 * Real.exp c * Real.exp (-(c * x)) := by gcongr; norm_num
  unfold betS
  refine (abs_sub _ _).trans ?_
  have := P.V_dec x hx.le
  linarith

theorem betS_meas (P Q : Prof c C) : BddM (betS P Q) := by
  refine ⟨?_, (C + 4 * C ^ 5 / c ^ 4 * Real.exp c), fun x hx => ?_⟩
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
    have hR0 : rat P Q x ≠ 0 := (lt_of_lt_of_le (by have := P.c_pos; have := P.C_pos; positivity) (rat_ge P Q hx)).ne'
    exact (P.V_cont.continuousAt.sub ((continuousAt_const.mul ((rat1_cont P Q).continuousAt.div (rat_cont P Q).continuousAt hR0)).mul
      (P.F1_cont.continuousAt.div P.F_cont.continuousAt (P.F_pos hx).ne'))).continuousWithinAt
  · have := P.C_pos; have := P.c_pos
    exact (betS_le P Q hx).trans (mul_le_of_le_one_right (by positivity) (P.exp_le_one (le_of_lt hx)))

/-- `2R'/R` -/
def tRS (P Q : Prof c C) (x : ℝ) : ℝ := 2 * rat1 P Q x / rat P Q x

theorem tRS_bd (P Q : Prof c C) {x : ℝ} (hx : 0 < x) : |tRS P Q x| ≤ 4 * C ^ 4 / c ^ 3 := by
  have hc := P.c_pos; have hC := P.C_pos
  have hR := rat_ge P Q hx
  have hR0 : 0 < rat P Q x := lt_of_lt_of_le (by positivity) hR
  unfold tRS
  rw [abs_div, abs_mul, abs_two, abs_of_pos hR0]
  calc _ ≤ 2 * (2 * C ^ 3 / c ^ 2) / (c / C) := by gcongr; exact rat1_bd P Q hx
    _ = _ := by field_simp; ring

theorem tRS_meas (P Q : Prof c C) : BddM (tRS P Q) := by
  refine ⟨?_, _, fun x hx => tRS_bd P Q hx⟩
  refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
  have hR0 : rat P Q x ≠ 0 := (lt_of_lt_of_le (by have := P.c_pos; have := P.C_pos; positivity) (rat_ge P Q hx)).ne'
  exact ((continuousAt_const.mul (rat1_cont P Q).continuousAt).div (rat_cont P Q).continuousAt hR0).continuousWithinAt

end

end Tearing
