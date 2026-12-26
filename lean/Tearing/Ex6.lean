import Tearing.Main

/-! # The example `F' = e^{-x⁶}`: a sheet with growing modes at `Δ' = 0` and at some `Δ' < 0` (remark after Theorem D) -/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Tearing

noncomputable section

/-- `e^{-x⁶}` -/
def E6 (x : ℝ) : ℝ := Real.exp (-x ^ 6)
/-- `F(x) = ∫₀ˣ e^{-t⁶} dt` -/
def F6 (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, E6 t

theorem E6_cont : Continuous E6 := by unfold E6; fun_prop
theorem E6_pos (x : ℝ) : 0 < E6 x := Real.exp_pos _
theorem E6_le (x : ℝ) : E6 x ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
theorem E6_d (x : ℝ) : HasDerivAt E6 (-(6 * x ^ 5) * E6 x) x := by
  exact (((hasDerivAt_pow 6 x).fun_neg).exp).congr_deriv (by unfold E6; push_cast; ring)
theorem F6_d (x : ℝ) : HasDerivAt F6 (E6 x) x := intervalIntegral.integral_hasDerivAt_right (E6_cont.intervalIntegrable _ _)
  E6_cont.aestronglyMeasurable.stronglyMeasurableAtFilter E6_cont.continuousAt
theorem F6_deriv : deriv F6 = E6 := funext fun x => (F6_d x).deriv
theorem E6_deriv : deriv E6 = fun x => -(6 * x ^ 5) * E6 x := funext fun x => (E6_d x).deriv
theorem E6_smooth : ContDiff ℝ ∞ E6 := by unfold E6; fun_prop
theorem F6_smooth : ContDiff ℝ ∞ F6 := contDiff_infty_iff_deriv.2 ⟨fun x => (F6_d x).differentiableAt, by rw [F6_deriv]; exact E6_smooth⟩
theorem F6_zero : F6 0 = 0 := by unfold F6; simp
theorem F6_odd (x : ℝ) : F6 (-x) = -F6 x := by
  unfold F6
  have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := x) (f := E6)
  have e : ∀ t, E6 (-t) = E6 t := fun t => by unfold E6; congr 1; ring
  simp_rw [e] at h
  rw [neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

theorem F6_low {x : ℝ} (hx : 0 < x) : x / (1 + x) * Real.exp (-1) ≤ F6 x := by
  have mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → F6 a ≤ F6 b := fun a b ha hab => by
    have : F6 b - F6 a = ∫ t in a..b, E6 t := intervalIntegral.integral_interval_sub_left (E6_cont.intervalIntegrable _ _) (E6_cont.intervalIntegrable _ _)
    have h2 : 0 ≤ ∫ t in a..b, E6 t := intervalIntegral.integral_nonneg hab fun t _ => (E6_pos t).le
    linarith
  have small : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y * Real.exp (-1) ≤ F6 y := fun y h0 h1 => by
    have : ∫ t in (0:ℝ)..y, Real.exp (-1) ≤ F6 y := intervalIntegral.integral_mono_on h0 intervalIntegrable_const (E6_cont.intervalIntegrable _ _) fun t ht => by
      unfold E6; gcongr; exact pow_le_one₀ ht.1 (ht.2.trans h1)
    rw [intervalIntegral.integral_const] at this; simpa using this
  have he := Real.exp_pos (-1)
  rcases le_total x 1 with h | h
  · refine le_trans ?_ (small x hx.le h)
    gcongr; exact div_le_self hx.le (by linarith)
  · refine le_trans ?_ (mono 1 x zero_le_one h)
    refine le_trans ?_ (small 1 zero_le_one le_rfl)
    gcongr; rw [div_le_one (by linarith)]; linarith

theorem F6_pos {x : ℝ} (hx : 0 < x) : 0 < F6 x := lt_of_lt_of_le (by positivity) (F6_low hx)

/-- `1/F ≤ 4(1+x)/x` -/
theorem F6_inv {x : ℝ} (hx : 0 < x) : (F6 x)⁻¹ ≤ 4 * (1 + x) / x := by
  have h := F6_low hx
  have he : (1:ℝ) / 4 ≤ Real.exp (-1) := by
    have h1 := Real.add_one_le_exp (-(1/2):ℝ)
    have h2 : Real.exp (-1) = Real.exp (-(1/2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; nlinarith
  have h2 : x / (1 + x) * (1 / 4) ≤ F6 x := le_trans (by gcongr) h
  calc _ ≤ (x / (1 + x) * (1 / 4))⁻¹ := inv_anti₀ (by positivity) h2
    _ = _ := by field_simp

/-- `xⁿ e^{-x⁶} ≤ n! e² e^{-x}` -/
theorem pow_E6 (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ^ n * E6 x ≤ n.factorial * Real.exp 2 * Real.exp (-x) := by
  have h1 : x ^ n ≤ n.factorial * Real.exp x := by
    have := Real.pow_div_factorial_le_exp x hx n
    rwa [div_le_iff₀' (by positivity)] at this
  have h2 : 2 * x - x ^ 6 ≤ 2 := by
    rcases le_total x 1 with h | h
    · have : 0 ≤ x ^ 6 := by positivity
      linarith
    · have : x ^ 2 ≤ x ^ 6 := pow_le_pow_right₀ h (by norm_num)
      nlinarith [sq_nonneg (x - 1)]
  calc _ ≤ n.factorial * Real.exp x * E6 x := by gcongr; exact (E6_pos x).le
    _ = n.factorial * Real.exp (2 * x - x ^ 6) * Real.exp (-x) := by
        unfold E6; rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by gcongr

theorem F6_it2 : iteratedDeriv 2 F6 = fun x => -(6 * x ^ 5) * E6 x := by rw [HypN.it2, F6_deriv, E6_deriv]
theorem F6_it3 : iteratedDeriv 3 F6 0 = 0 := by
  rw [HypN.it3, F6_deriv, E6_deriv]
  have := (((hasDerivAt_pow 5 (0:ℝ)).const_mul 6).neg).fun_mul (E6_d 0)
  have e := this.deriv
  simp only [Pi.neg_apply] at e
  rw [show (fun x => -(6 * x ^ 5) * E6 x) = _ from rfl, e]; norm_num

/-- `V` on `(0,∞)` -/
def V6 (x : ℝ) : ℝ := 6 * x ^ 5 * E6 x * (F6 x)⁻¹
def V61 (x : ℝ) : ℝ := (30 * x ^ 4 - 36 * x ^ 10) * E6 x * (F6 x)⁻¹ - 6 * x ^ 5 * E6 x ^ 2 * (F6 x)⁻¹ ^ 2
def V62 (x : ℝ) : ℝ := (120 * x ^ 3 - 360 * x ^ 9 - (30 * x ^ 4 - 36 * x ^ 10) * (6 * x ^ 5)) * E6 x * (F6 x)⁻¹
  - (30 * x ^ 4 - 36 * x ^ 10) * E6 x ^ 2 * (F6 x)⁻¹ ^ 2 - (30 * x ^ 4 - 72 * x ^ 10) * E6 x ^ 2 * (F6 x)⁻¹ ^ 2 + 12 * x ^ 5 * E6 x ^ 3 * (F6 x)⁻¹ ^ 3

theorem V_pos6 {x : ℝ} (hx : 0 < x) : Vof F6 x = V6 x := by
  unfold Vof V6; rw [if_neg hx.ne', F6_it2]; ring
theorem V_zero6 : Vof F6 0 = 0 := by unfold Vof; rw [if_pos rfl, F6_it3]; simp
theorem V_even6 (x : ℝ) : Vof F6 (-x) = Vof F6 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero]
  · unfold Vof; rw [if_neg hx, if_neg (neg_ne_zero.2 hx), F6_it2, F6_odd]
    have e : E6 (-x) = E6 x := by unfold E6; congr 1; ring
    simp only [e]
    rw [show (-x) ^ 5 = -x ^ 5 by ring, div_neg]; ring

theorem inv_d {x : ℝ} (hx : 0 < x) : HasDerivAt (fun y => (F6 y)⁻¹) (-(E6 x * (F6 x)⁻¹ ^ 2)) x :=
  ((F6_d x).fun_inv (F6_pos hx).ne').congr_deriv (by rw [inv_pow]; ring)

theorem V6_d {x : ℝ} (hx : 0 < x) : HasDerivAt V6 (V61 x) x := by
  have a := (((hasDerivAt_pow 5 x).const_mul 6).fun_mul (E6_d x)).fun_mul (inv_d hx)
  exact a.congr_deriv (by unfold V61; push_cast; ring)
theorem V61_d {x : ℝ} (hx : 0 < x) : HasDerivAt V61 (V62 x) x := by
  have a := ((((hasDerivAt_pow 4 x).const_mul 30).fun_sub ((hasDerivAt_pow 10 x).const_mul 36)).fun_mul (E6_d x)).fun_mul (inv_d hx)
  have b := (((hasDerivAt_pow 5 x).const_mul 6).fun_mul ((E6_d x).fun_pow 2)).fun_mul ((inv_d hx).fun_pow 2)
  exact (a.fun_sub b).congr_deriv (by unfold V62; push_cast; ring)

theorem Vof_d {x : ℝ} (hx : 0 < x) : deriv (Vof F6) x = V61 x :=
  ((V6_d hx).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds hx] with y hy using V_pos6 hy)).deriv
theorem Vof_dd {x : ℝ} (hx : 0 < x) : deriv (deriv (Vof F6)) x = V62 x :=
  ((V61_d hx).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds hx] with y hy using Vof_d hy)).deriv

/-- terms `xⁿ⁺ʲ e^{-x⁶}·(e^{-x⁶})^i F^{-j}` decay -/
theorem term6 (n i j : ℕ) : ∃ K, 0 ≤ K ∧ ∀ x > 0, x ^ (n + j) * E6 x * E6 x ^ i * (F6 x)⁻¹ ^ j ≤ K * Real.exp (-(1/2) * x) := by
  refine ⟨4 ^ j * (2 ^ j * j.factorial * Real.exp 1) * (n.factorial * Real.exp 2), by positivity, fun x hx => ?_⟩
  have h1 := pow_E6 n hx.le
  have h2 : (1 + x) ^ j ≤ 2 ^ j * j.factorial * Real.exp 1 * Real.exp (x / 2) := by
    have := Real.pow_div_factorial_le_exp ((1 + x) / 2) (by positivity) j
    rw [div_le_iff₀' (by positivity), div_pow, div_le_iff₀' (by positivity)] at this
    refine this.trans ?_
    rw [show (2:ℝ) ^ j * j.factorial * Real.exp 1 * Real.exp (x / 2) = 2 ^ j * (j.factorial * Real.exp (1 + x / 2)) by rw [Real.exp_add]; ring]
    gcongr; linarith
  have h3 : (F6 x)⁻¹ ^ j ≤ (4 * (1 + x) / x) ^ j := pow_le_pow_left₀ (inv_nonneg.2 (F6_pos hx).le) (F6_inv hx) j
  have h4 : E6 x ^ i ≤ 1 := pow_le_one₀ (E6_pos x).le (E6_le x)
  have hE := E6_pos x
  have hF := inv_pos.2 (F6_pos hx)
  calc _ ≤ x ^ (n + j) * E6 x * 1 * (4 * (1 + x) / x) ^ j := by gcongr
    _ = 4 ^ j * (1 + x) ^ j * (x ^ n * E6 x) := by rw [pow_add, div_pow, mul_pow]; field_simp
    _ ≤ 4 ^ j * (2 ^ j * j.factorial * Real.exp 1 * Real.exp (x / 2)) * (n.factorial * Real.exp 2 * Real.exp (-x)) := by gcongr
    _ = 4 ^ j * (2 ^ j * j.factorial * Real.exp 1) * (n.factorial * Real.exp 2) * (Real.exp (x / 2) * Real.exp (-x)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem V6_bd : ∃ K, 0 ≤ K ∧ ∀ x > 0, |V6 x| ≤ K * Real.exp (-(1/2) * x) ∧ |V61 x| ≤ K * Real.exp (-(1/2) * x) ∧ |V62 x| ≤ K * Real.exp (-(1/2) * x) := by
  obtain ⟨a1, p1, h1⟩ := term6 4 0 1
  obtain ⟨a2, p2, h2⟩ := term6 3 0 1
  obtain ⟨a3, p3, h3⟩ := term6 9 0 1
  obtain ⟨a4, p4, h4⟩ := term6 3 1 2
  obtain ⟨a5, p5, h5⟩ := term6 2 0 1
  obtain ⟨a6, p6, h6⟩ := term6 8 0 1
  obtain ⟨a7, p7, h7⟩ := term6 14 0 1
  obtain ⟨a8, p8, h8⟩ := term6 2 1 2
  obtain ⟨a9, p9, h9⟩ := term6 8 1 2
  obtain ⟨a10, p10, h10⟩ := term6 2 2 3
  refine ⟨6 * a1 + (30 * a2 + 36 * a3 + 6 * a4) + (120 * a5 + 540 * a6 + 216 * a7 + 60 * a8 + 108 * a9 + 12 * a10), by positivity, fun x hx => ?_⟩
  have hE := E6_pos x
  have hF := inv_pos.2 (F6_pos hx)
  have e := Real.exp_pos (-(1/2) * x)
  have b1 := h1 x hx; have b2 := h2 x hx; have b3 := h3 x hx; have b4 := h4 x hx; have b5 := h5 x hx
  have b6 := h6 x hx; have b7 := h7 x hx; have b8 := h8 x hx; have b9 := h9 x hx; have b10 := h10 x hx
  have q1 : 0 ≤ x ^ (4 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1 := by positivity
  have q2 : 0 ≤ x ^ (3 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1 := by positivity
  have q3 : 0 ≤ x ^ (9 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1 := by positivity
  have q4 : 0 ≤ x ^ (3 + 2) * E6 x * E6 x ^ 1 * (F6 x)⁻¹ ^ 2 := by positivity
  have q5 : 0 ≤ x ^ (2 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1 := by positivity
  have q6 : 0 ≤ x ^ (8 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1 := by positivity
  have q7 : 0 ≤ x ^ (14 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1 := by positivity
  have q8 : 0 ≤ x ^ (2 + 2) * E6 x * E6 x ^ 1 * (F6 x)⁻¹ ^ 2 := by positivity
  have q9 : 0 ≤ x ^ (8 + 2) * E6 x * E6 x ^ 1 * (F6 x)⁻¹ ^ 2 := by positivity
  have q10 : 0 ≤ x ^ (2 + 3) * E6 x * E6 x ^ 2 * (F6 x)⁻¹ ^ 3 := by positivity
  have n1 := mul_nonneg p1 e.le; have n2 := mul_nonneg p2 e.le; have n3 := mul_nonneg p3 e.le; have n4 := mul_nonneg p4 e.le; have n5 := mul_nonneg p5 e.le
  have n6 := mul_nonneg p6 e.le; have n7 := mul_nonneg p7 e.le; have n8 := mul_nonneg p8 e.le; have n9 := mul_nonneg p9 e.le; have n10 := mul_nonneg p10 e.le
  have r1 : V6 x = 6 * (x ^ (4 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1) := by unfold V6; ring
  have r2 : V61 x = 30 * (x ^ (3 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1) - 36 * (x ^ (9 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1) -
      6 * (x ^ (3 + 2) * E6 x * E6 x ^ 1 * (F6 x)⁻¹ ^ 2) := by unfold V61; ring
  have r3 : V62 x = 120 * (x ^ (2 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1) - 540 * (x ^ (8 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1) +
      216 * (x ^ (14 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1) - 60 * (x ^ (2 + 2) * E6 x * E6 x ^ 1 * (F6 x)⁻¹ ^ 2) +
      108 * (x ^ (8 + 2) * E6 x * E6 x ^ 1 * (F6 x)⁻¹ ^ 2) + 12 * (x ^ (2 + 3) * E6 x * E6 x ^ 2 * (F6 x)⁻¹ ^ 3) := by unfold V62; ring
  rw [r1, r2, r3]
  generalize x ^ (4 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1 = y1 at *
  generalize x ^ (3 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1 = y2 at *
  generalize x ^ (9 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1 = y3 at *
  generalize x ^ (3 + 2) * E6 x * E6 x ^ 1 * (F6 x)⁻¹ ^ 2 = y4 at *
  generalize x ^ (2 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1 = y5 at *
  generalize x ^ (8 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1 = y6 at *
  generalize x ^ (14 + 1) * E6 x * E6 x ^ 0 * (F6 x)⁻¹ ^ 1 = y7 at *
  generalize x ^ (2 + 2) * E6 x * E6 x ^ 1 * (F6 x)⁻¹ ^ 2 = y8 at *
  generalize x ^ (8 + 2) * E6 x * E6 x ^ 1 * (F6 x)⁻¹ ^ 2 = y9 at *
  generalize x ^ (2 + 3) * E6 x * E6 x ^ 2 * (F6 x)⁻¹ ^ 3 = y10 at *
  clear r1 r2 r3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith

/-- `F6` satisfies **(H)** and the hypotheses of the second half of Theorem D (e) -/
theorem F6_hyp : HypH F6 (∫ t in Ioi (0:ℝ), E6 t) ∧ Vof F6 =O[𝓝 0] (fun x => x ^ 4) ∧
    ∃ K c0 : ℝ, 0 < c0 ∧ ∀ x > 0, |deriv (deriv (Vof F6)) x| ≤ K * Real.exp (-c0 * x) := by
  obtain ⟨K, hK, hb⟩ := V6_bd
  refine ⟨⟨F6_smooth, F6_odd, fun x _ => by rw [F6_deriv]; exact E6_pos x, fun x hx => ?_, ?_, ?_⟩, ?_, K, 1/2, by norm_num, fun x hx => by rw [Vof_dd hx]; exact (hb x hx).2.2⟩
  · rw [F6_it2]; have := mul_nonneg (show 0 ≤ 6 * x ^ 5 by positivity) (E6_pos x).le
    simp only; linarith
  · refine intervalIntegral_tendsto_integral_Ioi 0 ?_ tendsto_id
    refine Integrable.mono' (((integrableOn_exp_neg_Ioi (0:ℝ)).const_mul (Real.exp 2))) E6_cont.aestronglyMeasurable (ae_μp fun x hx => ?_)
    rw [Real.norm_of_nonneg (E6_pos x).le]
    have := pow_E6 0 hx.le; simpa using this
  · set K1 := |deriv (Vof F6) 0| with hK1
    have hK10 : 0 ≤ K1 := abs_nonneg _
    refine ⟨2 * K + K1 + 1, 1/2, by positivity, by norm_num, fun x => ?_⟩
    have pos : ∀ y > 0, |Vof F6 y| + |deriv (Vof F6) y| ≤ (2 * K + K1 + 1) * Real.exp (-(1/2) * |y|) := fun y hy => by
      rw [V_pos6 hy, Vof_d hy, abs_of_pos hy]
      have := Real.exp_pos (-(1/2) * y)
      have h1 := (hb y hy).1; have h2 := (hb y hy).2.1
      nlinarith
    rcases lt_trichotomy x 0 with h | h | h
    · have h1 := pos (-x) (by linarith)
      have h2 : deriv (Vof F6) (-x) = -deriv (Vof F6) x := by
        have e : (fun y => Vof F6 (-y)) = Vof F6 := funext V_even6
        have := deriv_comp_neg (Vof F6) x
        rw [e] at this; linarith
      rw [V_even6, h2, abs_neg, abs_neg] at h1; exact h1
    · rw [h, V_zero6]; simp; linarith
    · exact pos x h
  · refine Asymptotics.IsBigO.of_bound 48 ?_
    have hn : ∀ᶠ x : ℝ in 𝓝 0, |x| < 1 := by
      have := Metric.ball_mem_nhds (0:ℝ) one_pos
      filter_upwards [this] with x hx; simpa [Real.dist_eq] using hx
    filter_upwards [hn] with x hx
    have pos : ∀ y > 0, y < 1 → |Vof F6 y| ≤ 48 * y ^ 4 := fun y hy hy1 => by
      rw [V_pos6 hy]
      have h1 := F6_inv hy; have hE := E6_pos y; have hE1 := E6_le y
      have hF := inv_pos.2 (F6_pos hy)
      unfold V6; rw [abs_of_nonneg (by positivity)]
      calc _ ≤ 6 * y ^ 5 * 1 * (4 * (1 + y) / y) := by gcongr
        _ = 24 * (1 + y) * y ^ 4 := by field_simp; ring
        _ ≤ 24 * (1 + 1) * y ^ 4 := by gcongr
        _ = _ := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)]
    rcases lt_trichotomy x 0 with h | h | h
    · rw [abs_of_neg h] at hx
      have := pos (-x) (by linarith) hx
      rw [V_even6] at this; rwa [show (-x) ^ 4 = x ^ 4 by ring] at this
    · rw [h, V_zero6]; simp
    · rw [abs_of_pos h] at hx; exact pos x h hx

/-- for `F' = e^{-x⁶}`, constant resistivity and all small `η` there is positive spectrum at `Δ' = 0` and at some wavenumber with `Δ' < 0`: the sign of
`Δ'` is not an exact stability criterion -/
theorem F6_unstable : ∃ kc > 0, DeltaP F6 kc = 0 ∧ ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 →
    (∃ γ : ℝ, 0 < γ ∧ IsSimpleEig (GcG F6 (Vof F6) kc η) γ) ∧
    ∃ k > 0, DeltaP F6 k < 0 ∧ ∃ γ : ℝ, 0 < γ ∧ (γ:ℂ) ∉ (Gc F6 (Vof F6) k η).resolventSet := by
  obtain ⟨h, hO, h2⟩ := F6_hyp
  obtain ⟨hout, anti, -, -, kc, ⟨hkc, hD⟩, -⟩ := h.toN.Lem21
  obtain ⟨e, e1, he, -⟩ := hout kc hkc
  obtain ⟨-, hz⟩ := h.Prop37 hO h2 hkc hD he
  obtain ⟨η0, hη0, hh⟩ := hz 1 one_pos
  refine ⟨kc, hkc, hD, η0, hη0, fun η hη hη1 => ?_⟩
  obtain ⟨⟨γ, g1, -, -, g2⟩, g3⟩ := hh η hη hη1
  refine ⟨⟨γ, g1, g2⟩, ?_⟩
  obtain ⟨d, hd, hd1⟩ := Metric.eventually_nhds_iff.1 g3
  refine ⟨kc + d / 2, by positivity, ?_, hd1 (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)⟩
  rw [← hD]; exact anti hkc (show 0 < kc + d / 2 by positivity) (by linarith)

end

end Tearing
