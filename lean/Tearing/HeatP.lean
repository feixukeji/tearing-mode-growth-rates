import Tearing.Heat
import Tearing.NonMono

/-! # The diffused profile `F_σ = e^{σ∂²}F` stays in the quantitative class -/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Tearing

noncomputable section

theorem Vof_cont {G G1 G2 G3 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt G (G1 x) x) (h2 : ∀ x, HasDerivAt G1 (G2 x) x) (h3 : ∀ x, HasDerivAt G2 (G3 x) x)
    (g0 : G 0 = 0) (g2 : G2 0 = 0) (g1 : G1 0 ≠ 0) (gn : ∀ x, x ≠ 0 → G x ≠ 0) :
    (∀ x, x ≠ 0 → Vof G x = -G2 x / G x) ∧ Vof G 0 = -G3 0 / G1 0 ∧ Continuous (Vof G) := by
  have d1 : deriv G = G1 := funext fun x => (h1 x).deriv
  have d2 : deriv G1 = G2 := funext fun x => (h2 x).deriv
  have d3 : deriv G2 = G3 := funext fun x => (h3 x).deriv
  have a1 : ∀ x, x ≠ 0 → Vof G x = -G2 x / G x := fun x hx => by unfold Vof; rw [if_neg hx, HypH.it2, d1, d2]
  have a2 : Vof G 0 = -G3 0 / G1 0 := by unfold Vof; rw [if_pos rfl, HypH.it3, d1, d2, d3]
  refine ⟨a1, a2, ?_⟩
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · rw [hx, ← continuousWithinAt_compl_self, ContinuousWithinAt, a2]
    have t1 := (hasDerivAt_iff_tendsto_slope.1 (h3 0)).neg.div (hasDerivAt_iff_tendsto_slope.1 (h1 0)) g1
    refine t1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : y ≠ 0 := hy
    simp only [Pi.div_apply]
    rw [slope_def_field, slope_def_field, g2, g0, a1 y hy]
    simp only [sub_zero]
    rw [← neg_div, div_div_div_cancel_right₀ hy]
  · have : ContinuousAt (fun y => -G2 y / G y) x := (h3 x).continuousAt.neg.div (h1 x).continuousAt (gn x hx)
    refine this.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy; exact (a1 y hy).symm

namespace HypN

variable {F : ℝ → ℝ} {B : ℝ} (h : HypN F B)
include h

theorem odd2 (x : ℝ) : deriv (deriv F) (-x) = -deriv (deriv F) x := by
  have h1 : HasDerivAt (fun y => deriv F (-y)) (-(deriv (deriv F) (-x))) x := by
    have := hd_comp (g := fun y => -y) (h.d2 (-x)) (hasDerivAt_neg x); convert this using 1; ring
  have h2 : HasDerivAt (fun y => deriv F (-y)) (deriv (deriv F) x) x := by
    have e : (fun y => deriv F (-y)) = deriv F := funext h.even1
    rw [e]; exact h.d2 x
  linarith [h1.unique h2]
theorem even3 (x : ℝ) : deriv (deriv (deriv F)) (-x) = deriv (deriv (deriv F)) x := by
  have h1 : HasDerivAt (fun y => deriv (deriv F) (-y)) (-(deriv (deriv (deriv F)) (-x))) x := by
    have := hd_comp (g := fun y => -y) (h.d3 (-x)) (hasDerivAt_neg x); convert this using 1; ring
  have h2 : HasDerivAt (fun y => deriv (deriv F) (-y)) (-deriv (deriv (deriv F)) x) x := by
    have e : (fun y => deriv (deriv F) (-y)) = fun y => -deriv (deriv F) y := funext h.odd2
    rw [e]; exact (h.d3 x).neg
  linarith [h1.unique h2]
theorem s3 : Continuous (deriv (deriv (deriv F))) := h.s2.continuous_deriv (by simp)

/-- global bounds -/
theorem bounds : ∃ c A : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ A ∧ (∀ x, |F x| ≤ A) ∧ (∀ x, |deriv F x| ≤ A * Real.exp (-(c * |x|))) ∧
    (∀ x, |deriv (deriv F) x| ≤ A * Real.exp (-(c * |x|))) ∧ (∀ x, |deriv (deriv (deriv F)) x| ≤ A * Real.exp (-(c * |x|))) ∧
    (∀ x, 0 ≤ x → c * min x 1 ≤ F x) ∧ c ≤ deriv F 0 ∧ (∀ x, 0 ≤ x → |F x - B| ≤ A * Real.exp (-(c * x))) := by
  obtain ⟨c1, C1, P, e1, e2, e3, e4, e5, -⟩ := h.exists_prof
  obtain ⟨C0, c0, hC0, hc0, hdec⟩ := h.decay
  have hc1 := P.c_pos; have hC1 := P.C_ge
  set c := min c0 c1 with hc
  have hcp : 0 < c := lt_min hc0 hc1
  have hce : ∀ x, 0 ≤ x → Real.exp (-(c1 * x)) ≤ Real.exp (-(c * x)) := fun x hx => Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right (min_le_right c0 c1) hx; linarith)
  have hce0 : ∀ x, 0 ≤ x → Real.exp (-(c0 * x)) ≤ Real.exp (-(c * x)) := fun x hx => Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right (min_le_left c0 c1) hx; linarith)
  set A := C1 + C1 * C1 + (C0 * C1 + C1 * C1) with hA
  have hC10 : 0 < C1 := by linarith
  have A1 : C1 ≤ A := by rw [hA]; have : 0 ≤ C1 * C1 + (C0 * C1 + C1 * C1) := by positivity
                         linarith
  have A2 : C1 * C1 ≤ A := by rw [hA]; have : 0 ≤ C1 + (C0 * C1 + C1 * C1) := by positivity
                              linarith
  have A3 : C0 * C1 + C1 * C1 ≤ A := by rw [hA]; have : 0 ≤ C1 + C1 * C1 := by positivity
                                        linarith
  have hA0 : 0 < A := by linarith
  have f0 : ∀ x, 0 ≤ x → |F x| ≤ C1 := fun x hx => by rw [← e1, abs_of_nonneg (P.F_nonneg hx)]; exact P.F_le x hx
  have f1 : ∀ x, 0 ≤ x → |deriv F x| ≤ C1 * Real.exp (-(c * x)) := fun x hx => by
    rw [← e2]; exact (P.F1_dec x hx).trans (by gcongr ?_ * ?_; exact hce x hx)
  have fV : ∀ x, 0 ≤ x → |Vof F x| ≤ C1 * Real.exp (-(c * x)) := fun x hx => by
    rw [← e3]; exact (P.V_dec x hx).trans (by gcongr ?_ * ?_; exact hce x hx)
  have fV' : ∀ x, 0 ≤ x → |deriv (Vof F) x| ≤ C0 * Real.exp (-(c * x)) := fun x hx => by
    have := hdec x; rw [abs_of_nonneg hx, neg_mul] at this
    have h1 := mul_le_mul_of_nonneg_left (hce0 x hx) hC0.le
    linarith [abs_nonneg (Vof F x)]
  have f2 : ∀ x, 0 < x → |deriv (deriv F) x| ≤ A * Real.exp (-(c * x)) := fun x hx => by
    rw [h.V_eq hx, abs_neg, abs_mul]
    calc _ ≤ C1 * Real.exp (-(c * x)) * C1 := by gcongr; exacts [fV x hx.le, f0 x hx.le]
      _ = C1 * C1 * Real.exp (-(c * x)) := by ring
      _ ≤ _ := by gcongr
  have f3 : ∀ x, 0 < x → |deriv (deriv (deriv F)) x| ≤ A * Real.exp (-(c * x)) := fun x hx => by
    have d1 : HasDerivAt (deriv (deriv F)) (-(deriv (Vof F) x * F x + Vof F x * deriv F x)) x := by
      refine (((h.V_diff hx).hasDerivAt.mul (h.d1 x)).neg).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0:ℝ) from hx)] with y hy; exact h.V_eq hy
    have h2 : Real.exp (-(c * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    rw [d1.deriv, abs_neg]
    have h3 : |deriv F x| ≤ C1 := (f1 x hx.le).trans (mul_le_of_le_one_right hC10.le h2)
    calc _ ≤ |deriv (Vof F) x| * |F x| + |Vof F x| * |deriv F x| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ C0 * Real.exp (-(c * x)) * C1 + C1 * Real.exp (-(c * x)) * C1 := by gcongr; exacts [fV' x hx.le, f0 x hx.le, fV x hx.le]
      _ = (C0 * C1 + C1 * C1) * Real.exp (-(c * x)) := by ring
      _ ≤ _ := by gcongr
  -- extension to `x = 0`
  have ext0 : ∀ g : ℝ → ℝ, Continuous g → (∀ x, 0 < x → |g x| ≤ A * Real.exp (-(c * x))) → ∀ x, 0 ≤ x → |g x| ≤ A * Real.exp (-(c * x)) := fun g hg hb x hx => by
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0]
      have t1 : Tendsto (fun x => |g x|) (𝓝[>] 0) (𝓝 |g 0|) := hg.abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have t2 : Tendsto (fun x => A * Real.exp (-(c * x))) (𝓝[>] 0) (𝓝 (A * Real.exp (-(c * 0)))) := (by fun_prop : Continuous fun x => A * Real.exp (-(c * x))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto t1 t2 (by filter_upwards [self_mem_nhdsWithin] with y hy; exact hb y hy)
    · exact hb x h0
  have f2' := ext0 _ h.s2.continuous f2
  have f3' := ext0 _ h.s3 f3
  have ab : ∀ (g : ℝ → ℝ) (K : ℝ → ℝ), (∀ x, |g (-x)| = |g x|) → (∀ x, 0 ≤ x → |g x| ≤ K x) → ∀ x, |g x| ≤ K |x| := fun g K he hb x => by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0]; exact hb x h0
    · rw [abs_of_nonpos h0, ← he]; exact hb _ (by linarith)
  refine ⟨c, A, hcp, (min_le_right _ _).trans P.c_le, by linarith, fun x => ab F (fun _ => A) (fun x => by rw [h.odd, abs_neg]) (fun x hx => (f0 x hx).trans A1) x,
    fun x => ab (deriv F) (fun x => A * Real.exp (-(c * x))) (fun x => by rw [h.even1]) (fun x hx => (f1 x hx).trans (by gcongr)) x,
    fun x => ab (deriv (deriv F)) (fun x => A * Real.exp (-(c * x))) (fun x => by rw [h.odd2, abs_neg]) f2' x,
    fun x => ab (deriv (deriv (deriv F))) (fun x => A * Real.exp (-(c * x))) (fun x => by rw [h.even3]) f3' x, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · rw [← e1]; exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_min hx zero_le_one)).trans (P.F_ge x hx)
  · rw [← e4]; exact (min_le_right _ _).trans P.b_ge
  · rw [← e1, ← e5]; exact (P.F_lim x hx).trans (mul_le_mul A1 (hce x hx) (Real.exp_pos _).le hA0.le)

/-- **the diffused profile**, with constants uniform in `σ ∈ [0, s₀]` -/
theorem heat_prof : ∃ c' C' s0 : ℝ, 0 < c' ∧ 1 ≤ C' ∧ 0 < s0 ∧ s0 ≤ 1 ∧ ∀ σ, 0 ≤ σ → σ ≤ s0 → ∃ P : Prof c' C',
    P.F = heat σ F ∧ P.F1 = heat σ (deriv F) ∧ P.V = Vof (heat σ F) ∧ P.B = B ∧ |P.b - deriv F 0| ≤ C' * σ ∧
    (∀ x, 0 ≤ x → |heat σ F x - F x| ≤ C' * σ * Real.exp (-(c' * x))) ∧ (∀ x, 0 ≤ x → |heat σ (deriv F) x - deriv F x| ≤ C' * σ * Real.exp (-(c' * x))) := by
  obtain ⟨c, A, hc, hc1, hA, b0, b1, b2, b3, hge, hb, hlim⟩ := h.bounds
  have hA0 : 0 < A := by linarith
  have ex1 : ∀ x : ℝ, Real.exp (-(c * |x|)) ≤ 1 := fun x => Real.exp_le_one_iff.2 (by have := mul_nonneg hc.le (abs_nonneg x); linarith)
  have b1' : ∀ x, |deriv F x| ≤ A := fun x => (b1 x).trans (mul_le_of_le_one_right hA0.le (ex1 x))
  have b2' : ∀ x, |deriv (deriv F) x| ≤ A := fun x => (b2 x).trans (mul_le_of_le_one_right hA0.le (ex1 x))
  have b3' : ∀ x, |deriv (deriv (deriv F)) x| ≤ A := fun x => (b3 x).trans (mul_le_of_le_one_right hA0.le (ex1 x))
  have hK := Kh_pos c
  set A1 := A * Kh c with hA1
  have hA10 : 0 < A1 := by positivity
  set A2 := A1 * Real.exp 1 with hA2
  have hA20 : 0 < A2 := by positivity
  have A12 : A1 ≤ A2 := le_mul_of_one_le_right hA10.le (Real.one_le_exp zero_le_one)
  have F1c := h.s1.continuous
  have F2c := h.s2.continuous
  have F3c := h.s3
  have D1 : ∀ σ x, HasDerivAt (heat σ F) (heat σ (deriv F) x) x := fun σ x => heat_dx h.d1 F1c b0 b1' σ x
  have D2 : ∀ σ x, HasDerivAt (heat σ (deriv F)) (heat σ (deriv (deriv F)) x) x := fun σ x => heat_dx h.d2 F2c b1' b2' σ x
  have D3 : ∀ σ x, HasDerivAt (heat σ (deriv (deriv F))) (heat σ (deriv (deriv (deriv F))) x) x := fun σ x => heat_dx h.d3 F3c b2' b3' σ x
  have g0 : ∀ σ, heat σ F 0 = 0 := fun σ => by have := heat_odd h.odd σ 0; rw [neg_zero] at this; linarith
  have g2 : ∀ σ, heat σ (deriv (deriv F)) 0 = 0 := fun σ => by have := heat_odd h.odd2 σ 0; rw [neg_zero] at this; linarith
  have e1 : ∀ σ ≤ 1, ∀ x, |heat σ (deriv F) x| ≤ A1 * Real.exp (-(c * |x|)) := fun σ hσ x => heat_dec hA0.le hc.le b1 hσ x
  have e2 : ∀ σ ≤ 1, ∀ x, |heat σ (deriv (deriv F)) x| ≤ A1 * Real.exp (-(c * |x|)) := fun σ hσ x => heat_dec hA0.le hc.le b2 hσ x
  have e3 : ∀ σ ≤ 1, ∀ x, |heat σ (deriv (deriv (deriv F))) x| ≤ A1 * Real.exp (-(c * |x|)) := fun σ hσ x => heat_dec hA0.le hc.le b3 hσ x
  have e2' : ∀ σ ≤ 1, ∀ x, 0 ≤ x → |heat σ (deriv (deriv F)) x| ≤ A2 * min x 1 * Real.exp (-(c * x)) := fun σ hσ x hx => by
    rcases le_total x 1 with h1 | h1
    · rw [min_eq_left h1]
      have m1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (f := heat σ (deriv (deriv F))) (C := A1) (fun y _ => (D3 σ y).hasDerivWithinAt)
        (fun y _ => (e3 σ hσ y).trans (mul_le_of_le_one_right hA10.le (ex1 y))) convex_univ (mem_univ 0) (mem_univ x)
      rw [g2, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at m1
      have m2 : 1 ≤ Real.exp 1 * Real.exp (-(c * x)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      calc _ ≤ A1 * x * 1 := by rwa [mul_one]
        _ ≤ A1 * x * (Real.exp 1 * Real.exp (-(c * x))) := by gcongr
        _ = _ := by rw [hA2]; ring
    · rw [min_eq_right h1, mul_one]
      have := e2 σ hσ x; rw [abs_of_nonneg hx] at this
      exact this.trans (by gcongr)
  -- distance to `F`
  have d0 : ∀ σ, 0 ≤ σ → σ ≤ 1 → ∀ x, 0 ≤ x → |heat σ F x - F x| ≤ A2 * min x 1 * Real.exp (-(c * x)) * σ := fun σ hσ0 hσ x hx => by
    have := heat_sub_le h.d1 h.d2 F2c b0 b1' b2' le_rfl hσ0 x (E := A2 * min x 1 * Real.exp (-(c * x))) fun s hs => e2' s (hs.2.trans hσ) x hx
    rwa [heat_np le_rfl, sub_zero] at this
  have d1 : ∀ σ, 0 ≤ σ → σ ≤ 1 → ∀ x, 0 ≤ x → |heat σ (deriv F) x - deriv F x| ≤ A1 * Real.exp (-(c * x)) * σ := fun σ hσ0 hσ x hx => by
    have := heat_sub_le h.d2 h.d3 F3c b1' b2' b3' le_rfl hσ0 x (E := A1 * Real.exp (-(c * x))) fun s hs => by
      have := e3 s (hs.2.trans hσ) x; rwa [abs_of_nonneg hx] at this
    rwa [heat_np le_rfl, sub_zero] at this
  set s0 := min 1 (c / (2 * A2)) with hs0
  have s0p : 0 < s0 := lt_min one_pos (by positivity)
  have s01 : s0 ≤ 1 := min_le_left _ _
  have s02 : A2 * s0 ≤ c / 2 := by
    calc _ ≤ A2 * (c / (2 * A2)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  set C' := A + A2 + 2 * A2 / c with hC'
  have k1 : A ≤ C' := by rw [hC']; have : 0 ≤ A2 + 2 * A2 / c := by positivity
                         linarith
  have k2 : A2 ≤ C' := by rw [hC']; have : 0 ≤ A + 2 * A2 / c := by positivity
                          linarith
  have k3 : 2 * A2 / c ≤ C' := by rw [hC']; have : 0 ≤ A + A2 := by positivity
                                  linarith
  have k4 : A + A2 ≤ C' := by rw [hC']; have : 0 ≤ 2 * A2 / c := by positivity
                              linarith
  have hC'0 : 0 < C' := by linarith
  have ec : ∀ x, 0 ≤ x → Real.exp (-(c * x)) ≤ Real.exp (-(c / 2 * x)) := fun x hx => Real.exp_le_exp.2 (by nlinarith)
  refine ⟨c / 2, C', s0, half_pos hc, by linarith, s0p, s01, fun σ hσ0 hσ => ?_⟩
  have hσ1 : σ ≤ 1 := hσ.trans s01
  have hσ2 : A2 * σ ≤ c / 2 := (mul_le_mul_of_nonneg_left hσ hA20.le).trans s02
  -- lower bounds
  have lb : ∀ x, 0 ≤ x → c / 2 * min x 1 ≤ heat σ F x := fun x hx => by
    have m0 : 0 ≤ min x 1 := le_min hx zero_le_one
    have a1 := (abs_le.1 (d0 σ hσ0 hσ1 x hx)).1
    have a2 : A2 * min x 1 * Real.exp (-(c * x)) * σ ≤ c / 2 * min x 1 := by
      have := ex1 x; rw [abs_of_nonneg hx] at this
      calc _ ≤ A2 * min x 1 * 1 * σ := by gcongr
        _ = A2 * σ * min x 1 := by ring
        _ ≤ _ := by gcongr
    have a3 := hge x hx
    linarith
  have hb1 : |heat σ (deriv F) 0 - deriv F 0| ≤ A1 * σ := by have := d1 σ hσ0 hσ1 0 le_rfl; simpa using this
  have lb1 : c / 2 ≤ heat σ (deriv F) 0 := by
    have a1 := (abs_le.1 hb1).1
    have : A1 * σ ≤ A2 * σ := by gcongr
    linarith
  have gpos : ∀ x, 0 < x → 0 < heat σ F x := fun x hx => lt_of_lt_of_le (by have := lt_min hx one_pos; positivity) (lb x hx.le)
  have gn : ∀ x, x ≠ 0 → heat σ F x ≠ 0 := fun x hx => by
    rcases lt_or_gt_of_ne hx with h1 | h1
    · have := gpos _ (neg_pos.2 h1); rw [heat_odd h.odd] at this; linarith
    · exact (gpos x h1).ne'
  obtain ⟨v1, v2, v3⟩ := Vof_cont (D1 σ) (D2 σ) (D3 σ) (g0 σ) (g2 σ) (by linarith) gn
  have dF1 : ∀ x, 0 ≤ x → |heat σ (deriv F) x| ≤ C' * Real.exp (-(c / 2 * x)) := fun x hx => by
    have := e1 σ hσ1 x; rw [abs_of_nonneg hx] at this
    exact this.trans (mul_le_mul (A12.trans k2) (ec x hx) (Real.exp_pos _).le hC'0.le)
  let P : Prof (c / 2) C' :=
    { F := heat σ F, F1 := heat σ (deriv F), V := Vof (heat σ F), b := heat σ (deriv F) 0, B := B
      F_cont := continuous_iff_continuousAt.2 fun x => (D1 σ x).continuousAt
      F1_cont := continuous_iff_continuousAt.2 fun x => (D2 σ x).continuousAt
      V_cont := v3
      F0 := g0 σ, F1_0 := rfl
      hF := fun x _ => D1 σ x
      hF1 := fun x hx => (D2 σ x).congr_deriv (by rw [v1 x hx.ne']; have := (gpos x hx).ne'; field_simp)
      c_pos := half_pos hc, c_le := by linarith, C_ge := by linarith, b_ge := lb1
      F_ge := lb
      F_le := fun x _ => ((le_abs_self _).trans (heat_le b0 σ x)).trans k1
      F_lim := fun x hx => by
        have a1 := d0 σ hσ0 hσ1 x hx; have a2 := hlim x hx
        have a3 : |heat σ F x - B| ≤ |heat σ F x - F x| + |F x - B| := abs_sub_le _ _ _
        have a4 : A2 * min x 1 * Real.exp (-(c * x)) * σ ≤ A2 * 1 * Real.exp (-(c * x)) * 1 := by gcongr; exact min_le_right _ _
        calc _ ≤ (A + A2) * Real.exp (-(c * x)) := by linarith
          _ ≤ _ := mul_le_mul k4 (ec x hx) (Real.exp_pos _).le hC'0.le
      F1_dec := dF1
      V_dec := fun x hx => by
        rcases hx.eq_or_lt with h0 | h0
        · rw [← h0, v2, abs_div, abs_neg, abs_of_pos (by linarith : 0 < heat σ (deriv F) 0)]
          have := e3 σ hσ1 0; simp only [abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at this ⊢
          calc _ ≤ A2 / (c / 2) := by gcongr; exact this.trans A12
            _ = 2 * A2 / c := by field_simp
            _ ≤ _ := k3
        · have m0 : 0 < min x 1 := lt_min h0 one_pos
          rw [v1 x h0.ne', abs_div, abs_neg, abs_of_pos (gpos x h0)]
          calc _ ≤ A2 * min x 1 * Real.exp (-(c * x)) / (c / 2 * min x 1) := div_le_div₀ (by positivity) (e2' σ hσ1 x hx) (by positivity) (lb x hx)
            _ = 2 * A2 / c * Real.exp (-(c * x)) := by field_simp
            _ ≤ _ := mul_le_mul k3 (ec x hx) (Real.exp_pos _).le hC'0.le }
  refine ⟨P, rfl, rfl, rfl, rfl, hb1.trans (by gcongr; exact A12.trans k2), fun x hx => ?_, fun x hx => ?_⟩
  · refine (d0 σ hσ0 hσ1 x hx).trans ?_
    calc _ ≤ C' * 1 * Real.exp (-(c / 2 * x)) * σ := by gcongr ?_ * ?_ * ?_ * σ; exacts [min_le_right _ _, ec x hx]
      _ = _ := by ring
  · refine (d1 σ hσ0 hσ1 x hx).trans ?_
    calc _ ≤ C' * Real.exp (-(c / 2 * x)) * σ := by gcongr ?_ * ?_ * σ; exacts [A12.trans k2, ec x hx]
      _ = _ := by ring

end HypN

end

end Tearing
