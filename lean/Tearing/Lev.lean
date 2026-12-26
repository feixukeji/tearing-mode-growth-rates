import Tearing.Embed

/-! # The level set condition (used in place of monotonicity) -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

variable {c C : ℝ} (P : Prof c C)

/-- every level set of `F` on `x > 0` is a null set -/
def Prof.Lev : Prop := ∀ y : ℝ, volume {x : ℝ | 0 < x ∧ P.F x = y} = 0

theorem Prof.Mono.lev {P : Prof c C} (hP : P.Mono) : P.Lev := by
  intro y
  have hm : StrictMonoOn P.F (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) P.F_cont.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(P.hF x hx).deriv]; exact hP.F1_pos x (le_of_lt hx)
  have : {x : ℝ | 0 < x ∧ P.F x = y}.Subsingleton := fun a ha b hb => hm.injOn (le_of_lt ha.1) (le_of_lt hb.1) (ha.2.trans hb.2.symm)
  exact this.measure_zero _

theorem lev_unif {P : Prof c C} (hP : P.Lev) {ka : ℝ} (hka : 0 < ka) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (hg0 : ∀ x > 0, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ0 > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ0 → ∀ k r0 : ℝ, ka ≤ k → ∫ x in Ioi (0:ℝ), g x * (ρ ^ 2 / (bf P k r0 x ^ 2 + ρ ^ 2)) ≤ ε := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / ((n:ℝ) + 1) ∧ ∃ y ∈ Icc (-1:ℝ) (C ^ 2 + 1), ε < ∫ x in Ioi (0:ℝ), g x * (ρ ^ 2 / (ka ^ 4 * (P.F x ^ 2 - y) ^ 2 + ρ ^ 2)) := by
    intro n
    obtain ⟨ρ, h1, h2, k, r0, h3, h4⟩ := hcon (1 / ((n:ℝ) + 1)) (by positivity)
    have hk : 0 < k := hka.trans_le h3
    set y := max (-1) (min (C ^ 2 + 1) (-r0 / k ^ 2)) with hy
    have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
    have hyI : y ∈ Icc (-1:ℝ) (C ^ 2 + 1) := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    refine ⟨ρ, h1, h2, y, hyI, h4.trans_le ?_⟩
    have hF : ∀ x > 0, ka ^ 4 * (P.F x ^ 2 - y) ^ 2 ≤ bf P k r0 x ^ 2 := fun x hx => by
      have f0 : 0 ≤ P.F x ^ 2 := sq_nonneg _
      have f1 : P.F x ^ 2 ≤ C ^ 2 := by have := P.F_le x (le_of_lt hx); have := P.F_nonneg (le_of_lt hx); gcongr
      have e : bf P k r0 x = k ^ 2 * (P.F x ^ 2 - -r0 / k ^ 2) := by unfold bf; field_simp; ring
      have h5 : (P.F x ^ 2 - y) ^ 2 ≤ (P.F x ^ 2 - -r0 / k ^ 2) ^ 2 := by
        set t := -r0 / k ^ 2
        rcases le_total t (-1) with a | a
        · have e1 : y = -1 := by rw [hy, min_eq_right (by linarith), max_eq_left a]
          rw [e1]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        · rcases le_total t (C ^ 2 + 1) with b | b
          · have e1 : y = t := by rw [hy, min_eq_right b, max_eq_right a]
            rw [e1]
          · have e1 : y = C ^ 2 + 1 := by rw [hy, min_eq_left b, max_eq_right (by linarith)]
            rw [e1, sub_sq_comm, sub_sq_comm _ t]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      calc _ ≤ k ^ 4 * (P.F x ^ 2 - -r0 / k ^ 2) ^ 2 := by gcongr
        _ = _ := by rw [e]; ring
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have := hg0 x hx; simp only [Pi.zero_apply]; positivity
    · refine hg.mono' ?_ ?_
      · refine hg.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
        exact continuous_const.div ((continuous_const.mul (((P.F_cont.pow 2).sub continuous_const).pow 2)).add continuous_const) fun x =>
          (by positivity : (0:ℝ) < ka ^ 4 * (P.F x ^ 2 - y) ^ 2 + ρ ^ 2).ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have h0 := hg0 x hx
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right h0 (by rw [div_le_one (by positivity)]; nlinarith [show 0 ≤ ka ^ 4 * (P.F x ^ 2 - y) ^ 2 by positivity])
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h0 := hg0 x hx
      have := hF x hx
      gcongr
  choose ρ h1 h2 y hy h3 using h1
  obtain ⟨y0, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hy
  have hρ0 : Tendsto (fun n => ρ (φ n)) atTop (𝓝 0) := by
    have h5 : Tendsto ρ atTop (𝓝 0) := squeeze_zero (fun n => (h1 n).le) h2 tendsto_one_div_add_atTop_nhds_zero_nat
    exact h5.comp hφ.tendsto_atTop
  have hnull : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), P.F x ^ 2 ≠ y0 := by
    have h6 := hP (√y0)
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
    refine measure_mono_null (fun x hx => ?_) h6
    simp only [mem_setOf_eq, Classical.not_imp, not_not] at hx
    exact ⟨hx.1, by rw [← hx.2, Real.sqrt_sq (P.F_nonneg (le_of_lt hx.1))]⟩
  have hdct : Tendsto (fun n => ∫ x in Ioi (0:ℝ), g x * (ρ (φ n) ^ 2 / (ka ^ 4 * (P.F x ^ 2 - y (φ n)) ^ 2 + ρ (φ n) ^ 2))) atTop (𝓝 (∫ x in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence g ?_ hg ?_ ?_
    · intro n
      refine hg.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      have := h1 (φ n)
      exact continuous_const.div ((continuous_const.mul (((P.F_cont.pow 2).sub continuous_const).pow 2)).add continuous_const) fun x =>
        (by positivity : (0:ℝ) < ka ^ 4 * (P.F x ^ 2 - y (φ n)) ^ 2 + ρ (φ n) ^ 2).ne'
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h0 := hg0 x hx
      have := h1 (φ n)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right h0 (by rw [div_le_one (by positivity)]; nlinarith [show 0 ≤ ka ^ 4 * (P.F x ^ 2 - y (φ n)) ^ 2 by positivity])
    · filter_upwards [hnull] with x hx
      have h7 : Tendsto (fun n => ka ^ 4 * (P.F x ^ 2 - y (φ n)) ^ 2 + ρ (φ n) ^ 2) atTop (𝓝 (ka ^ 4 * (P.F x ^ 2 - y0) ^ 2 + 0 ^ 2)) :=
        (((tendsto_const_nhds.sub hlim).pow 2).const_mul _).add (hρ0.pow 2)
      have h8 : ka ^ 4 * (P.F x ^ 2 - y0) ^ 2 + 0 ^ 2 ≠ 0 := by
        have : 0 < (P.F x ^ 2 - y0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hx)
        positivity
      have := ((hρ0.pow 2).div h7 h8).const_mul (g x)
      simpa using this
  rw [integral_zero] at hdct
  have := ge_of_tendsto' hdct fun n => (h3 (φ n)).le
  linarith

/-- the weight in the commutator term -/
theorem FF1_int : IntegrableOn (fun x => |P.F x * P.F1 x|) (Ioi 0) := by
  have hC := P.C_pos
  have h2 : IntegrableOn (fun x : ℝ => C ^ 2 * Real.exp (-c * x)) (Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith [P.c_pos] : -c < 0) 0).const_mul _
  refine h2.mono' ((P.F_cont.mul P.F1_cont).abs.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx : 0 ≤ x := le_of_lt hx
  rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (P.F_nonneg hx)]
  calc _ ≤ C * (C * Real.exp (-(c * x))) := by have := P.F_nonneg hx; gcongr; exacts [P.F_le x hx, P.F1_dec x hx]
    _ = _ := by rw [neg_mul]; ring

theorem VF_int : IntegrableOn (fun x => (|P.V x| * P.F x) ^ 2) (Ioi 0) := by
  have hC := P.C_pos
  have h2 : IntegrableOn (fun x : ℝ => C ^ 4 * Real.exp (-c * x)) (Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith [P.c_pos] : -c < 0) 0).const_mul _
  refine h2.mono' (((P.V_cont.abs.mul P.F_cont).pow 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx : 0 ≤ x := le_of_lt hx
  have hF := P.F_nonneg hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h5 := P.exp_le_one hx
  have h6 := Real.exp_pos (-(c * x))
  calc _ ≤ (C * Real.exp (-(c * x)) * C) ^ 2 := by gcongr; exacts [P.V_dec x hx, P.F_le x hx]
    _ = C ^ 4 * (Real.exp (-(c * x)) * Real.exp (-(c * x))) := by ring
    _ ≤ C ^ 4 * (Real.exp (-(c * x)) * 1) := by gcongr
    _ = _ := by rw [neg_mul]; ring

end

end Tearing
