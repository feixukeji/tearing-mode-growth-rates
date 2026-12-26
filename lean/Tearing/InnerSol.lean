import Tearing.Laplace
import Tearing.BetaReal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Explicit solution of the varying-flux layer equations

For `α > -1` the function `M(Y) = 1 + ∫₀¹ (1-t)^α ∂ₜ[(1+t)^{-α-3/2} e^{-tY}] dt` solves
`2Y M''' + M'' - (4α+1+2Y) M' - 2M = 0`.
-/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

variable {α : ℝ}

/-- the weight `(1-t)^α (1+t)^{-α-5/2}` -/
def wt (α t : ℝ) : ℝ := (1 - t) ^ α * (1 + t) ^ (-α - 5/2)

theorem rpow_one_sub_integrable (hα : -1 < α) : IntegrableOn (fun u : ℝ => (1 - u) ^ α) (Ioo 0 1) := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ α) volume 0 1 := intervalIntegral.intervalIntegrable_rpow' hα
  have h2 := (h1.comp_sub_left 1).symm
  simp only [sub_zero, sub_self] at h2
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h2

theorem wt_integrable (hα : -1 < α) : IntegrableOn (wt α) (Ioo 0 1) := by
  have hc : ContinuousOn (fun t : ℝ => (1 + t) ^ (-α - 5/2)) (Icc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (by linarith [hx.1]))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine Integrable.mul_bdd (c := K) (rpow_one_sub_integrable hα)
    ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
  exact (ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun u hu => hK u (Ioo_subset_Icc_self hu))

theorem wt_bdd (α : ℝ) : ∃ A, 0 ≤ A ∧ ∀ u ∈ Ioo (0:ℝ) (1/2), |wt α u| ≤ A := by
  have hc : ContinuousOn (wt α) (Icc 0 (1/2)) :=
    (ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (by linarith [hx.2]))).mul
      (ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (by linarith [hx.1])))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨K, (norm_nonneg _).trans (hK 0 (by norm_num)), fun u hu => hK u (Ioo_subset_Icc_self hu)⟩

/-- `W n Y = ∫₀¹ tⁿ (1-t)^α (1+t)^{-α-5/2} e^{-tY} dt` -/
def W (α : ℝ) (n : ℕ) (Y : ℝ) : ℝ := Lap (fun t => t ^ n * wt α t) Y

theorem pow_wt_integrable (hα : -1 < α) (n : ℕ) :
    IntegrableOn (fun t => t ^ n * wt α t) (Ioo 0 1) := by
  refine Integrable.bdd_mul (c := 1) (wt_integrable hα) (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
  rw [norm_pow, Real.norm_of_nonneg hu.1.le]
  exact pow_le_one₀ hu.1.le hu.2.le

theorem W_hasDerivAt (hα : -1 < α) (n : ℕ) (Y : ℝ) : HasDerivAt (W α n) (-W α (n + 1) Y) Y := by
  refine (Lap_hasDerivAt (pow_wt_integrable hα n) Y).congr_deriv ?_
  unfold W; congr 2; ext u; ring

/-- the integration by parts relations -/
theorem W_rel (hα : -1 < α) (n : ℕ) (Y : ℝ) :
    Y * (W α n Y - W α (n + 2) Y) = (if n = 0 then 1 else 0) +
      n * (W α (n - 1) Y - W α (n + 1) Y) - (2 * α + 5/2) * W α n Y + 1/2 * W α (n + 1) Y := by
  have hi := pow_wt_integrable hα
  set G : ℝ → ℝ := fun t => t ^ n * ((1 - t) ^ (α + 1) * (1 + t) ^ (-α - 3/2)) with hG
  set G' : ℝ → ℝ := fun t => ((n:ℝ) * (t ^ (n - 1) * wt α t) + (-(n:ℝ)) * (t ^ (n + 1) * wt α t)) +
    ((-(2 * α + 5/2)) * (t ^ n * wt α t) + (1/2) * (t ^ (n + 1) * wt α t)) with hG'
  have hsplit : ∀ t ∈ Ioo (0:ℝ) 1, (1 - t) ^ (α + 1) = (1 - t) * (1 - t) ^ α ∧
      (1 + t) ^ (-α - 3/2) = (1 + t) * (1 + t) ^ (-α - 5/2) := by
    intro t ht
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have h2 : 0 < 1 + t := by linarith [ht.1]
    constructor
    · rw [Real.rpow_add_one h1.ne', mul_comm]
    · have : -α - 3/2 = (-α - 5/2) + 1 := by ring
      rw [this, Real.rpow_add_one h2.ne', mul_comm]
  have key := Lap_ibp (G := G) (G' := G')
    (by
      refine (continuousOn_pow n).mul (ContinuousOn.mul ?_ ?_)
      · exact ContinuousOn.rpow_const (by fun_prop) (fun x _ => Or.inr (by linarith))
      · exact ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (by linarith [hx.1])))
    (by
      intro t ht
      have h1 : 0 < 1 - t := by linarith [ht.2]
      have h2 : 0 < 1 + t := by linarith [ht.1]
      have d1 : HasDerivAt (fun t : ℝ => (1 - t) ^ (α + 1)) (-(α + 1) * (1 - t) ^ α) t := by
        have : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := hd_one_sub t
        refine (this.rpow_const (p := α + 1) (Or.inl h1.ne')).congr_deriv ?_
        rw [add_sub_cancel_right]; ring
      have d2 : HasDerivAt (fun t : ℝ => (1 + t) ^ (-α - 3/2))
          ((-α - 3/2) * (1 + t) ^ (-α - 5/2)) t := by
        have : HasDerivAt (fun t : ℝ => 1 + t) 1 t := hd_one_add t
        refine (this.rpow_const (p := -α - 3/2) (Or.inl h2.ne')).congr_deriv ?_
        have : -α - 3/2 - 1 = -α - 5/2 := by ring
        rw [this]; ring
      refine ((hasDerivAt_pow n t).mul (d1.mul d2)).congr_deriv ?_
      obtain ⟨e1, e2⟩ := hsplit t ht
      simp only [hG', wt, Pi.mul_apply]
      rw [e1, e2]
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp; ring
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring)
    ((((hi (n - 1)).const_mul _).add ((hi (n + 1)).const_mul _)).add
      (((hi n).const_mul _).add ((hi (n + 1)).const_mul _))) Y
  have e1 : Lap G Y = W α n Y - W α (n + 2) Y := by
    have : Lap G Y = Lap (fun t => t ^ n * wt α t + (-1) * (t ^ (n + 2) * wt α t)) Y := by
      apply Lap_congr; intro t ht
      obtain ⟨e1, e2⟩ := hsplit t ht
      simp only [hG, wt]; rw [e1, e2]; ring
    rw [this, Lap_add (hi n) ((hi (n + 2)).const_mul _), Lap_smul]; unfold W; ring
  have e2 : Lap G' Y = (n * W α (n - 1) Y + (-n) * W α (n + 1) Y) +
      ((-(2 * α + 5/2)) * W α n Y + 1/2 * W α (n + 1) Y) := by
    have j1 : IntegrableOn (fun t => (n:ℝ) * (t ^ (n - 1) * wt α t)) (Ioo 0 1) := (hi (n - 1)).const_mul _
    have j2 : IntegrableOn (fun t => (-(n:ℝ)) * (t ^ (n + 1) * wt α t)) (Ioo 0 1) := (hi (n + 1)).const_mul _
    have j3 : IntegrableOn (fun t => (-(2 * α + 5/2)) * (t ^ n * wt α t)) (Ioo 0 1) := (hi n).const_mul _
    have j4 : IntegrableOn (fun t => (1/2 : ℝ) * (t ^ (n + 1) * wt α t)) (Ioo 0 1) := (hi (n + 1)).const_mul _
    have j12 : IntegrableOn (fun t => (n:ℝ) * (t ^ (n - 1) * wt α t) + (-(n:ℝ)) * (t ^ (n + 1) * wt α t))
      (Ioo 0 1) := j1.add j2
    have j34 : IntegrableOn (fun t => (-(2 * α + 5/2)) * (t ^ n * wt α t) + (1/2 : ℝ) * (t ^ (n + 1) * wt α t))
      (Ioo 0 1) := j3.add j4
    simp only [hG']
    rw [Lap_add j12 j34, Lap_add j1 j2, Lap_add j3 j4, Lap_smul, Lap_smul, Lap_smul, Lap_smul]
    rfl
  have e3 : G 1 = 0 := by simp [hG, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  have e4 : G 0 = if n = 0 then 1 else 0 := by
    by_cases h : n = 0 <;> simp [hG, h]
  rw [e1, e2, e3, e4] at key
  rw [key]; ring

/-- the unnormalised derivative of the displacement, as a function of `Y` -/
def M (α Y : ℝ) : ℝ := 1 - (α + 3/2) * W α 0 Y - Y * (W α 0 Y + W α 1 Y)
/-- `M'` -/
def M1 (α Y : ℝ) : ℝ := (α + 3/2) * W α 1 Y - W α 0 Y - W α 1 Y + Y * (W α 1 Y + W α 2 Y)
/-- `M''` -/
def M2 (α Y : ℝ) : ℝ := -(α + 3/2) * W α 2 Y + 2 * (W α 1 Y + W α 2 Y) - Y * (W α 2 Y + W α 3 Y)
/-- `M'''` -/
def M3 (α Y : ℝ) : ℝ := (α + 3/2) * W α 3 Y - 3 * (W α 2 Y + W α 3 Y) + Y * (W α 3 Y + W α 4 Y)

theorem M_hasDerivAt (hα : -1 < α) (Y : ℝ) : HasDerivAt (M α) (M1 α Y) Y := by
  have h0 := W_hasDerivAt hα 0 Y
  have h1 := W_hasDerivAt hα 1 Y
  refine (((h0.const_mul (α + 3/2)).const_sub 1).sub ((hasDerivAt_id Y).mul (h0.add h1))).congr_deriv ?_
  simp only [M1, id, Pi.add_apply]; ring

theorem M1_hasDerivAt (hα : -1 < α) (Y : ℝ) : HasDerivAt (M1 α) (M2 α Y) Y := by
  have h0 := W_hasDerivAt hα 0 Y
  have h1 := W_hasDerivAt hα 1 Y
  have h2 := W_hasDerivAt hα 2 Y
  refine ((((h1.const_mul (α + 3/2)).sub h0).sub h1).add
    ((hasDerivAt_id Y).mul (h1.add h2))).congr_deriv ?_
  simp only [M2, id, Pi.add_apply]; ring

theorem M2_hasDerivAt (hα : -1 < α) (Y : ℝ) : HasDerivAt (M2 α) (M3 α Y) Y := by
  have h1 := W_hasDerivAt hα 1 Y
  have h2 := W_hasDerivAt hα 2 Y
  have h3 := W_hasDerivAt hα 3 Y
  refine (((h2.const_mul (-(α + 3/2))).add ((h1.add h2).const_mul 2)).sub
    ((hasDerivAt_id Y).mul (h2.add h3))).congr_deriv ?_
  simp only [M3, id, Pi.add_apply]; ring

/-- the third order equation -/
theorem M_ode (hα : -1 < α) (Y : ℝ) :
    2 * Y * M3 α Y + M2 α Y - (4 * α + 1 + 2 * Y) * M1 α Y - 2 * M α Y = 0 := by
  have r0 := W_rel hα 0 Y
  have r1 := W_rel hα 1 Y
  have r2 := W_rel hα 2 Y
  norm_num at r0 r1 r2
  unfold M M1 M2 M3
  linear_combination 2 * r0 + (1 - 2 * α - 2 * Y) * r1 - 2 * Y * r2

theorem M_init (hα : -1 < α) : (4 * α + 1) * M α 0 + M1 α 0 = 2 * α := by
  have r0 := W_rel hα 0 0
  norm_num at r0
  unfold M M1
  linear_combination (-2 * α - 1) * r0

theorem wt_le {a0 : ℝ} (ha : -1 < a0) {α : ℝ} (h : a0 ≤ α) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    |wt α u| ≤ (1 - u) ^ a0 := by
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have h2 : 0 < 1 + u := by linarith [hu.1]
  have h3 : (1 - u) ^ α ≤ (1 - u) ^ a0 := Real.rpow_le_rpow_of_exponent_ge h1 (by linarith [hu.1]) h
  have h4 : (1 + u) ^ (-α - 5/2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hu.1]) (by linarith)
  have h5 : 0 ≤ (1 + u) ^ (-α - 5/2) := (Real.rpow_pos_of_pos h2 _).le
  have h6 : 0 ≤ (1 - u) ^ α := (Real.rpow_pos_of_pos h1 _).le
  rw [wt, abs_of_nonneg (mul_nonneg h6 h5)]
  calc _ ≤ (1 - u) ^ a0 * 1 := mul_le_mul h3 h4 h5 (h6.trans h3)
    _ = _ := mul_one _

/-- decay of the Laplace integrals, uniformly in `α ≥ a0 > -1` -/
theorem W_decay_u {a0 : ℝ} (ha : -1 < a0) (n : ℕ) : ∃ K, 0 ≤ K ∧ ∀ α, a0 ≤ α → ∀ Y, 0 ≤ Y → |W α n Y| ≤ K ∧
    Y ^ (n + 1) * |W α n Y| ≤ K := by
  set J := ∫ u in Ioo (0:ℝ) 1, (1 - u) ^ a0 with hJ
  have iJ := rpow_one_sub_integrable ha
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioo fun u hu => Real.rpow_nonneg (by linarith [hu.2]) _
  set A : ℝ := max 1 ((1/2:ℝ) ^ a0) with hA
  have hA0 : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  refine ⟨J + (n.factorial * A + 2 * (n + 1).factorial * J), by positivity, fun α hα Y hY => ?_⟩
  have hα' : -1 < α := ha.trans_le hα
  have h1 := pow_wt_integrable hα' n
  have b1 : ∫ u in Ioo (0:ℝ) 1, |wt α u| ≤ J :=
    setIntegral_mono_on (wt_integrable hα').abs iJ measurableSet_Ioo fun u hu => wt_le ha hα hu
  have b2 : ∫ u in Ioo (0:ℝ) 1, |u ^ n * wt α u| ≤ J :=
    setIntegral_mono_on h1.abs iJ measurableSet_Ioo fun u hu => by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hu.1.le n)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu.1.le hu.2.le)).trans (wt_le ha hα hu)
  have b3 : ∀ u ∈ Ioo (0:ℝ) (1/2), |wt α u| ≤ A := fun u hu => by
    refine (wt_le ha hα ⟨hu.1, by linarith [hu.2]⟩).trans ?_
    rcases le_total 0 a0 with h | h
    · exact (Real.rpow_le_one (by linarith [hu.2]) (by linarith [hu.1]) h).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.2]) h
  have c0 : 0 ≤ n.factorial * A + 2 * (n + 1).factorial * J := by positivity
  constructor
  · have h2 : |W α n Y| ≤ ∫ u in Ioo (0:ℝ) 1, |u ^ n * wt α u| := Lap_abs_le h1 hY
    linarith
  · have := Lap_decay (wt_integrable hα') hA0 b3 n hY
    have e : Y ^ (n + 1) * |W α n Y| = Y ^ (n + 1) * |Lap (fun u => u ^ n * wt α u) Y| := rfl
    have b4 : 2 * ((n + 1).factorial : ℝ) * ∫ u in Ioo (0:ℝ) 1, |wt α u| ≤ 2 * (n + 1).factorial * J := by gcongr
    rw [e]; linarith

theorem W_decay (hα : -1 < α) (n : ℕ) : ∃ K, 0 ≤ K ∧ ∀ Y, 0 ≤ Y → |W α n Y| ≤ K ∧
    Y ^ (n + 1) * |W α n Y| ≤ K := by
  obtain ⟨K, h, h1⟩ := W_decay_u hα n
  exact ⟨K, h, h1 α le_rfl⟩

/-- decay of `M, M', M''` -/
theorem M_decay_u {a0 a1 : ℝ} (ha : -1 < a0) (ha1 : 0 ≤ a1) : ∃ K, 0 ≤ K ∧ ∀ α, a0 ≤ α → |α| ≤ a1 → ∀ Y, 0 ≤ Y →
    (1 + Y) * |M α Y| ≤ K ∧ (1 + Y) ^ 2 * |M1 α Y| ≤ K ∧ (1 + Y) * |M2 α Y| ≤ K := by
  obtain ⟨K0, h00, h0⟩ := W_decay_u ha 0
  obtain ⟨K1, h10, h1⟩ := W_decay_u ha 1
  obtain ⟨K2, h20, h2⟩ := W_decay_u ha 2
  obtain ⟨K3, h30, h3⟩ := W_decay_u ha 3
  set c := a1 + 10 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨100 * c * (K0 + K1 + K2 + K3), by positivity, fun α hα0 hαa => ?_⟩
  have hα : -1 < α := ha.trans_le hα0
  replace h0 := h0 α hα0; replace h1 := h1 α hα0; replace h2 := h2 α hα0; replace h3 := h3 α hα0
  -- weighted versions
  have g0 : ∀ Y, 0 ≤ Y → (1 + Y) * |W α 0 Y| ≤ 2 * K0 := fun Y hY => by
    obtain ⟨a, b⟩ := h0 Y hY; simp only [zero_add, pow_one] at b; linarith
  have g1 : ∀ Y, 0 ≤ Y → (1 + Y) ^ 2 * |W α 1 Y| ≤ 4 * K1 := fun Y hY => by
    obtain ⟨a, b⟩ := h1 Y hY
    have : (1 + Y) ^ 2 ≤ 2 + 2 * Y ^ (1 + 1) := by
      norm_num; nlinarith [sq_nonneg (Y - 1)]
    calc _ ≤ (2 + 2 * Y ^ (1 + 1)) * |W α 1 Y| := by gcongr
      _ ≤ _ := by linarith
  have g2 : ∀ Y, 0 ≤ Y → (1 + Y) ^ 3 * |W α 2 Y| ≤ 8 * K2 := fun Y hY => by
    obtain ⟨a, b⟩ := h2 Y hY
    have : (1 + Y) ^ 3 ≤ 4 + 4 * Y ^ (2 + 1) := by
      norm_num; nlinarith [mul_nonneg (add_nonneg zero_le_one hY) (sq_nonneg (Y - 1))]
    calc _ ≤ (4 + 4 * Y ^ (2 + 1)) * |W α 2 Y| := by gcongr
      _ ≤ _ := by linarith
  have g3 : ∀ Y, 0 ≤ Y → (1 + Y) ^ 3 * |W α 3 Y| ≤ 16 * K3 := fun Y hY => by
    obtain ⟨a, b⟩ := h3 Y hY
    have : (1 + Y) ^ 3 ≤ 8 + 8 * Y ^ (3 + 1) := by
      rcases le_total Y 1 with h | h
      · have : (1 + Y) ^ 3 ≤ 2 ^ 3 := by gcongr; linarith
        have : 0 ≤ Y ^ (3 + 1) := by positivity
        linarith
      · have e1 : (1 + Y) ^ 3 ≤ (2 * Y) ^ 3 := by gcongr; linarith
        have e2 : Y ^ 3 ≤ Y ^ (3 + 1) := pow_le_pow_right₀ h (by norm_num)
        nlinarith
    calc _ ≤ (8 + 8 * Y ^ (3 + 1)) * |W α 3 Y| := by gcongr
      _ ≤ _ := by linarith
  intro Y hY
  have r0 := W_rel hα 0 Y
  have r1 := W_rel hα 1 Y
  norm_num at r0 r1
  have b0 := g0 Y hY; have b1 := g1 Y hY; have b2 := g2 Y hY; have b3 := g3 Y hY
  have y1 : 1 ≤ 1 + Y := by linarith
  have ha : |α| ≤ c := by rw [hc]; linarith
  have hc1 : 10 ≤ c := by rw [hc]; linarith
  -- consequences
  have k0 := mul_nonneg hc0 h00
  have k1 := mul_nonneg hc0 h10
  have k2 := mul_nonneg hc0 h20
  have k3 := mul_nonneg hc0 h30
  have p0 := abs_nonneg (W α 0 Y); have p1 := abs_nonneg (W α 1 Y)
  have p2 := abs_nonneg (W α 2 Y); have p3 := abs_nonneg (W α 3 Y)
  have q1 : (1 + Y) * |W α 1 Y| ≤ 4 * K1 := by
    refine le_trans ?_ b1; gcongr; nlinarith
  have q2 : (1 + Y) ^ 2 * |W α 2 Y| ≤ 8 * K2 := by
    refine le_trans ?_ b2; gcongr; nlinarith [sq_nonneg (1 + Y)]
  have q3 : (1 + Y) ^ 2 * |W α 3 Y| ≤ 16 * K3 := by
    refine le_trans ?_ b3; gcongr; nlinarith [sq_nonneg (1 + Y)]
  have q2' : (1 + Y) * |W α 2 Y| ≤ 8 * K2 := by
    refine le_trans ?_ q2; gcongr; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have e : M α Y = (α + 1) * W α 0 Y - 1/2 * W α 1 Y - Y * W α 2 Y - Y * W α 1 Y := by
      unfold M; linear_combination -r0
    have : |M α Y| ≤ c * |W α 0 Y| + |W α 1 Y| + (1 + Y) * |W α 2 Y| + (1 + Y) * |W α 1 Y| := by
      rw [e]
      have t1 : |(α + 1) * W α 0 Y| ≤ c * |W α 0 Y| := by
        rw [abs_mul]; gcongr
        exact (abs_add_le _ _).trans (by rw [abs_one, hc]; linarith)
      have t2 : |1/2 * W α 1 Y| ≤ |W α 1 Y| := by rw [abs_mul]; norm_num; linarith
      have t3 : |Y * W α 2 Y| ≤ (1 + Y) * |W α 2 Y| := by rw [abs_mul, abs_of_nonneg hY]; gcongr; linarith
      have t4 : |Y * W α 1 Y| ≤ (1 + Y) * |W α 1 Y| := by rw [abs_mul, abs_of_nonneg hY]; gcongr; linarith
      calc _ ≤ |(α + 1) * W α 0 Y| + |1/2 * W α 1 Y| + |Y * W α 2 Y| + |Y * W α 1 Y| :=
            (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)) _)
        _ ≤ _ := by linarith
    calc (1 + Y) * |M α Y| ≤ (1 + Y) * (c * |W α 0 Y| + |W α 1 Y| + (1 + Y) * |W α 2 Y| +
          (1 + Y) * |W α 1 Y|) := by gcongr
      _ = c * ((1 + Y) * |W α 0 Y|) + (1 + Y) * |W α 1 Y| + (1 + Y) ^ 2 * |W α 2 Y| +
          (1 + Y) ^ 2 * |W α 1 Y| := by ring
      _ ≤ c * (2 * K0) + 4 * K1 + 8 * K2 + 4 * K1 := by gcongr
      _ ≤ _ := by nlinarith
  · have e : M1 α Y = -(α + 2) * W α 1 Y - 1/2 * W α 2 Y + Y * W α 3 Y + Y * W α 2 Y := by
      unfold M1; linear_combination r1
    have : |M1 α Y| ≤ c * |W α 1 Y| + |W α 2 Y| + (1 + Y) * |W α 3 Y| + (1 + Y) * |W α 2 Y| := by
      rw [e]
      have t1 : |-(α + 2) * W α 1 Y| ≤ c * |W α 1 Y| := by
        rw [abs_mul, abs_neg]; gcongr
        exact (abs_add_le _ _).trans (by rw [abs_two, hc]; linarith)
      have t2 : |1/2 * W α 2 Y| ≤ |W α 2 Y| := by rw [abs_mul]; norm_num; linarith
      have t3 : |Y * W α 3 Y| ≤ (1 + Y) * |W α 3 Y| := by rw [abs_mul, abs_of_nonneg hY]; gcongr; linarith
      have t4 : |Y * W α 2 Y| ≤ (1 + Y) * |W α 2 Y| := by rw [abs_mul, abs_of_nonneg hY]; gcongr; linarith
      calc _ ≤ |-(α + 2) * W α 1 Y| + |1/2 * W α 2 Y| + |Y * W α 3 Y| + |Y * W α 2 Y| :=
            (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans
              (add_le_add_left (abs_sub _ _) _)) _)
        _ ≤ _ := by linarith
    calc (1 + Y) ^ 2 * |M1 α Y| ≤ (1 + Y) ^ 2 * (c * |W α 1 Y| + |W α 2 Y| + (1 + Y) * |W α 3 Y| +
          (1 + Y) * |W α 2 Y|) := by gcongr
      _ = c * ((1 + Y) ^ 2 * |W α 1 Y|) + (1 + Y) ^ 2 * |W α 2 Y| + (1 + Y) ^ 3 * |W α 3 Y| +
          (1 + Y) ^ 3 * |W α 2 Y| := by ring
      _ ≤ c * (4 * K1) + 8 * K2 + 16 * K3 + 8 * K2 := by gcongr
      _ ≤ _ := by nlinarith
  · have : |M2 α Y| ≤ c * |W α 2 Y| + 2 * |W α 1 Y| + (1 + Y) * |W α 3 Y| + (1 + Y) * |W α 2 Y| := by
      have e : M2 α Y = (-α + 1/2) * W α 2 Y + 2 * W α 1 Y - Y * W α 3 Y - Y * W α 2 Y := by
        unfold M2; ring
      rw [e]
      have t1 : |(-α + 1/2) * W α 2 Y| ≤ c * |W α 2 Y| := by
        rw [abs_mul]; gcongr
        exact (abs_add_le _ _).trans (by rw [abs_neg, hc]; norm_num; linarith)
      have t2 : |2 * W α 1 Y| ≤ 2 * |W α 1 Y| := by rw [abs_mul]; norm_num
      have t3 : |Y * W α 3 Y| ≤ (1 + Y) * |W α 3 Y| := by rw [abs_mul, abs_of_nonneg hY]; gcongr; linarith
      have t4 : |Y * W α 2 Y| ≤ (1 + Y) * |W α 2 Y| := by rw [abs_mul, abs_of_nonneg hY]; gcongr; linarith
      calc _ ≤ |(-α + 1/2) * W α 2 Y| + |2 * W α 1 Y| + |Y * W α 3 Y| + |Y * W α 2 Y| :=
            (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans
              (add_le_add_left (abs_add_le _ _) _)) _)
        _ ≤ _ := by linarith
    calc (1 + Y) * |M2 α Y| ≤ (1 + Y) * (c * |W α 2 Y| + 2 * |W α 1 Y| + (1 + Y) * |W α 3 Y| +
          (1 + Y) * |W α 2 Y|) := by gcongr
      _ = c * ((1 + Y) * |W α 2 Y|) + 2 * ((1 + Y) * |W α 1 Y|) + (1 + Y) ^ 2 * |W α 3 Y| +
          (1 + Y) ^ 2 * |W α 2 Y| := by ring
      _ ≤ c * (8 * K2) + 2 * (4 * K1) + 16 * K3 + 8 * K2 := by gcongr
      _ ≤ _ := by nlinarith

theorem M_decay (hα : -1 < α) : ∃ K, 0 ≤ K ∧ ∀ Y, 0 ≤ Y →
    (1 + Y) * |M α Y| ≤ K ∧ (1 + Y) ^ 2 * |M1 α Y| ≤ K ∧ (1 + Y) * |M2 α Y| ≤ K := by
  obtain ⟨K, h, h1⟩ := M_decay_u (a1 := |α|) hα (abs_nonneg _)
  exact ⟨K, h, h1 α le_rfl le_rfl⟩

/-! ### The integral of `M(r²)` -/

theorem half_wt_integrable (hα : -1 < α) (n : ℕ) :
    IntegrableOn (fun u => u ^ n * wt α u * u ^ (-(1/2) : ℝ)) (Ioo 0 1) := by
  have hb := beta_integrableOn (a := 1/2) (b := α + 1) (by norm_num) (by linarith)
  have hc : ContinuousOn (fun t : ℝ => t ^ n * (1 + t) ^ (-α - 5/2)) (Icc 0 1) :=
    (continuousOn_pow n).mul
      (ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (by linarith [hx.1])))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have := Integrable.mul_bdd (c := K) hb
    ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun u hu => hK u (Ioo_subset_Icc_self hu)))
  refine this.congr (Eventually.of_forall fun u => ?_)
  simp only [wt]
  have e1 : (1/2 : ℝ) - 1 = -(1/2) := by norm_num
  have e2 : α + 1 - 1 = α := by ring
  rw [e1, e2]; ring

/-- the involution `s = (1-t)/(1+t)` -/
theorem integral_invol (g : ℝ → ℝ) :
    ∫ s in Ioo (0:ℝ) 1, 2 / (1 + s) ^ 2 * g ((1 - s) / (1 + s)) = ∫ t in Ioo (0:ℝ) 1, g t := by
  have himg : (fun s : ℝ => (1 - s) / (1 + s)) '' Ioo 0 1 = Ioo 0 1 := by
    have maps : ∀ s ∈ Ioo (0:ℝ) 1, (1 - s) / (1 + s) ∈ Ioo (0:ℝ) 1 := fun s hs => by
      have h1 : 0 < 1 + s := by linarith [hs.1]
      exact ⟨div_pos (by linarith [hs.2]) h1, (div_lt_one h1).2 (by linarith [hs.1])⟩
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact maps x hx
    · intro hy
      refine ⟨(1 - y) / (1 + y), maps y hy, ?_⟩
      have : 1 + y ≠ 0 := by linarith [hy.1]
      simp only; field_simp; ring
  have := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0:ℝ) 1)
    (f := fun s => (1 - s) / (1 + s)) (f' := fun s => -(2 / (1 + s) ^ 2)) measurableSet_Ioo
    (fun s hs => by
      have h1 : 1 + s ≠ 0 := by linarith [hs.1]
      have d1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := hd_one_sub s
      have d2 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := hd_one_add s
      refine ((d1.div d2 h1).congr_deriv ?_).hasDerivWithinAt
      field_simp; ring)
    (fun x hx y hy h => by
      have h1 : 1 + x ≠ 0 := by linarith [hx.1]
      have h2 : 1 + y ≠ 0 := by linarith [hy.1]
      simp only at h
      rw [div_eq_div_iff h1 h2] at h; linarith) g
  rw [himg] at this
  rw [this]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  simp only [smul_eq_mul]
  rw [abs_neg, abs_of_nonneg (by positivity)]

theorem two_rpow_neg (h : ℝ) : (2:ℝ) ^ h > 0 := Real.rpow_pos_of_pos two_pos _

/-- `∫ t^{1/2}(1-t)^α(1+t)^{-α-5/2} dt = 2^{-3/2} B(α+1, 3/2)` -/
theorem J_plus (hα : -1 < α) : ∫ u in Ioo (0:ℝ) 1, u ^ 1 * wt α u * u ^ (-(1/2) : ℝ) =
    2 ^ (-(3/2) : ℝ) * (Real.Gamma (α + 1) * (√Real.pi / 2) / Real.Gamma (α + 5/2)) := by
  rw [← integral_invol]
  have hb := beta_integral (a := α + 1) (b := 3/2) (by linarith) (by norm_num)
  have e0 : α + 1 + 3/2 = α + 5/2 := by ring
  have e00 : Real.Gamma (3/2) = √Real.pi / 2 := by
    have : (3/2 : ℝ) = 1/2 + 1 := by norm_num
    rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [e0, e00] at hb
  rw [← hb, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have h0 := hs.1
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < 1 - s := by linarith [hs.2]
  have a1 : 1 - (1 - s) / (1 + s) = 2 * s / (1 + s) := by field_simp; ring
  have a2 : 1 + (1 - s) / (1 + s) = 2 / (1 + s) := by field_simp; ring
  simp only [wt, pow_one]
  rw [a1, a2, Real.div_rpow (by positivity) h1.le, Real.mul_rpow two_pos.le h0.le,
    Real.div_rpow two_pos.le h1.le, Real.div_rpow h2.le h1.le]
  have b1 : (1 - s) * (1 - s) ^ (-(1/2) : ℝ) = (1 - s) ^ ((3/2:ℝ) - 1) := by
    nth_rewrite 1 [← Real.rpow_one (1 - s)]
    rw [← Real.rpow_add h2]; norm_num
  have b2 : α + 1 - 1 = α := by ring
  have b3 : (2:ℝ) * ((2:ℝ) ^ α * 2 ^ (-α - 5/2)) = 2 ^ (-(3/2) : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one 2]
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
  have b4 : (1 + s) ^ α * (1 + s) ^ (-α - 5/2) * (1 + s) ^ (-(1/2) : ℝ) * (1 + s) ^ 3 = 1 := by
    rw [← Real.rpow_add h1, ← Real.rpow_add h1, ← Real.rpow_natCast (1 + s) 3, ← Real.rpow_add h1]
    have : α + (-α - 5/2) + -(1/2) + ((3:ℕ):ℝ) = 0 := by push_cast; ring
    rw [this, Real.rpow_zero]
  rw [b2, ← b1, ← b3]
  have n1 := (Real.rpow_pos_of_pos h1 α).ne'
  have n2 := (Real.rpow_pos_of_pos h1 (-α - 5/2)).ne'
  have n3 := (Real.rpow_pos_of_pos h1 (-(1/2))).ne'
  generalize (1 + s) ^ α = P1 at n1 b4 ⊢
  generalize (1 + s) ^ (-α - 5/2) = P2 at n2 b4 ⊢
  generalize (1 + s) ^ (-(1/2) : ℝ) = P3 at n3 b4 ⊢
  field_simp
  linear_combination -b4

/-- `∫ t^{-1/2}(1-t)^α(1+t)^{-α-3/2} dt = 2^{-1/2} B(α+1, 1/2)` -/
theorem J_sum (hα : -1 < α) : ∫ u in Ioo (0:ℝ) 1, (1 + u) * wt α u * u ^ (-(1/2) : ℝ) =
    2 ^ (-(1/2) : ℝ) * (Real.Gamma (α + 1) * √Real.pi / Real.Gamma (α + 3/2)) := by
  rw [← integral_invol]
  have hb := beta_integral (a := α + 1) (b := 1/2) (by linarith) (by norm_num)
  have e0 : α + 1 + 1/2 = α + 3/2 := by ring
  rw [e0, Real.Gamma_one_half_eq] at hb
  rw [← hb, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have h0 := hs.1
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < 1 - s := by linarith [hs.2]
  have a1 : 1 - (1 - s) / (1 + s) = 2 * s / (1 + s) := by field_simp; ring
  have a2 : 1 + (1 - s) / (1 + s) = 2 / (1 + s) := by field_simp; ring
  simp only [wt]
  rw [a1, a2, Real.div_rpow (by positivity) h1.le, Real.mul_rpow two_pos.le h0.le,
    Real.div_rpow two_pos.le h1.le, Real.div_rpow h2.le h1.le]
  have b1 : ((1/2:ℝ) - 1) = -(1/2) := by norm_num
  have b2 : α + 1 - 1 = α := by ring
  have b3 : (2:ℝ) ^ 2 * ((2:ℝ) ^ α * 2 ^ (-α - 5/2)) = 2 ^ (-(1/2) : ℝ) := by
    rw [← Real.rpow_natCast 2 2, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  have b4 : (1 + s) ^ α * (1 + s) ^ (-α - 5/2) * (1 + s) ^ (-(1/2) : ℝ) * (1 + s) ^ 3 = 1 := by
    rw [← Real.rpow_add h1, ← Real.rpow_add h1, ← Real.rpow_natCast (1 + s) 3, ← Real.rpow_add h1]
    have : α + (-α - 5/2) + -(1/2) + ((3:ℕ):ℝ) = 0 := by push_cast; ring
    rw [this, Real.rpow_zero]
  rw [b2, b1, ← b3]
  have n1 := (Real.rpow_pos_of_pos h1 α).ne'
  have n2 := (Real.rpow_pos_of_pos h1 (-α - 5/2)).ne'
  have n3 := (Real.rpow_pos_of_pos h1 (-(1/2))).ne'
  generalize (1 + s) ^ α = P1 at n1 b4 ⊢
  generalize (1 + s) ^ (-α - 5/2) = P2 at n2 b4 ⊢
  generalize (1 + s) ^ (-(1/2) : ℝ) = P3 at n3 b4 ⊢
  field_simp
  linear_combination -b4

theorem integrableOn_of_decay {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ}
    (h : ∀ r, 0 ≤ r → (1 + r ^ 2) * |f r| ≤ K) : IntegrableOn f (Ioi 0) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul K).integrableOn
    hf.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun X hX => ?_)
  rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith [h X (le_of_lt hX)]

theorem tendsto_mul_of_decay {f : ℝ → ℝ} {K : ℝ}
    (h : ∀ r, 0 ≤ r → (1 + r ^ 2) * |f r| ≤ K) : Tendsto (fun r => r * f r) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun r => K * r⁻¹) ?_ (by simpa using tendsto_inv_atTop_zero.const_mul K)
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr, ← div_eq_mul_inv, le_div_iff₀ hr]
  have := h r hr.le
  nlinarith [abs_nonneg (f r)]

theorem sq_hasDerivAt (r : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := hd_sq r

/-- `B(α+1,1/2)` up to the Gamma values -/
theorem integral_M (hα : -1 < α) : IntegrableOn (fun r => M α (r ^ 2)) (Ioi 0) ∧
    ∫ r in Ioi (0:ℝ), M α (r ^ 2) =
      (4 * α + 1) * (Real.pi * 2 ^ (-(7/2) : ℝ) * Real.Gamma (α + 1) / Real.Gamma (α + 3/2)) := by
  obtain ⟨K, hK0, hK⟩ := M_decay hα
  have cM : Continuous (fun r : ℝ => M α (r ^ 2)) := continuous_iff_continuousAt.2 fun r =>
    (hd_comp (g := fun r => r ^ 2) (f := M α) (M_hasDerivAt hα (r ^ 2)) (sq_hasDerivAt r)).continuousAt
  have cM1 : Continuous (fun r : ℝ => M1 α (r ^ 2)) := continuous_iff_continuousAt.2 fun r =>
    (hd_comp (g := fun r => r ^ 2) (f := M1 α) (M1_hasDerivAt hα (r ^ 2)) (sq_hasDerivAt r)).continuousAt
  have cM2 : Continuous (fun r : ℝ => M2 α (r ^ 2)) := continuous_iff_continuousAt.2 fun r =>
    (hd_comp (g := fun r => r ^ 2) (f := M2 α) (M2_hasDerivAt hα (r ^ 2)) (sq_hasDerivAt r)).continuousAt
  have dM : ∀ r, 0 ≤ r → (1 + r ^ 2) * |M α (r ^ 2)| ≤ K := fun r _ => (hK _ (sq_nonneg r)).1
  have dM2 : ∀ r, 0 ≤ r → (1 + r ^ 2) * |M2 α (r ^ 2)| ≤ K := fun r _ => (hK _ (sq_nonneg r)).2.2
  have dM1 : ∀ r, 0 ≤ r → (1 + r ^ 2) * |M1 α (r ^ 2)| ≤ K := fun r _ => by
    refine le_trans ?_ (hK _ (sq_nonneg r)).2.1
    gcongr; nlinarith [sq_nonneg r]
  have iM := integrableOn_of_decay cM dM
  have iM1 := integrableOn_of_decay cM1 dM1
  refine ⟨iM, ?_⟩
  -- `M = (r (M''-M))' - (4α+1) M'`
  have hd : ∀ r, HasDerivAt (fun r => r * (M2 α (r ^ 2) - M α (r ^ 2)))
      (M α (r ^ 2) + (4 * α + 1) * M1 α (r ^ 2)) r := by
    intro r
    refine ((hasDerivAt_id r).mul ((hd_comp (g := fun r => r ^ 2) (f := M2 α) (M2_hasDerivAt hα (r ^ 2)) (sq_hasDerivAt r)).sub
      (hd_comp (g := fun r => r ^ 2) (f := M α) (M_hasDerivAt hα (r ^ 2)) (sq_hasDerivAt r)))).congr_deriv ?_
    have := M_ode hα (r ^ 2)
    simp only [id, Pi.sub_apply, Function.comp]
    linear_combination this
  have hlim : Tendsto (fun r => r * (M2 α (r ^ 2) - M α (r ^ 2))) atTop (𝓝 0) := by
    have := (tendsto_mul_of_decay dM2).sub (tendsto_mul_of_decay dM)
    simp only [sub_zero] at this
    exact this.congr fun r => by ring
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun r _ => hd r)
    (iM.add (iM1.const_mul _)) hlim
  rw [integral_add iM (iM1.const_mul _), integral_const_mul] at h1
  -- the integral of `M'`
  have hw := half_wt_integrable hα
  obtain ⟨i0, e0⟩ := integral_Lap_sq (hw 0)
  obtain ⟨i1, e1⟩ := integral_Lap_sq (hw 1)
  have hN : ∀ n, n ≤ 1 → ∀ r, HasDerivAt (fun r => r * W α n (r ^ 2))
      (W α n (r ^ 2) - 2 * r ^ 2 * W α (n + 1) (r ^ 2)) r := by
    intro n _ r
    refine ((hasDerivAt_id r).mul (hd_comp (g := fun r => r ^ 2) (f := W α n)
      (W_hasDerivAt hα n (r ^ 2)) (sq_hasDerivAt r))).congr_deriv ?_
    simp only [id]
    change 1 * W α n (r ^ 2) + r * (-W α (n + 1) (r ^ 2) * (2 * r)) = _
    ring
  obtain ⟨K0, h00, k0⟩ := W_decay hα 0
  obtain ⟨K1, h10, k1⟩ := W_decay hα 1
  have dW0 : ∀ r, 0 ≤ r → (1 + r ^ 2) * |W α 0 (r ^ 2)| ≤ 2 * K0 := fun r _ => by
    obtain ⟨a, b⟩ := k0 _ (sq_nonneg r)
    have b' : r ^ 2 * |W α 0 (r ^ 2)| ≤ K0 := by simpa only [zero_add, pow_one] using b
    linarith
  have dW1 : ∀ r, 0 ≤ r → (1 + r ^ 2) * |W α 1 (r ^ 2)| ≤ 3 * K1 := fun r _ => by
    obtain ⟨a, b⟩ := k1 _ (sq_nonneg r)
    have : 1 + r ^ 2 ≤ 2 * 1 + (r ^ 2) ^ (1 + 1) := by
      generalize r ^ 2 = t
      norm_num; nlinarith [sq_nonneg (t - 1)]
    calc _ ≤ (2 * 1 + (r ^ 2) ^ (1 + 1)) * |W α 1 (r ^ 2)| := by gcongr
      _ = 2 * |W α 1 (r ^ 2)| + (r ^ 2) ^ (1 + 1) * |W α 1 (r ^ 2)| := by ring
      _ ≤ 3 * K1 := by linarith
  set D : ℝ → ℝ := fun r => (W α 0 (r ^ 2) - 2 * r ^ 2 * W α (0 + 1) (r ^ 2)) +
    (W α 1 (r ^ 2) - 2 * r ^ 2 * W α (1 + 1) (r ^ 2)) with hD
  have eD : ∀ r, D r = 2 * ((α + 1) * W α 1 (r ^ 2) - 1/2 * W α 0 (r ^ 2) - M1 α (r ^ 2)) := by
    intro r; simp only [hD, M1]; ring_nf
  have i0' : IntegrableOn (fun r => W α 0 (r ^ 2)) (Ioi 0) := i0
  have i1' : IntegrableOn (fun r => W α 1 (r ^ 2)) (Ioi 0) := i1
  have e0' : ∫ r in Ioi (0:ℝ), W α 0 (r ^ 2) =
    √Real.pi / 2 * ∫ u in Ioo (0:ℝ) 1, u ^ 0 * wt α u * u ^ (-(1/2) : ℝ) := e0
  have e1' : ∫ r in Ioi (0:ℝ), W α 1 (r ^ 2) =
    √Real.pi / 2 * ∫ u in Ioo (0:ℝ) 1, u ^ 1 * wt α u * u ^ (-(1/2) : ℝ) := e1
  have icomb : IntegrableOn (fun r => (α + 1) * W α 1 (r ^ 2) - 1/2 * W α 0 (r ^ 2)) (Ioi 0) :=
    (i1'.const_mul _).sub (i0'.const_mul _)
  have iD : IntegrableOn D (Ioi 0) :=
    ((icomb.sub iM1).const_mul 2).congr (Eventually.of_forall fun r => (eD r).symm)
  have hlD : Tendsto (fun r => r * W α 0 (r ^ 2) + r * W α 1 (r ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_mul_of_decay dW0).add (tendsto_mul_of_decay dW1)
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun r _ => (hN 0 zero_le_one r).add (hN 1 le_rfl r)) iD hlD
  have h3 : ∫ r in Ioi (0:ℝ), D r = 2 * ((α + 1) * ∫ r in Ioi (0:ℝ), W α 1 (r ^ 2)) -
      (∫ r in Ioi (0:ℝ), W α 0 (r ^ 2)) - 2 * ∫ r in Ioi (0:ℝ), M1 α (r ^ 2) := by
    simp_rw [eD]
    rw [integral_const_mul, integral_sub icomb iM1, integral_sub (i1'.const_mul _) (i0'.const_mul _),
      integral_const_mul, integral_const_mul]; ring
  have h2' : ∫ r in Ioi (0:ℝ), D r = 0 := by
    have : ∫ r in Ioi (0:ℝ), D r = 0 - (0 * W α 0 (0 ^ 2) + 0 * W α 1 (0 ^ 2)) := h2
    rw [this]; ring
  have hJs := J_sum hα
  have hJp := J_plus hα
  have hsum : ∫ u in Ioo (0:ℝ) 1, (1 + u) * wt α u * u ^ (-(1/2) : ℝ) =
      (∫ u in Ioo (0:ℝ) 1, u ^ 0 * wt α u * u ^ (-(1/2) : ℝ)) +
      ∫ u in Ioo (0:ℝ) 1, u ^ 1 * wt α u * u ^ (-(1/2) : ℝ) := by
    rw [← integral_add (hw 0) (hw 1)]; congr 1; ext u; ring
  have hG : Real.Gamma (α + 5/2) = (α + 3/2) * Real.Gamma (α + 3/2) := by
    have : α + 5/2 = (α + 3/2) + 1 := by ring
    rw [this, Real.Gamma_add_one (by linarith)]
  have p32 : (0:ℝ) < α + 3/2 := by linarith
  have hGp : 0 < Real.Gamma (α + 3/2) := Real.Gamma_pos_of_pos p32
  have t1 : (2:ℝ) ^ (-(3/2) : ℝ) = 4 * 2 ^ (-(7/2) : ℝ) := by
    have : (-(3/2) : ℝ) = 2 + -(7/2) := by norm_num
    rw [this, Real.rpow_add two_pos]; norm_num
  have t2 : (2:ℝ) ^ (-(1/2) : ℝ) = 8 * 2 ^ (-(7/2) : ℝ) := by
    have : (-(1/2) : ℝ) = 3 + -(7/2) := by norm_num
    rw [this, Real.rpow_add two_pos]; norm_num
  have hpi : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [hG, t1] at hJp
  rw [t2, hsum] at hJs
  have hM1 : ∫ r in Ioi (0:ℝ), M1 α (r ^ 2) =
      -(Real.pi * 2 ^ (-(7/2) : ℝ) * Real.Gamma (α + 1) / Real.Gamma (α + 3/2)) := by
    rw [h3, e0', e1'] at h2'
    have hJm := eq_sub_of_add_eq hJs
    rw [hJm, hJp] at h2'
    have : ∫ r in Ioi (0:ℝ), M1 α (r ^ 2) = -(√Real.pi * √Real.pi * 2 ^ (-(7/2) : ℝ) *
        Real.Gamma (α + 1) / Real.Gamma (α + 3/2)) := by
      have e : (α + 3/2) ≠ 0 := p32.ne'
      have e2 : (α + 3/2) * (4 * 2 ^ (-(7/2) : ℝ) * (Real.Gamma (α + 1) * (√Real.pi / 2) /
          ((α + 3/2) * Real.Gamma (α + 3/2)))) = 2 * 2 ^ (-(7/2) : ℝ) * (Real.Gamma (α + 1) *
          √Real.pi / Real.Gamma (α + 3/2)) := by
        generalize α + 3/2 = q at e hGp ⊢
        have := hGp.ne'
        field_simp; norm_num
      linear_combination (-1/2) * h2' + √Real.pi / 2 * e2
    rw [this, hpi]
  have : ∫ r in Ioi (0:ℝ), M α (r ^ 2) = -(4 * α + 1) * ∫ r in Ioi (0:ℝ), M1 α (r ^ 2) := by
    simp only [zero_mul, sub_zero] at h1
    linear_combination h1
  rw [this, hM1]; ring

end

end Tearing
