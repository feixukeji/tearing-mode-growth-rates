import Tearing.Evol
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-! # Classical solutions of `y' = -η K⁻¹ y + A(t) z`, `z' = B(t) y` -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {K : Y →L[ℂ] Y} {η : ℝ}

/-- product rule for `ℂ`-linear operators depending on a real parameter -/
theorem hd_clm {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : ℝ → X →L[ℂ] Z} {A' : X →L[ℂ] Z} {g : ℝ → X} {g' : X} {t : ℝ} (hA : HasDerivAt A A' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => A s (g s)) (A' (g t) + A t g') t :=
  (((ContinuousLinearMap.restrictScalarsL ℂ X Z ℝ ℝ).hasFDerivAt (x := A t)).comp_hasDerivAt t hA).clm_apply hg

theorem Sg_np {t : ℝ} (ht : t ≤ 0) : Sg K η t = 0 := by unfold Sg; rw [if_neg (not_lt.2 ht)]

/-- the Duhamel integral -/
def vh (K : Y →L[ℂ] Y) (η : ℝ) (h : ℝ → Y) (t : ℝ) : Y := ∫ s in (0:ℝ)..t, Sg K η (t - s) (h s)

variable (hK : K.IsPositive) (hη : 0 < η)
include hK hη

theorem Sg_meas {h : ℝ → Y} (hh : Continuous h) (t : ℝ) (μ : Measure ℝ) : AEStronglyMeasurable (fun s => Sg K η (t - s) (h s)) μ := by
  have e : (fun s => Sg K η (t - s) (h s)) = indicator (Iio t) (fun s => Sg K η (t - s) (h s)) := by
    funext s; by_cases hs : s < t
    · rw [indicator_of_mem (show s ∈ Iio t from hs)]
    · rw [indicator_of_notMem (show s ∉ Iio t from hs), Sg_np (by linarith)]; rfl
  rw [e, aestronglyMeasurable_indicator_iff measurableSet_Iio]
  refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Iio
  have h1 : ContinuousAt (fun s => Sg K η (t - s)) s := (Sg_cont hK hη (show 0 < t - s from sub_pos.2 hs)).comp (f := fun s => t - s) (by fun_prop)
  exact (h1.clm_apply hh.continuousAt).continuousWithinAt

theorem Sg_int {h : ℝ → Y} (hh : Continuous h) (t a b : ℝ) : IntervalIntegrable (fun s => Sg K η (t - s) (h s)) volume a b := by
  refine (hh.norm.intervalIntegrable a b).mono_fun (Sg_meas hK hη hh t _) (Eventually.of_forall fun s => ?_)
  simp only [norm_norm]; simpa using (Sg K η (t - s)).le_of_opNorm_le (Sg_norm hK hη _) (h s)

theorem vh_eq {h : ℝ → Y} (hh : Continuous h) {t T : ℝ} (hT : 0 ≤ T) (ht : t ≤ T) : vh K η h t = ∫ s in (0:ℝ)..T, Sg K η (t - s) (h s) := by
  unfold vh
  rcases le_total 0 t with h0 | h0
  · rw [← intervalIntegral.integral_add_adjacent_intervals (Sg_int hK hη hh t 0 t) (Sg_int hK hη hh t t T)]
    have : ∫ s in t..T, Sg K η (t - s) (h s) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0:Y)) fun s hs => ?_).trans (by simp)
      rw [uIcc_of_le ht] at hs; simp only; rw [Sg_np (by linarith [hs.1])]; rfl
    rw [this, add_zero]
  · have a1 : ∫ s in (0:ℝ)..t, Sg K η (t - s) (h s) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0:Y)) fun s hs => ?_).trans (by simp)
      rw [uIcc_of_ge h0] at hs; simp only; rw [Sg_np (by linarith [hs.1])]; rfl
    have a2 : ∫ s in (0:ℝ)..T, Sg K η (t - s) (h s) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0:Y)) fun s hs => ?_).trans (by simp)
      rw [uIcc_of_le hT] at hs; simp only; rw [Sg_np (by linarith [hs.1])]; rfl
    rw [a1, a2]

theorem Sg_ca {t s : ℝ} (hs : s ≠ t) : ContinuousAt (fun r => Sg K η (r - s)) t := by
  rcases lt_or_gt_of_ne hs with h | h
  · exact (Sg_cont hK hη (show 0 < t - s from sub_pos.2 h)).comp (f := fun r => r - s) (by fun_prop)
  · refine (continuousAt_const (y := (0 : Y →L[ℂ] Y))).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds (show t ∈ Iio s from h)] with r hr
    exact (Sg_np (by have : r < s := hr; linarith)).symm

theorem bd_cont {h : ℝ → Y} (hh : Continuous h) (T : ℝ) : ∃ M, 0 ≤ M ∧ ∀ s ∈ uIcc (0:ℝ) T, ‖h s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn hh.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun s hs => (hM s hs).trans (le_max_left _ _)⟩

theorem vh_cont {h : ℝ → Y} (hh : Continuous h) : Continuous (vh K η h) := by
  rw [continuous_iff_continuousAt]; intro t
  have hT : (0:ℝ) ≤ |t| + 1 := by positivity
  have : ContinuousAt (fun t => ∫ s in (0:ℝ)..(|t| + 1 : ℝ), Sg K η (t - s) (h s)) t := by
    have key : ContinuousAt (fun r => ∫ s in (0:ℝ)..(|t| + 1 : ℝ), Sg K η (r - s) (h s)) t := by
      refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun s => ‖h s‖) (Eventually.of_forall fun r => Sg_meas hK hη hh r _) (Eventually.of_forall fun r => Eventually.of_forall fun s _ => ?_) (hh.norm.intervalIntegrable _ _) ?_
      · simpa using (Sg K η (r - s)).le_of_opNorm_le (Sg_norm hK hη _) (h s)
      · have h0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff]
        filter_upwards [h0] with s hs _
        exact (Sg_ca hK hη hs).clm_apply continuousAt_const
    exact key.congr (by
      filter_upwards [isOpen_Iio.mem_nhds (show t ∈ Iio (|t| + 1) by have := le_abs_self t; simp; linarith)] with r hr
      rw [← vh_eq hK hη hh hT (le_of_lt hr), vh_eq hK hη hh (T := |r| + 1) (by positivity) (by linarith [le_abs_self r])])
  refine this.congr (Eventually.of_forall fun r => ?_)
  exact (vh_eq hK hη hh (T := |r| + 1) (by positivity) (by linarith [le_abs_self r])).symm

theorem Eg_cont : Continuous (Eg K η) := by
  refine LipschitzWith.continuous (K := ⟨η, hη.le⟩) (LipschitzWith.of_dist_le_mul fun a b => ?_)
  rw [dist_eq_norm, Real.dist_eq]; exact Eg_lip hK hη b a

theorem Eg_ca (t s : ℝ) (hs : s ≠ t) : HasDerivAt (fun r => Eg K η (r - s)) (-(η • Sg K η (t - s))) t := by
  have h1 : HasDerivAt (fun r : ℝ => r - s) 1 t := (hasDerivAt_id t).sub_const s
  rcases lt_or_gt_of_ne hs with h | h
  · have := (Eg_deriv hK hη (show 0 < t - s from sub_pos.2 h)).scomp t h1; rwa [one_smul] at this
  · have := (Eg_deriv_neg hK hη (show t - s < 0 from sub_neg.2 h)).scomp t h1; rwa [one_smul] at this

theorem Phi_deriv {h : ℝ → Y} (hh : Continuous h) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..t, Eg K η (t - s) (h s)) (K (h t) - η • vh K η h t) t := by
  set T := |t| + 1 with hT0
  have hT : (0:ℝ) ≤ T := by positivity
  have htT : t < T := by rw [hT0]; linarith [le_abs_self t]
  have hc : ∀ r : ℝ, Continuous fun s => (Eg K η (r - s) - K) (h s) := fun r =>
    (((Eg_cont hK hη).comp (continuous_const.sub continuous_id)).sub continuous_const).clm_apply hh
  have hc1 : ∀ r : ℝ, Continuous fun s => Eg K η (r - s) (h s) := fun r =>
    ((Eg_cont hK hη).comp (continuous_const.sub continuous_id)).clm_apply hh
  have hKh : Continuous fun s => K (h s) := K.continuous.comp hh
  -- rewriting with a fixed interval
  have e : ∀ r ≤ T, ∫ s in (0:ℝ)..r, Eg K η (r - s) (h s) = (∫ s in (0:ℝ)..r, K (h s)) + ∫ s in (0:ℝ)..T, (Eg K η (r - s) - K) (h s) := fun r hr => by
    have e1 : ∫ s in (0:ℝ)..T, (Eg K η (r - s) - K) (h s) = ∫ s in (0:ℝ)..r, (Eg K η (r - s) - K) (h s) := by
      rcases le_total 0 r with h0 | h0
      · rw [← intervalIntegral.integral_add_adjacent_intervals ((hc r).intervalIntegrable 0 r) ((hc r).intervalIntegrable r T)]
        have : ∫ s in r..T, (Eg K η (r - s) - K) (h s) = 0 := by
          refine (intervalIntegral.integral_congr (g := fun _ => (0:Y)) fun s hs => ?_).trans (by simp)
          rw [uIcc_of_le hr] at hs; simp only; rw [Eg_zero hK hη (by linarith [hs.1]), sub_self]; rfl
        rw [this, add_zero]
      · have a1 : ∫ s in (0:ℝ)..r, (Eg K η (r - s) - K) (h s) = 0 := by
          refine (intervalIntegral.integral_congr (g := fun _ => (0:Y)) fun s hs => ?_).trans (by simp)
          rw [uIcc_of_ge h0] at hs; simp only; rw [Eg_zero hK hη (by linarith [hs.1]), sub_self]; rfl
        have a2 : ∫ s in (0:ℝ)..T, (Eg K η (r - s) - K) (h s) = 0 := by
          refine (intervalIntegral.integral_congr (g := fun _ => (0:Y)) fun s hs => ?_).trans (by simp)
          rw [uIcc_of_le hT] at hs; simp only; rw [Eg_zero hK hη (by linarith [hs.1]), sub_self]; rfl
        rw [a1, a2]
    rw [e1, ← intervalIntegral.integral_add (hKh.intervalIntegrable _ _) ((hc r).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp [sub_apply]
  have d1 : HasDerivAt (fun r => ∫ s in (0:ℝ)..r, K (h s)) (K (h t)) t := hKh.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have d2 : HasDerivAt (fun r => ∫ s in (0:ℝ)..T, (Eg K η (r - s) - K) (h s)) (∫ s in (0:ℝ)..T, -(η • Sg K η (t - s) (h s))) t := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip (s := univ) (bound := fun s => η * ‖h s‖) univ_mem (Eventually.of_forall fun r => (hc r).aestronglyMeasurable)
      ((hc t).intervalIntegrable _ _) ((Sg_meas hK hη hh t _).const_smul η).neg (Eventually.of_forall fun s _ => ?_) ((hh.norm.const_smul η).intervalIntegrable _ _) ?_).2
    · refine LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
      rw [dist_eq_norm, Real.coe_nnabs, abs_of_nonneg (by positivity), Real.dist_eq, ← sub_apply]
      have : (Eg K η (a - s) - K) - (Eg K η (b - s) - K) = Eg K η (a - s) - Eg K η (b - s) := by abel
      rw [this]
      refine ((Eg K η (a - s) - Eg K η (b - s)).le_opNorm _).trans ?_
      have := Eg_lip hK hη (b - s) (a - s)
      rw [show a - s - (b - s) = a - b by ring] at this
      calc _ ≤ η * |a - b| * ‖h s‖ := by gcongr
        _ = _ := by ring
    · have h0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff]
      filter_upwards [h0] with s hs _
      have := hd_clm ((Eg_ca hK hη t s hs).sub_const K) (hasDerivAt_const t (h s))
      simpa using this
  have d3 := d1.add d2
  have e3 : ∫ s in (0:ℝ)..T, -(η • Sg K η (t - s) (h s)) = -(η • vh K η h t) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul, ← vh_eq hK hη hh hT htT.le]
  rw [e3, ← sub_eq_add_neg] at d3
  refine d3.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds (show t ∈ Iio T from htT)] with r hr
  exact e r (le_of_lt hr)

theorem duhamel {g g' : ℝ → Y} (hg : Continuous g) (hg' : Continuous g') (hd : ∀ t > 0, HasDerivAt g (g' t) t) {t : ℝ} (ht : 0 ≤ t) :
    η • vh K η g t = K (g t) - Eg K η t (g 0) - ∫ s in (0:ℝ)..t, Eg K η (t - s) (g' s) := by
  have hE : Continuous fun s => Eg K η (t - s) := (Eg_cont hK hη).comp (continuous_const.sub continuous_id)
  have h1 : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s => Eg K η (t - s) (g s)) (η • Sg K η (t - s) (g s) + Eg K η (t - s) (g' s)) s := fun s hs => by
    have a1 : HasDerivAt (fun s : ℝ => t - s) (-1) s := (hasDerivAt_id s).const_sub t
    have a2 := (Eg_deriv hK hη (show 0 < t - s from sub_pos.2 hs.2)).scomp s a1
    have := hd_clm a2 (hd s hs.1)
    simpa using this
  have i1 : IntervalIntegrable (fun s => η • Sg K η (t - s) (g s)) volume 0 t := (Sg_int hK hη hg t 0 t).smul η
  have i2 : IntervalIntegrable (fun s => Eg K η (t - s) (g' s)) volume 0 t := (hE.clm_apply hg').intervalIntegrable _ _
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hE.clm_apply hg).continuousOn h1 (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_smul] at this
  rw [sub_self, sub_zero, Eg_zero hK hη le_rfl] at this
  unfold vh; rw [← this]; abel

end

end Tearing
