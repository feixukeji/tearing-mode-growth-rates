import Tearing.Util
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Abstract semilinear parabolic equations: the Volterra operator with a singular kernel -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

/-- data of an abstract semilinear equation `w(t) = E(t) w₀ + ∫₀ᵗ K(t-s) (L w + B(w,w))(s) ds` -/
structure Par (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] where
  E : ℝ → H →L[ℂ] H
  K : ℝ → H →L[ℂ] H
  L : H →L[ℂ] H
  B : H →L[ℂ] H →L[ℂ] H
  CK : ℝ
  CK_pos : 0 < CK
  CE : ℝ
  CE_pos : 0 < CE
  E_le : ∀ t, 0 ≤ t → ‖E t‖ ≤ CE
  E_cont : ∀ v, ContinuousOn (fun t => E t v) (Ici 0)
  K_le : ∀ t, 0 < t → ‖K t‖ ≤ CK * t ^ (-(3/4) : ℝ)
  K_cont : ∀ v, ContinuousOn (fun t => K t v) (Ioi 0)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

namespace Par

variable (Q : Par H)

theorem rpow_int (τ : ℝ) (hτ : 0 ≤ τ) : IntegrableOn (fun s : ℝ => s ^ (-(3/4) : ℝ)) (Ioc 0 τ) ∧
    ∫ s in Ioc 0 τ, s ^ (-(3/4) : ℝ) = 4 * τ ^ (1/4 : ℝ) := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := τ) (r := -(3/4)) (by norm_num)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).1 h, ?_⟩
  rw [← intervalIntegral.integral_of_le hτ, integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

/-- `s ↦ K(s) g(s)` is continuous on `(0,∞)` for continuous `g` -/
theorem K_joint {g : ℝ → H} {S : Set ℝ} (hS : S ⊆ Ioi 0) (hg : ContinuousOn g S) : ContinuousOn (fun s => Q.K s (g s)) S := by
  intro s hs
  have hs0 : 0 < s := hS hs
  have h1 : Tendsto (fun r => Q.K r (g s)) (𝓝[S] s) (𝓝 (Q.K s (g s))) := (Q.K_cont (g s) s hs0).mono_left (nhdsWithin_mono _ hS)
  have h2 : Tendsto (fun r => Q.K r (g r - g s)) (𝓝[S] s) (𝓝 0) := by
    have h3 : Tendsto (fun r => Q.CK * (s / 2) ^ (-(3/4) : ℝ) * ‖g r - g s‖) (𝓝[S] s) (𝓝 0) := by
      have := ((hg s hs).tendsto.sub_const (g s)).norm.const_mul (Q.CK * (s / 2) ^ (-(3/4) : ℝ))
      simpa using this
    refine squeeze_zero_norm' ?_ h3
    have h4 : ∀ᶠ r in 𝓝[S] s, s / 2 < r := nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self hs0))
    filter_upwards [h4] with r hr
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h5 := Q.K_le r (by linarith)
    have h6 : r ^ (-(3/4) : ℝ) ≤ (s / 2) ^ (-(3/4) : ℝ) := Real.rpow_le_rpow_of_nonpos (by linarith) hr.le (by norm_num)
    have := Q.CK_pos
    gcongr; exact h5.trans (by gcongr)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun r => ?_
  rw [map_sub, add_sub_cancel]

variable {τ : ℝ} (hτ : 0 < τ)

abbrev I (τ : ℝ) := Icc (0:ℝ) τ
abbrev Cc (τ : ℝ) (H : Type*) [NormedAddCommGroup H] := C(Icc (0:ℝ) τ, H)

/-- the extension of a function on `[0,τ]` by constants -/
def ext (g : Cc τ H) : ℝ → H := IccExtend hτ.le g

theorem ext_cont (g : Cc τ H) : Continuous (ext hτ g) := g.continuous.Icc_extend'
theorem ext_le (g : Cc τ H) (t : ℝ) : ‖ext hτ g t‖ ≤ ‖g‖ := g.norm_coe_le_norm _
theorem ext_eq (g : Cc τ H) {t : ℝ} (ht : t ∈ Icc 0 τ) : ext hτ g t = g ⟨t, ht⟩ := IccExtend_of_mem _ _ ht

/-- integrand of the Volterra operator -/
def ig (g : Cc τ H) (t s : ℝ) : H := if s < t then Q.K s (ext hτ g (t - s)) else 0

theorem ig_le (g : Cc τ H) (t : ℝ) {s : ℝ} (hs : 0 < s) : ‖Q.ig hτ g t s‖ ≤ Q.CK * ‖g‖ * s ^ (-(3/4) : ℝ) := by
  have := Q.CK_pos
  unfold ig
  split_ifs with h
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc _ ≤ Q.CK * s ^ (-(3/4) : ℝ) * ‖g‖ := by gcongr; exacts [Q.K_le s hs, ext_le hτ g _]
      _ = _ := by ring
  · rw [norm_zero]; positivity

theorem ig_meas (g : Cc τ H) (t : ℝ) : AEStronglyMeasurable (Q.ig hτ g t) (volume.restrict (Ioc 0 τ)) := by
  have h1 : ContinuousOn (fun s => Q.K s (ext hτ g (t - s))) (Ioc 0 τ) :=
    Q.K_joint (fun s hs => hs.1) ((ext_cont hτ g).comp (continuous_const.sub continuous_id)).continuousOn
  have h2 := h1.aestronglyMeasurable (μ := volume) measurableSet_Ioc
  have h3 : Q.ig hτ g t = (Iio t).indicator fun s => Q.K s (ext hτ g (t - s)) := by
    funext s; unfold ig; simp only [indicator, mem_Iio]
  rw [h3]; exact h2.indicator measurableSet_Iio

theorem ig_int (g : Cc τ H) (t : ℝ) : IntegrableOn (Q.ig hτ g t) (Ioc 0 τ) :=
  ((rpow_int τ hτ.le).1.const_mul (Q.CK * ‖g‖)).mono' (Q.ig_meas hτ g t)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Q.ig_le hτ g t hs.1)

/-- the Volterra operator as a function -/
def V0 (g : Cc τ H) (t : ℝ) : H := ∫ s in Ioc 0 τ, Q.ig hτ g t s

theorem V0_cont (g : Cc τ H) : Continuous (Q.V0 hτ g) := by
  rw [continuous_iff_continuousAt]
  intro t0
  refine tendsto_integral_filter_of_dominated_convergence (fun s => Q.CK * ‖g‖ * s ^ (-(3/4) : ℝ))
    (Eventually.of_forall fun t => Q.ig_meas hτ g t)
    (Eventually.of_forall fun t => (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Q.ig_le hτ g t hs.1)
    ((rpow_int τ hτ.le).1.const_mul _) ?_
  have hne : ∀ᵐ s ∂(volume.restrict (Ioc 0 τ)), s ≠ t0 := ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  filter_upwards [hne] with s hs
  rcases lt_or_gt_of_ne hs with h | h
  · have h1 : ∀ᶠ t in 𝓝 t0, Q.K s (ext hτ g (t - s)) = Q.ig hτ g t s := by
      filter_upwards [Ioi_mem_nhds h] with t ht; unfold ig; rw [if_pos (show s < t from ht)]
    have h2 : Tendsto (fun t => Q.K s (ext hτ g (t - s))) (𝓝 t0) (𝓝 (Q.K s (ext hτ g (t0 - s)))) :=
      (((Q.K s).continuous.comp (ext_cont hτ g)).comp (continuous_id.sub continuous_const)).tendsto t0
    have h3 : Q.ig hτ g t0 s = Q.K s (ext hτ g (t0 - s)) := by unfold ig; rw [if_pos h]
    rw [h3]; exact h2.congr' h1
  · have h1 : ∀ᶠ t in 𝓝 t0, (0:H) = Q.ig hτ g t s := by
      filter_upwards [Iio_mem_nhds h] with t ht; unfold ig; rw [if_neg (not_lt.2 (le_of_lt ht))]
    have h3 : Q.ig hτ g t0 s = 0 := by unfold ig; rw [if_neg (not_lt.2 h.le)]
    rw [h3]; exact tendsto_const_nhds.congr' h1

theorem V0_le (g : Cc τ H) (t : ℝ) : ‖Q.V0 hτ g t‖ ≤ 4 * Q.CK * τ ^ (1/4 : ℝ) * ‖g‖ := by
  have := norm_integral_le_of_norm_le ((rpow_int τ hτ.le).1.const_mul (Q.CK * ‖g‖)) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => Q.ig_le hτ g t hs.1)
  refine this.trans (le_of_eq ?_)
  rw [integral_const_mul, (rpow_int τ hτ.le).2]; ring

theorem ext_add (f g : Cc τ H) (t : ℝ) : ext hτ (f + g) t = ext hτ f t + ext hτ g t := rfl
theorem ext_smul (a : ℂ) (g : Cc τ H) (t : ℝ) : ext hτ (a • g) t = a • ext hτ g t := rfl

/-- the Volterra operator `(𝒦 g)(t) = ∫₀ᵗ K(t-s) g(s) ds` on `C([0,τ];H)` -/
def VV : Cc τ H →L[ℂ] Cc τ H :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨fun t => Q.V0 hτ g t, (Q.V0_cont hτ g).comp continuous_subtype_val⟩
      map_add' := fun f g => by
        ext t
        change Q.V0 hτ (f + g) t = Q.V0 hτ f t + Q.V0 hτ g t
        unfold V0
        rw [← integral_add (Q.ig_int hτ f t) (Q.ig_int hτ g t)]
        congr 1; funext s; unfold ig; split_ifs
        · rw [ext_add, map_add]
        · rw [add_zero]
      map_smul' := fun a g => by
        ext t
        change Q.V0 hτ (a • g) t = a • Q.V0 hτ g t
        unfold V0
        rw [← integral_smul]
        congr 1; funext s; unfold ig; split_ifs
        · rw [ext_smul, map_smul]
        · rw [smul_zero] }
    (4 * Q.CK * τ ^ (1/4 : ℝ)) fun g => by
      have := Q.CK_pos
      rw [ContinuousMap.norm_le _ (by positivity)]
      exact fun t => Q.V0_le hτ g t

theorem VV_apply (g : Cc τ H) (t : Icc (0:ℝ) τ) : Q.VV hτ g t = Q.V0 hτ g t := rfl

theorem VV_norm : ‖Q.VV hτ‖ ≤ 4 * Q.CK * τ ^ (1/4 : ℝ) := by
  have := Q.CK_pos
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- the formula with an interval integral -/
theorem V0_eq (g : Cc τ H) {t : ℝ} (ht : t ∈ Icc 0 τ) : Q.V0 hτ g t = ∫ s in (0:ℝ)..t, Q.K (t - s) (ext hτ g s) := by
  have h1 : Q.V0 hτ g t = ∫ s in Ioo 0 t, Q.K s (ext hτ g (t - s)) := by
    unfold V0
    have h3 : Q.ig hτ g t = (Iio t).indicator fun s => Q.K s (ext hτ g (t - s)) := by
      funext s; unfold ig; simp only [indicator, mem_Iio]
    rw [h3, setIntegral_indicator measurableSet_Iio]
    congr 2
    ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans ht.2⟩, h.2⟩⟩
  rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) (fun s => Q.K s (ext hτ g (t - s))) t
  simp only [sub_sub_cancel, sub_self, sub_zero] at this
  exact this.symm

/-- the free evolution as a map into `C([0,τ];H)` -/
def EE : H →L[ℂ] Cc τ H :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun t => Q.E t v, (Q.E_cont v).comp_continuous continuous_subtype_val fun t => t.2.1⟩
      map_add' := fun f g => by ext t; exact map_add (Q.E t) f g
      map_smul' := fun a g => by ext t; exact map_smul (Q.E t) a g }
    Q.CE fun v => by
      have := Q.CE_pos
      rw [ContinuousMap.norm_le _ (by positivity)]
      refine fun t => (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr; exact Q.E_le t t.2.1

theorem EE_apply (v : H) (t : Icc (0:ℝ) τ) : Q.EE (τ := τ) v t = Q.E t v := rfl

end Par

end

end Tearing
