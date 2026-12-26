import Tearing.Space
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Linear evolution equations `y' = -η K⁻¹ y + A z`, `z' = B y` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace Tearing

noncomputable section

section semigroup

/-- `e^{-t/s}` for `s > 0` -/
def eS (t s : ℝ) : ℝ := if 0 < s then Real.exp (-(t / s)) else 0
/-- `s e^{-t/s}` for `s > 0` -/
def eE (t s : ℝ) : ℝ := s * eS t s

theorem eS_nonneg (t s : ℝ) : 0 ≤ eS t s := by unfold eS; split_ifs <;> positivity
theorem eS_le (t s : ℝ) (ht : 0 ≤ t) : eS t s ≤ 1 := by
  unfold eS; split_ifs with h
  · exact Real.exp_le_one_iff.2 (by have := div_nonneg ht h.le; linarith)
  · exact zero_le_one

theorem eS_cont {t : ℝ} (ht : 0 < t) : Continuous (eS t) := by
  rw [continuous_iff_continuousAt]; intro s
  rcases lt_trichotomy s 0 with h | h | h
  · refine continuousAt_const.congr (f := fun _ => (0:ℝ)) ?_
    filter_upwards [isOpen_Iio.mem_nhds h] with x hx
    unfold eS; rw [if_neg (not_lt.2 (le_of_lt hx))]
  · subst h
    have e0 : eS t 0 = 0 := by unfold eS; simp
    rw [ContinuousAt, e0]
    refine squeeze_zero' (Eventually.of_forall fun x => eS_nonneg t x) (g := fun x => |x| / t) (Eventually.of_forall fun x => ?_) ?_
    · unfold eS; split_ifs with h
      · rw [abs_of_pos h, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
        linarith [Real.add_one_le_exp (t / x)]
      · positivity
    · have : Tendsto (fun x : ℝ => |x| / t) (𝓝 0) (𝓝 (|0| / t)) := (continuous_abs.div_const t).tendsto 0
      simpa using this
  · have : ContinuousAt (fun s => Real.exp (-(t / s))) s := by
      have : s ≠ 0 := h.ne'
      fun_prop (disch := assumption)
    refine this.congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds (show s ∈ Ioi (0:ℝ) from h)] with x hx
    unfold eS; rw [if_pos (show 0 < x from hx)]

theorem eE_cont {t : ℝ} (ht : 0 ≤ t) : Continuous (fun s => eE t s) := by
  rcases ht.eq_or_lt with h | h
  · subst h
    have : (fun s => eE 0 s) = fun s => max s 0 := by
      funext s; unfold eE eS; split_ifs with h
      · simp [h.le]
      · simp [not_lt.1 h]
    rw [this]; fun_prop
  · exact continuous_id.mul (eS_cont h)

theorem eS_diff {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) : |eS b s - eS a s| ≤ (b - a) / a := by
  unfold eS; split_ifs with h
  · have h1 : Real.exp (-(b / s)) ≤ Real.exp (-(a / s)) := Real.exp_le_exp.2 (neg_le_neg (by gcongr))
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have h2 : Real.exp (-(b / s)) = Real.exp (-(a / s)) * Real.exp (-((b - a) / s)) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.add_one_le_exp (-((b - a) / s))
    have h4 : Real.exp (-(a / s)) ≤ s / a := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      linarith [Real.add_one_le_exp (a / s)]
    have h5 : 0 ≤ (b - a) / s := div_nonneg (by linarith) h.le
    calc _ = Real.exp (-(a / s)) * (1 - Real.exp (-((b - a) / s))) := by rw [h2]; ring
      _ ≤ Real.exp (-(a / s)) * ((b - a) / s) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ s / a * ((b - a) / s) := mul_le_mul_of_nonneg_right h4 h5
      _ = _ := by field_simp
  · simp; exact div_nonneg (by linarith) ha.le

/-- `|eE b - eE a| ≤ b - a` -/
theorem eE_diff {a b s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : |eE b s - eE a s| ≤ b - a := by
  unfold eE eS; split_ifs with h
  · have h2 : Real.exp (-(b / s)) = Real.exp (-(a / s)) * Real.exp (-((b - a) / s)) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.add_one_le_exp (-((b - a) / s))
    have h5 : 0 ≤ (b - a) / s := div_nonneg (by linarith) h.le
    have h6 : Real.exp (-((b - a) / s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h7 : Real.exp (-(a / s)) ≤ 1 := Real.exp_le_one_iff.2 (by have := div_nonneg ha h.le; linarith)
    have e : s * Real.exp (-(b / s)) - s * Real.exp (-(a / s)) = -(s * Real.exp (-(a / s)) * (1 - Real.exp (-((b - a) / s)))) := by rw [h2]; ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    calc _ ≤ s * 1 * ((b - a) / s) := by gcongr <;> linarith
      _ = _ := by field_simp
  · simp; linarith

/-- second order expansion of `eE` -/
theorem eE_taylor {t t' s : ℝ} (ht : 0 < t) (ht' : t / 2 ≤ t') : |eE t' s - eE t s + (t' - t) * eS t s| ≤ (t' - t) ^ 2 * (4 / t) := by
  unfold eE eS; split_ifs with h
  · -- `s (e^{-t'/s} - e^{-t/s}) + (t'-t) e^{-t/s} = s e^{-t/s}(e^{-u} - 1 + u)`, `u = (t'-t)/s`
    set u := (t' - t) / s with hu
    have h2 : Real.exp (-(t' / s)) = Real.exp (-(t / s)) * Real.exp (-u) := by rw [← Real.exp_add]; congr 1; rw [hu]; ring
    have hsu : t' - t = s * u := by rw [hu]; field_simp
    have e : s * Real.exp (-(t' / s)) - s * Real.exp (-(t / s)) + (t' - t) * Real.exp (-(t / s)) = s * (Real.exp (-(t / s)) * (Real.exp (-u) - 1 + u)) := by rw [h2, hsu]; ring
    have h3 : 0 ≤ Real.exp (-u) - 1 + u := by linarith [Real.add_one_le_exp (-u)]
    -- `e^{-u} - 1 + u ≤ u (1 - e^{-u}) ≤ u² max(1, e^{-u})`
    have h4 : Real.exp (-u) - 1 + u ≤ u ^ 2 * (1 + Real.exp (-u)) := by
      have q1 : Real.exp (-u) - 1 + u ≤ u * (1 - Real.exp (-u)) := by
        -- `e^{-u}(1+u) ≤ 1`
        have : Real.exp (-u) * (1 + u) ≤ 1 := by
          calc _ ≤ Real.exp (-u) * Real.exp u := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      rcases le_total 0 u with hu0 | hu0
      · have : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
        have := Real.exp_pos (-u)
        nlinarith [mul_le_mul_of_nonneg_left (show 1 - Real.exp (-u) ≤ u by linarith) hu0, mul_nonneg (sq_nonneg u) this.le]
      · have : Real.exp (-u) - 1 ≤ -u * Real.exp (-u) := by
          have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) (Real.exp_pos (-u)).le
          rw [← Real.exp_add] at this; simp at this; nlinarith
        have h6 := mul_le_mul_of_nonneg_left this (neg_nonneg.2 hu0)
        nlinarith [sq_nonneg u]
    have h5 : ∀ r, t / 2 ≤ r → Real.exp (-(r / s)) ≤ s * (2 / t) := fun r hr => by
      have hr0 : 0 < r := by linarith
      calc Real.exp (-(r / s)) ≤ s / r := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]; linarith [Real.add_one_le_exp (r / s)]
        _ ≤ s / (t / 2) := by gcongr
        _ = _ := by field_simp
    rw [e, abs_of_nonneg (by positivity)]
    have k1 := h5 t (by linarith)
    have k2 := h5 t' ht'
    have h2' : Real.exp (-(t / s)) * Real.exp (-u) = Real.exp (-(t' / s)) := h2.symm
    calc s * (Real.exp (-(t / s)) * (Real.exp (-u) - 1 + u)) ≤ s * (Real.exp (-(t / s)) * (u ^ 2 * (1 + Real.exp (-u)))) := by gcongr
      _ = s * u ^ 2 * (Real.exp (-(t / s)) + Real.exp (-(t' / s))) := by rw [← h2']; ring
      _ ≤ s * u ^ 2 * (s * (2 / t) + s * (2 / t)) := by gcongr
      _ = _ := by rw [hsu]; ring
  · simp; positivity

end semigroup

section op

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] (K : Y →L[ℂ] Y) (η : ℝ)

/-- the semigroup `e^{-η t K⁻¹}` for `t > 0`, `0` for `t ≤ 0` -/
def Sg (t : ℝ) : Y →L[ℂ] Y := if 0 < t then cfc (eS (η * t)) K else 0
/-- `K e^{-η t K⁻¹}` for `t ≥ 0`, `K` for `t ≤ 0` -/
def Eg (t : ℝ) : Y →L[ℂ] Y := cfc (eE (η * max t 0)) K

variable {K} {η} (hK : K.IsPositive) (hη : 0 < η)
include hK hη

theorem Sg_norm (t : ℝ) : ‖Sg K η t‖ ≤ 1 := by
  unfold Sg; split_ifs with h
  · refine norm_cfc_le zero_le_one fun x _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (eS_nonneg _ _)]; exact eS_le _ _ (by positivity)
  · simp

theorem Eg_zero {t : ℝ} (ht : t ≤ 0) : Eg K η t = K := by
  have hs : IsSelfAdjoint K := hK.isSelfAdjoint
  unfold Eg; rw [max_eq_right ht, mul_zero]
  conv_rhs => rw [← cfc_id' ℝ K]
  refine cfc_congr fun x hx => ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 hK) hx
  unfold eE eS; split_ifs with h
  · simp
  · simp; linarith

theorem Eg_eq {t : ℝ} (ht : 0 < t) : Eg K η t = K * Sg K η t := by
  have hs : IsSelfAdjoint K := hK.isSelfAdjoint
  unfold Eg Sg; rw [max_eq_left ht.le, if_pos ht]
  have h1 := cfc_mul (fun x : ℝ => x) (eS (η * t)) K continuous_id.continuousOn (eS_cont (by positivity)).continuousOn
  rw [cfc_id' ℝ K] at h1
  exact h1
theorem Eg_eq' {t : ℝ} (ht : 0 < t) : Eg K η t = Sg K η t * K := by
  have hs : IsSelfAdjoint K := hK.isSelfAdjoint
  rw [Eg_eq hK hη ht]; unfold Sg; rw [if_pos ht]
  have h1 := (cfc_commute_cfc (fun x : ℝ => x) (eS (η * t)) K).eq
  rwa [cfc_id' ℝ K] at h1

theorem Sg_diff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ‖Sg K η b - Sg K η a‖ ≤ (b - a) / a := by
  have hs : IsSelfAdjoint K := hK.isSelfAdjoint
  have hb : 0 < b := ha.trans_le hab
  unfold Sg; rw [if_pos ha, if_pos hb, ← cfc_sub _ _ K (eS_cont (by positivity)).continuousOn (eS_cont (by positivity)).continuousOn]
  refine norm_cfc_le (div_nonneg (by linarith) ha.le) fun x _ => ?_
  refine (eS_diff (by positivity : 0 < η * a) (by gcongr)).trans (le_of_eq ?_)
  field_simp

theorem Sg_cont {t : ℝ} (ht : 0 < t) : ContinuousAt (Sg K η) t := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun s => |s - t| / (t / 2)) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (t / 2) by simp [ht])] with s hs
    have hs : t / 2 < s := hs
    rcases le_total t s with h | h
    · refine (Sg_diff hK hη ht h).trans ?_
      rw [abs_of_nonneg (by linarith)]
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    · rw [norm_sub_rev]
      refine (Sg_diff hK hη (by linarith) h).trans ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) hs.le
  · have : Tendsto (fun s : ℝ => |s - t| / (t / 2)) (𝓝 t) (𝓝 (|t - t| / (t / 2))) := Continuous.tendsto (by fun_prop) t
    simpa using this

theorem Eg_lip (a b : ℝ) : ‖Eg K η b - Eg K η a‖ ≤ η * |b - a| := by
  have hs : IsSelfAdjoint K := hK.isSelfAdjoint
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ‖cfc (eE (η * b)) K - cfc (eE (η * a)) K‖ ≤ η * (b - a) := fun a b ha hab => by
    rw [← cfc_sub _ _ K (eE_cont (mul_nonneg hη.le (ha.trans hab))).continuousOn (eE_cont (by positivity)).continuousOn]
    refine norm_cfc_le (mul_nonneg hη.le (by linarith)) fun x _ => ?_
    refine (eE_diff (by positivity : 0 ≤ η * a) (by gcongr)).trans (le_of_eq (by ring))
  unfold Eg
  have h3 : |max b 0 - max a 0| ≤ |b - a| := abs_max_sub_max_le_abs b a 0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hη.le)
  rcases le_total (max a 0) (max b 0) with h | h
  · rw [abs_of_nonneg (by linarith)]; exact key _ _ (le_max_right _ _) h
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (by linarith)]; exact key _ _ (le_max_right _ _) h

theorem Eg_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt (Eg K η) (-(η • Sg K η t)) t := by
  have hs : IsSelfAdjoint K := hK.isSelfAdjoint
  rw [hasDerivAt_iff_isLittleO]
  have hO : (fun s => Eg K η s - Eg K η t - (s - t) • -(η • Sg K η t)) =O[𝓝 t] fun s => (s - t) ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (η ^ 2 * (4 / (η * t))) ?_
    filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (t / 2) by simp [ht])] with s hs'
    have hs' : t / 2 < s := hs'
    have e : Eg K η s - Eg K η t - (s - t) • -(η • Sg K η t) = cfc (fun x => eE (η * s) x - eE (η * t) x + (η * s - η * t) * eS (η * t) x) K := by
      have c1 := (eE_cont (show 0 ≤ η * s by have : 0 < s := by linarith
                                             positivity))
      have c2 := (eE_cont (show 0 ≤ η * t by positivity))
      have c3 := eS_cont (show 0 < η * t by positivity)
      rw [cfc_add K (fun x => eE (η * s) x - eE (η * t) x) (fun x => (η * s - η * t) * eS (η * t) x) (c1.sub c2).continuousOn (continuous_const.mul c3).continuousOn,
        cfc_sub _ _ K c1.continuousOn c2.continuousOn, cfc_const_mul _ _ K c3.continuousOn]
      unfold Eg Sg
      rw [max_eq_left (by linarith), max_eq_left ht.le, if_pos ht]
      module
    rw [e, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine norm_cfc_le (by positivity) fun x _ => ?_
    refine (eE_taylor (show 0 < η * t by positivity) (by nlinarith)).trans (le_of_eq (by ring))
  refine hO.trans_isLittleO ?_
  have := (Asymptotics.isLittleO_pow_sub_sub t (by norm_num : 1 < 2)); simpa using this

theorem Eg_deriv_neg {t : ℝ} (ht : t < 0) : HasDerivAt (Eg K η) (-(η • Sg K η t)) t := by
  have : Sg K η t = 0 := by unfold Sg; rw [if_neg (by linarith)]
  rw [this, smul_zero, neg_zero]
  refine (hasDerivAt_const t K).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
  exact Eg_zero hK hη (le_of_lt hs)

/-- strong continuity at `0` on a dense set, hence everywhere -/
theorem Sg_strong (hi : Function.Injective K) (x : Y) : Tendsto (fun t => Sg K η t x) (𝓝[>] 0) (𝓝 x) := by
  have hs : IsSelfAdjoint K := hK.isSelfAdjoint
  have hd : DenseRange K := by
    have h1 : (LinearMap.range (K : Y →ₗ[ℂ] Y))ᗮ = ⊥ := by
      rw [eq_bot_iff]; intro y hy
      have : K y = 0 := by
        apply ext_inner_left ℂ; intro v
        rw [inner_zero_right]; refine (hK.isSymmetric v y).symm.trans ?_
        exact hy _ ⟨v, rfl⟩
      exact hi (by simpa using this)
    have h2 := (Submodule.topologicalClosure_eq_top_iff (K := LinearMap.range (K : Y →ₗ[ℂ] Y))).2 h1
    rw [DenseRange, dense_iff_closure_eq]
    have h3 := congrArg (fun S : Submodule ℂ Y => (S : Set Y)) h2
    simp only [Submodule.topologicalClosure_coe, Submodule.top_coe] at h3
    exact h3
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨u, hu⟩ := hd.exists_dist_lt x (show 0 < ε / 3 by linarith)
  refine ⟨ε / (3 * (η * (‖u‖ + 1))), by positivity, fun t ht htd => ?_⟩
  have ht : 0 < t := ht
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht, lt_div_iff₀ (by positivity)] at htd
  have e1 : Sg K η t (K u) = Eg K η t u := by rw [Eg_eq' hK hη ht]; rfl
  have e2 : ‖Eg K η t u - K u‖ ≤ η * t * ‖u‖ := by
    have h1 := Eg_lip hK hη 0 t
    rw [Eg_zero hK hη le_rfl, sub_zero, abs_of_pos ht] at h1
    exact ((Eg K η t - K).le_opNorm u).trans (by gcongr)
  have e3 : ‖Sg K η t (x - K u)‖ ≤ ‖x - K u‖ := by
    have := (Sg K η t).le_of_opNorm_le (Sg_norm hK hη t) (x - K u); rwa [one_mul] at this
  rw [dist_eq_norm] at hu ⊢
  have e4 : Sg K η t x - x = Sg K η t (x - K u) + (Eg K η t u - K u) - (x - K u) := by rw [map_sub, e1]; abel
  rw [e4]
  have n1 := norm_sub_le (Sg K η t (x - K u) + (Eg K η t u - K u)) (x - K u)
  have n2 := norm_add_le (Sg K η t (x - K u)) (Eg K η t u - K u)
  have : 0 < η * t := by positivity
  nlinarith

end op

end

end Tearing
