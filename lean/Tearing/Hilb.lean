import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Tearing.Util

/-! # Hilbert space lemmas: coercive operators, compact perturbations, constrained problems -/

open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate

namespace Tearing

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Lax–Milgram for a bounded operator on a complex Hilbert space. -/
theorem bijective_of_coercive (T : H →L[ℂ] H) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ^ 2 ≤ ‖⟪v, T v⟫‖) : Function.Bijective T := by
  have hb : ∀ v, c * ‖v‖ ≤ ‖T v‖ := by
    intro v
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h1 := (h v).trans (norm_inner_le_norm v (T v))
      have : c * ‖v‖ * ‖v‖ ≤ ‖T v‖ * ‖v‖ := by nlinarith
      exact le_of_mul_le_mul_right this h0
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) T := by
    apply AddMonoidHomClass.antilipschitz_of_bound
    intro v
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), ← div_eq_inv_mul, le_div_iff₀ hc]
    linarith [hb v]
  refine ⟨hanti.injective, ?_⟩
  have hcl : IsClosed (T.range : Set H) := by
    rw [LinearMap.coe_range]
    exact hanti.isClosed_range T.uniformContinuous
  have : CompleteSpace T.range := hcl.completeSpace_coe
  have htop : T.range = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro v hv
    have : ⟪v, T v⟫ = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal _ v).1 hv (T v) ⟨v, rfl⟩, map_zero]
    have h2 := h v
    rw [this, norm_zero] at h2
    have : ‖v‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  intro y
  have : y ∈ T.range := by rw [htop]; trivial
  exact this

/-- An injective compact perturbation of a bijective operator is bijective. -/
theorem bijective_of_compact_perturbation {A K : H →L[ℂ] H} (hA : Function.Bijective A)
    (hK : IsCompactOperator K) (hi : Function.Injective (A + K)) :
    Function.Bijective (A + K) := by
  let Ae : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.2 hA.1) (LinearMap.range_eq_top.2 hA.2)
  have hAe : ∀ x, Ae x = A x := fun x => rfl
  let T : H →L[ℂ] H := -((Ae.symm : H →L[ℂ] H).comp K)
  have hT : IsCompactOperator T := (hK.clm_comp (Ae.symm : H →L[ℂ] H)).neg
  have hfac : ∀ x, (A + K) x = A ((1 - T) x) := by
    intro x
    have h1 : (1 - T) x = x + Ae.symm (K x) := by simp [T]
    rw [h1, map_add, add_apply]
    congr 1
    exact (Ae.apply_symm_apply (K x)).symm
  have h1 : (1:ℂ) ∈ resolventSet ℂ T := by
    refine (hT.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left fun he => ?_
    obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have h2 : T x = x := by simpa using hx.apply_eq_smul
    apply hx.2
    apply hi
    rw [map_zero, hfac]
    simp [h2]
  rw [spectrum.mem_resolventSet_iff, map_one, ContinuousLinearMap.isUnit_iff_bijective] at h1
  have : ((A + K : H →L[ℂ] H) : H → H) = A ∘ (1 - T : H →L[ℂ] H) := funext hfac
  rw [this]
  exact hA.comp h1

/-- Unique solvability of a coercive problem under one linear constraint, with an a-priori bound of
the distance to an approximate solution `Ua`. `N` is any quantity dominating the norm. -/
theorem constrained_solution (T : H →L[ℂ] H) (ι : H →L[ℂ] ℂ) (N : H → ℝ) (hN0 : ∀ u, 0 ≤ N u)
    {d : ℝ} (hd : 0 < d) (hN : ∀ u, d * ‖u‖ ^ 2 ≤ N u ^ 2) {c : ℝ} (hc : 0 < c)
    (coer : ∀ u, ι u = 0 → c * N u ^ 2 ≤ ‖⟪u, T u⟫‖) {Ua : H} :
    ∃ D : H, ι D = 0 ∧ (∀ W, ι W = 0 → ⟪W, T (Ua + D)⟫ = 0) ∧
      ∀ r, 0 ≤ r → (∀ W, ι W = 0 → ‖⟪W, T Ua⟫‖ ≤ r * N W) → N D ≤ r / c := by
  let V0 : Submodule ℂ H := ι.ker
  have hcl : IsClosed (V0 : Set H) := ι.isClosed_ker
  have : CompleteSpace V0 := hcl.completeSpace_coe
  let T0 : V0 →L[ℂ] V0 := (V0.subtypeL).adjoint.comp (T.comp V0.subtypeL)
  have hT0 : ∀ u v : V0, ⟪v, T0 u⟫ = ⟪(v : H), T u⟫ := by
    intro u v
    simp only [T0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hb : Function.Bijective T0 := by
    apply bijective_of_coercive T0 (mul_pos hc hd)
    intro v
    rw [hT0]
    refine le_trans ?_ (coer v v.2)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hN v) hc.le
  obtain ⟨D, hD⟩ := hb.2 (-(V0.subtypeL).adjoint (T Ua))
  have key : ∀ W, ι W = 0 → ⟪W, T (Ua + D)⟫ = 0 := by
    intro W hW
    have h1 := hT0 D ⟨W, hW⟩
    rw [hD, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at h1
    rw [map_add, inner_add_right, ← h1]
    exact add_neg_cancel _
  refine ⟨D, D.2, key, fun r hr h => ?_⟩
  have h1 := coer D D.2
  have h2 := key D D.2
  rw [map_add, inner_add_right] at h2
  have h3 : ‖⟪(D:H), T D⟫‖ = ‖⟪(D:H), T Ua⟫‖ := by
    rw [eq_neg_of_add_eq_zero_right h2, norm_neg]
  have h4 := h D D.2
  rw [h3] at h1
  rcases (hN0 (D:H)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [le_div_iff₀ hc]
    have : (N D * c) * N D ≤ r * N D := by nlinarith
    exact le_of_mul_le_mul_right this h0

/-- Lower bound for a Hermitian form from an approximate minimiser. -/
theorem form_lower_bound (T : H →L[ℂ] H) (hT : ∀ u v, ⟪u, T v⟫ = conj ⟪v, T u⟫)
    (ι : H →L[ℂ] ℂ) (N : H → ℝ) (hN0 : ∀ u, 0 ≤ N u) {c : ℝ} (hc : 0 < c)
    (coer : ∀ u, ι u = 0 → c * N u ^ 2 ≤ (⟪u, T u⟫).re) {Ua : H} {r : ℝ}
    (hr : ∀ W, ι W = 0 → ‖⟪W, T Ua⟫‖ ≤ r * N W) (hNs : ∀ (a : ℂ) u, N (a • u) = ‖a‖ * N u)
    (hUa : ι Ua = 1) (U : H) :
    ‖ι U‖ ^ 2 * ((⟪Ua, T Ua⟫).re - 2 * r ^ 2 / c) + c / 2 * N (U - ι U • Ua) ^ 2 ≤ (⟪U, T U⟫).re := by
  set a := ι U with ha
  set D := U - a • Ua with hD
  have hD0 : ι D = 0 := by simp [hD, hUa, ← ha]
  have hU : U = a • Ua + D := by simp [hD]
  have h1 := coer D hD0
  have h2 := hr D hD0
  have h3 : (⟪U, T U⟫).re = ‖a‖ ^ 2 * (⟪Ua, T Ua⟫).re + 2 * (a * ⟪D, T Ua⟫).re + (⟪D, T D⟫).re := by
    rw [hU]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.add_re, mul_add]
    rw [hT Ua D]
    have e0 : a * (conj a * ⟪Ua, T Ua⟫) = conj a * (a * ⟪Ua, T Ua⟫) := by ring
    rw [e0]
    have e1 : (conj a * (a * ⟪Ua, T Ua⟫)).re = ‖a‖ ^ 2 * (⟪Ua, T Ua⟫).re := by
      rw [← mul_assoc, mul_comm (conj a), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.re_ofReal_mul]
    have e2 : (conj a * conj ⟪D, T Ua⟫).re = (a * ⟪D, T Ua⟫).re := by
      rw [← map_mul, Complex.conj_re]
    rw [e1, e2]; ring
  have h4 : |(a * ⟪D, T Ua⟫).re| ≤ ‖a‖ * (r * N D) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]; gcongr
  rw [h3]
  have h5 := neg_le_of_abs_le h4
  -- 2‖a‖ r N ≤ 2 r²‖a‖²/c + c/2 N²
  have h6 : 2 * (‖a‖ * (r * N D)) ≤ ‖a‖ ^ 2 * (2 * r ^ 2 / c) + c / 2 * N D ^ 2 := by
    have : 0 ≤ (2 * r * ‖a‖ - c * N D) ^ 2 / (2 * c) := by positivity
    have e : (2 * r * ‖a‖ - c * N D) ^ 2 / (2 * c) = ‖a‖ ^ 2 * (2 * r ^ 2 / c) + c / 2 * N D ^ 2 -
        2 * (‖a‖ * (r * N D)) := by field_simp; ring
    linarith
  nlinarith

end

end Tearing
