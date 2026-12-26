import Tearing.E7d
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Proposition 3.7 under hypothesis (H) -/

open MeasureTheory Set Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace ContDiff

namespace Tearing

noncomputable section

/-- Hadamard's lemma -/
theorem hada {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, f x = x * g x := by
  have h1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  refine ⟨fun x => ∫ t in (0:ℝ)..1, deriv f (x * t), ?_, fun x => ?_⟩
  · exact ContDiff.parametric_intervalIntegral (f := fun p : ℝ × ℝ => deriv f (p.1 * p.2)) (h1.comp (contDiff_fst.mul contDiff_snd))
  · have h2 : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => f (x * t)) (x * deriv f (x * t)) t := fun t _ => by
      have := hd_comp (g := fun t => x * t) ((hf.differentiable (by simp) (x * t)).hasDerivAt) ((hasDerivAt_id t).const_mul x)
      refine this.congr_deriv ?_; rw [mul_one, mul_comm]
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (by
      apply Continuous.intervalIntegrable; have := h1.continuous; fun_prop)
    rw [intervalIntegral.integral_const_mul, mul_one, mul_zero, h0, sub_zero] at h3
    exact h3.symm

theorem hada_pow (n : ℕ) : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → f =O[𝓝[≠] 0] (fun x => x ^ n) → ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, f x = x ^ n * g x := by
  induction n with
  | zero => intro f hf _; exact ⟨f, hf, fun x => by simp⟩
  | succ n ih =>
    intro f hf hO
    have h0 : f 0 = 0 := by
      have h1 : Tendsto (fun x : ℝ => x ^ (n + 1)) (𝓝[≠] 0) (𝓝 0) := by
        have : Tendsto (fun x : ℝ => x ^ (n + 1)) (𝓝 0) (𝓝 (0 ^ (n + 1))) := (continuous_pow (n + 1)).tendsto 0
        rw [zero_pow (Nat.succ_ne_zero n)] at this; exact this.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique ((hf.continuous.tendsto 0).mono_left nhdsWithin_le_nhds) (hO.trans_tendsto h1)
    obtain ⟨g, hg, hfg⟩ := hada hf h0
    have hO' : g =O[𝓝[≠] 0] (fun x => x ^ n) := by
      obtain ⟨K, hK⟩ := hO.bound
      refine IsBigO.of_bound K ?_
      filter_upwards [hK, self_mem_nhdsWithin] with x h1 hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [hfg, norm_mul, norm_pow, pow_succ] at h1
      rw [norm_pow]
      refine le_of_mul_le_mul_left ?_ hx'
      linarith
    obtain ⟨g2, hg2, h2⟩ := ih hg hO'
    exact ⟨g2, hg2, fun x => by rw [hfg, h2, pow_succ]; ring⟩

namespace HypH

variable {F : ℝ → ℝ} {B : ℝ} (h : HypH F B)
include h

theorem F2_odd0 : deriv (deriv F) 0 = 0 := h.F2_zero

theorem factor : ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ x, F x = x * r x) ∧ ∀ x, 0 < r x := by
  obtain ⟨r, hr, hFr⟩ := hada h.smooth h.F_zero
  refine ⟨r, hr, hFr, fun x => ?_⟩
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h1 := h.F_pos (neg_pos.2 hx)
    rw [h.odd, hFr] at h1; nlinarith
  · have h1 : HasDerivAt F (r 0) 0 := by
      have := (hasDerivAt_id (0:ℝ)).mul (hr.differentiable (by simp) 0).hasDerivAt
      have e : F = fun x => id x * r x := funext hFr
      rw [e]; refine this.congr_deriv ?_; simp
    rw [hx, ← (h.d1 0).unique h1]; exact h.deriv_pos 0 le_rfl
  · have h1 := h.F_pos hx
    rw [hFr] at h1; exact (pos_iff_pos_of_mul_pos h1).1 hx

theorem V_smooth : ContDiff ℝ ∞ (Vof F) := by
  obtain ⟨r, hr, hFr, hr0⟩ := h.factor
  obtain ⟨s, hs, hFs⟩ := hada h.s2 h.F2_zero
  have h1 : ContDiff ℝ ∞ (fun x => -(s x) / r x) := hs.neg.div hr fun x => (hr0 x).ne'
  have e : Vof F = fun x => -(s x) / r x := by
    apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) h.V_cont h1.continuous
    intro x hx
    have hx' : x ≠ 0 := hx
    have := (hr0 x).ne'
    unfold Vof; rw [if_neg hx', it2, hFs, hFr]; field_simp
  rw [e]; exact h1

theorem exists_chi (hO : Vof F =O[𝓝 0] fun x => x ^ 4) (h2 : ∃ K, ∀ x > 0, |deriv (deriv (Vof F)) x| ≤ K) :
    ∃ χ χ1 χ2 : ℝ → ℝ, Cb χ ∧ Cb χ1 ∧ Cb χ2 ∧ (∀ x > 0, HasDerivAt χ (χ1 x) x) ∧ (∀ x > 0, HasDerivAt χ1 (χ2 x) x) ∧
      ∀ x, 0 ≤ x → Vof F x = F x ^ 4 * χ x := by
  obtain ⟨r, hr, hFr, hr0⟩ := h.factor
  obtain ⟨g, hg, hVg⟩ := hada_pow 4 h.V_smooth (hO.mono nhdsWithin_le_nhds)
  obtain ⟨K2, hK2⟩ := h2
  obtain ⟨C0, c0, hC0, hc0, hdec⟩ := h.decay
  set χ : ℝ → ℝ := fun x => g x / r x ^ 4 with hχ
  have hs : ContDiff ℝ ∞ χ := hg.div (hr.pow 4) fun x => pow_ne_zero 4 (hr0 x).ne'
  have hs1 : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hs).2
  have hs2 : ContDiff ℝ ∞ (deriv (deriv χ)) := (contDiff_infty_iff_deriv.1 hs1).2
  have hV : ∀ x, Vof F x = F x ^ 4 * χ x := fun x => by
    have := (hr0 x).ne'
    rw [hVg, hFr, hχ]; field_simp
  have d0 : ∀ x, HasDerivAt χ (deriv χ x) x := fun x => (hs.differentiable (by simp) x).hasDerivAt
  have d1 : ∀ x, HasDerivAt (deriv χ) (deriv (deriv χ) x) x := fun x => (hs1.differentiable (by simp) x).hasDerivAt
  have hVs1 : ContDiff ℝ ∞ (deriv (Vof F)) := (contDiff_infty_iff_deriv.1 h.V_smooth).2
  have dV0 : ∀ x, HasDerivAt (Vof F) (deriv (Vof F) x) x := fun x => (h.V_smooth.differentiable (by simp) x).hasDerivAt
  have dV1 : ∀ x, HasDerivAt (deriv (Vof F)) (deriv (deriv (Vof F)) x) x := fun x => (hVs1.differentiable (by simp) x).hasDerivAt
  -- formulas away from zero
  set q : ℝ → ℝ := fun x => (F x)⁻¹ with hq
  have dq : ∀ x > 0, HasDerivAt q (-(deriv F x) * q x ^ 2) x := fun x hx => by
    refine ((h.d1 x).inv (h.F_pos hx).ne').congr_deriv ?_
    rw [hq]; have := (h.F_pos hx).ne'; field_simp
  have f0 : ∀ x > 0, χ x = Vof F x * q x ^ 4 := fun x hx => by
    have := (h.F_pos hx).ne'
    rw [hV, hq]; field_simp
  have f1 : ∀ x > 0, deriv χ x = deriv (Vof F) x * q x ^ 4 - 4 * Vof F x * q x ^ 5 * deriv F x := fun x hx => by
    have a1 := (dV0 x).mul ((dq x hx).fun_pow 4)
    have a2 : χ =ᶠ[𝓝 x] fun x => Vof F x * q x ^ 4 := by filter_upwards [lt_mem_nhds hx] with y hy using f0 y hy
    rw [(a1.congr_of_eventuallyEq a2).deriv]; push_cast; ring
  have f2 : ∀ x > 0, deriv (deriv χ) x = deriv (deriv (Vof F)) x * q x ^ 4 - 8 * deriv (Vof F) x * q x ^ 5 * deriv F x + 20 * Vof F x * q x ^ 6 * deriv F x ^ 2 +
      4 * Vof F x ^ 2 * q x ^ 5 * F x := fun x hx => by
    have a1 := ((dV1 x).mul ((dq x hx).fun_pow 4)).sub ((((dV0 x).const_mul 4).mul ((dq x hx).fun_pow 5)).mul (h.d2 x))
    have a2 : deriv χ =ᶠ[𝓝 x] fun x => deriv (Vof F) x * q x ^ 4 - 4 * Vof F x * q x ^ 5 * deriv F x := by filter_upwards [lt_mem_nhds hx] with y hy using f1 y hy
    rw [(a1.congr_of_eventuallyEq a2).deriv, h.V_eq hx]; push_cast; simp only [Pi.mul_apply]; ring
  have hF1 := h.F_pos one_pos
  set Q := (F 1)⁻¹ with hQ
  have hQ0 : 0 < Q := by positivity
  have b1 : ∀ x, 1 ≤ x → |q x| ≤ Q := fun x hx => by
    rw [hq, abs_inv, abs_of_pos (h.F_pos (by linarith))]
    exact inv_anti₀ hF1 (h.smono.monotoneOn (by simp : (1:ℝ) ∈ Ici 0) (by simp; linarith) hx)
  have b2 : ∀ x, 1 ≤ x → |Vof F x| ≤ C0 ∧ |deriv (Vof F) x| ≤ C0 := fun x hx => by
    have a1 := hdec x
    have a2 : C0 * Real.exp (-c0 * |x|) ≤ C0 * 1 := by gcongr; exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x])
    constructor <;> linarith [abs_nonneg (Vof F x), abs_nonneg (deriv (Vof F) x)]
  have b3 : ∀ x, 1 ≤ x → |deriv F x| ≤ deriv F 0 := fun x hx => by
    rw [abs_of_pos (h.deriv_pos x (by linarith))]; exact h.anti1 (by simp) (by simp; linarith) (by linarith)
  have b4 : ∀ x, 1 ≤ x → |F x| ≤ B := fun x hx => by rw [abs_of_pos (h.F_pos (by linarith))]; exact h.F_le (by linarith)
  have hb0 := h.deriv_pos 0 le_rfl
  have hB0 := h.B_pos
  -- boundedness
  have bound : ∀ m : ℝ → ℝ, Continuous m → ∀ K, (∀ x, 1 ≤ x → |m x| ≤ K) → Cb m := fun m hm K hK => by
    obtain ⟨K0, hK0⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hm.continuousOn
    refine ⟨hm, max K0 K, fun x hx => ?_⟩
    rcases le_total x 1 with h1 | h1
    · exact (hK0 x ⟨hx.le, h1⟩).trans (le_max_left _ _)
    · exact (hK x h1).trans (le_max_right _ _)
  refine ⟨χ, deriv χ, deriv (deriv χ), ?_, ?_, ?_, fun x _ => d0 x, fun x _ => d1 x, fun x _ => hV x⟩
  · refine bound _ hs.continuous (C0 * Q ^ 4) fun x hx => ?_
    rw [f0 x (by linarith), abs_mul, abs_pow]
    have := b1 x hx; have := (b2 x hx).1; gcongr
  · refine bound _ hs1.continuous (C0 * Q ^ 4 + 4 * C0 * Q ^ 5 * deriv F 0) fun x hx => ?_
    rw [f1 x (by linarith)]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have := b1 x hx; have := (b2 x hx).1; have := (b2 x hx).2; have := b3 x hx; gcongr
  · refine bound _ hs2.continuous (|K2| * Q ^ 4 + 8 * C0 * Q ^ 5 * deriv F 0 + 20 * C0 * Q ^ 6 * deriv F 0 ^ 2 + 4 * C0 ^ 2 * Q ^ 5 * B) fun x hx => ?_
    rw [f2 x (by linarith)]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    all_goals simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 4), abs_of_pos (by norm_num : (0:ℝ) < 8), abs_of_pos (by norm_num : (0:ℝ) < 20)]
    all_goals have a1 := b1 x hx; have a2 := (b2 x hx).1; have a3 := (b2 x hx).2; have a4 := b3 x hx; have a5 := b4 x hx
    · have a6 := (hK2 x (by linarith)).trans (le_abs_self _)
      gcongr
    · gcongr
    · gcongr
    · gcongr

end HypH

/-- **Proposition 3.7 / Theorem D(e), second half**, for any profile in the working class that comes from (H). -/
theorem prop37 {F : ℝ → ℝ} {B : ℝ} (h : HypH F B) (hO : Vof F =O[𝓝 0] fun x => x ^ 4)
    (h2 : ∃ K c0 : ℝ, 0 < c0 ∧ ∀ x > 0, |deriv (deriv (Vof F)) x| ≤ K * Real.exp (-c0 * x))
    {c C : ℝ} (P : Prof c C) (hF : P.F = F) (hV : P.V = Vof F) (hP : P.Mono) {k : ℝ} (hk : 0 < k) (hD : P.D k = 0) :
    Nst P k < 0 ∧ ∀ ε > 0, ∃ η0 > 0, ∀ η : ℝ, 0 < η → η ≤ η0 →
      (∃ γ : ℝ, 0 < γ ∧ |γ - (-Nst P k * √(k * P.b) / (k ^ 2 * C0)) ^ 4 * η ^ 7| ≤ ε * η ^ 7 ∧
        (γ:ℂ) ∉ (Gc P.F P.V k η).resolventSet ∧ IsSimpleEig (GcG P.F P.V k η) γ) ∧
      ∀ᶠ k' in 𝓝 k, ∃ γ : ℝ, 0 < γ ∧ (γ:ℂ) ∉ (Gc P.F P.V k' η).resolventSet := by
  have h3 : ∃ K, ∀ x > 0, |deriv (deriv (Vof F)) x| ≤ K := by
    obtain ⟨K, c0, hc0, hK⟩ := h2
    refine ⟨|K|, fun x hx => (hK x hx).trans ?_⟩
    calc _ ≤ |K| * 1 := by gcongr; exact le_abs_self K; exact Real.exp_le_one_iff.2 (by nlinarith)
      _ = _ := mul_one _
  obtain ⟨χ, χ1, χ2, a0, a1, a2, a3, a4, a5⟩ := h.exists_chi hO h3
  exact Chi.prop37 (χ := χ) (χ1 := χ1) (χ2 := χ2) ⟨a0, a1, a2, a3, a4, fun x hx => by rw [hV, hF]; exact a5 x hx⟩ hP hk hD

end

end Tearing
