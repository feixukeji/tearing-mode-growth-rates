import Tearing.NB19
import Tearing.NonMono

/-! # Theorem F for the profiles of the paper -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Tearing

noncomputable section

variable {F : ℝ → ℝ} {B : ℝ}

namespace HypN
variable (h : HypN F B)
include h

theorem oddF2 (x : ℝ) : deriv (deriv F) (-x) = -deriv (deriv F) x := by
  have h1 : HasDerivAt (fun y => deriv F (-y)) (-(deriv (deriv F) (-x))) x := by
    have := hd_comp (g := fun y => -y) (h.d2 (-x)) (hasDerivAt_neg x); convert this using 1; ring
  have e : (fun y => deriv F (-y)) = deriv F := funext h.even1
  rw [e] at h1; linarith [h1.unique (h.d2 x)]
theorem evenF3 (x : ℝ) : deriv (deriv (deriv F)) (-x) = deriv (deriv (deriv F)) x := by
  have h1 : HasDerivAt (fun y => deriv (deriv F) (-y)) (-(deriv (deriv (deriv F)) (-x))) x := by
    have := hd_comp (g := fun y => -y) (h.d3 (-x)) (hasDerivAt_neg x); convert this using 1; ring
  have e : (fun y => deriv (deriv F) (-y)) = fun y => -deriv (deriv F) y := funext h.oddF2
  rw [e] at h1; linarith [h1.unique (h.d3 x).neg]

theorem bdd_all : ∃ M, ∀ x, |F x| ≤ M ∧ |deriv F x| ≤ M ∧ |deriv (deriv F) x| ≤ M ∧ |deriv (deriv (deriv F)) x| ≤ M := by
  obtain ⟨c, C, P, e1, e2, e3, -, -, -⟩ := h.exists_prof
  obtain ⟨C0, c0, hC0, hc0, hdec⟩ := h.decay
  have hC := P.C_ge
  have hC1 : 0 < C := by linarith
  have ex : ∀ x, 0 ≤ x → C * Real.exp (-(c * x)) ≤ C := fun x hx => mul_le_of_le_one_right hC1.le (P.exp_le_one hx)
  have b0 : ∀ x, 0 ≤ x → |F x| ≤ C := fun x hx => by rw [abs_of_nonneg (h.F_nonneg hx), ← e1]; exact P.F_le x hx
  have b1 : ∀ x, 0 ≤ x → |deriv F x| ≤ C := fun x hx => by rw [← e2]; exact (P.F1_dec x hx).trans (ex x hx)
  have bV : ∀ x, 0 ≤ x → |Vof F x| ≤ C := fun x hx => by rw [← e3]; exact (P.V_dec x hx).trans (ex x hx)
  have bV' : ∀ x, |deriv (Vof F) x| ≤ C0 := fun x => by
    have := hdec x
    have h2 : C0 * Real.exp (-c0 * |x|) ≤ C0 := mul_le_of_le_one_right hC0.le (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x]))
    linarith [abs_nonneg (Vof F x)]
  have b2 : ∀ x, 0 < x → |deriv (deriv F) x| ≤ C * C := fun x hx => by
    rw [h.V_eq hx, abs_neg, abs_mul]; gcongr; exacts [bV x hx.le, b0 x hx.le]
  have b3 : ∀ x, 0 < x → |deriv (deriv (deriv F)) x| ≤ C0 * C + C * C := fun x hx => by
    have d : HasDerivAt (fun y => -(Vof F y * F y)) (-(deriv (Vof F) x * F x + Vof F x * deriv F x)) x := ((h.V_diff hx).hasDerivAt.mul (h.d1 x)).neg
    have d' : HasDerivAt (deriv (deriv F)) (-(deriv (Vof F) x * F x + Vof F x * deriv F x)) x := by
      refine d.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy; exact h.V_eq hy
    rw [d'.deriv, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    exacts [bV' x, b0 x hx.le, bV x hx.le, b1 x hx.le]
  set M := C + C * C + (C0 * C + C * C) + |deriv (deriv (deriv F)) 0| with hM
  have key : ∀ x, 0 ≤ x → |F x| ≤ M ∧ |deriv F x| ≤ M ∧ |deriv (deriv F) x| ≤ M ∧ |deriv (deriv (deriv F)) x| ≤ M := fun x hx => by
    have z := abs_nonneg (deriv (deriv (deriv F)) 0)
    have p1 : 0 < C * C := by positivity
    have p2 : 0 < C0 * C := by positivity
    refine ⟨(b0 x hx).trans (by linarith), (b1 x hx).trans (by linarith), ?_, ?_⟩
    · rcases hx.eq_or_lt with h0 | h0
      · rw [← h0, h.F2_zero, abs_zero]; linarith
      · exact (b2 x h0).trans (by linarith)
    · rcases hx.eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · exact (b3 x h0).trans (by linarith)
  refine ⟨M, fun x => ?_⟩
  rcases le_total 0 x with hx | hx
  · exact key x hx
  · have k := key (-x) (by linarith)
    rw [h.odd, h.even1, h.oddF2, h.evenF3, abs_neg, abs_neg] at k; exact k

theorem c2b : C2b F (deriv F) (deriv (deriv F)) ∧ C2b (deriv F) (deriv (deriv F)) (deriv (deriv (deriv F))) := by
  obtain ⟨M, hM⟩ := h.bdd_all
  have c0 : BC F := ⟨h.smooth.continuous, M, fun x => (hM x).1⟩
  have c1 : BC (deriv F) := ⟨h.s1.continuous, M, fun x => (hM x).2.1⟩
  have c2 : BC (deriv (deriv F)) := ⟨h.s2.continuous, M, fun x => (hM x).2.2.1⟩
  have c3 : BC (deriv (deriv (deriv F))) := ⟨((contDiff_infty_iff_deriv.1 h.s2).2).continuous, M, fun x => (hM x).2.2.2⟩
  exact ⟨⟨c0, c1, c2, h.d1, h.d2⟩, ⟨c1, c2, c3, h.d2, h.d3⟩⟩

/-- **Theorem F** (nonlinear instability), for odd profiles that need not be monotone -/
theorem ThmF {k ν η : ℝ} (hk : 0 < k) (hν : 0 < ν) (hη : 0 < η)
    (hE : ∃ lam0 : ℂ, 0 < lam0.re ∧ ∃ v1 v2 h1 h2 q : ℝ → ℝ → ℂ, IsEigenmode F k ν η lam0 v1 v2 h1 h2 q) : NonlinearInstability F k ν η := by
  obtain ⟨lam0, hl, v1, v2, h1, h2, q, E⟩ := hE
  exact ThmF' hk hν hη h.c2b.1 h.c2b.2 hl E

end HypN

/-- **Theorem F** under hypothesis (H) -/
theorem HypH.ThmF (h : HypH F B) {k ν η : ℝ} (hk : 0 < k) (hν : 0 < ν) (hη : 0 < η)
    (hE : ∃ lam0 : ℂ, 0 < lam0.re ∧ ∃ v1 v2 h1 h2 q : ℝ → ℝ → ℂ, IsEigenmode F k ν η lam0 v1 v2 h1 h2 q) : NonlinearInstability F k ν η :=
  h.toN.ThmF hk hν hη hE

end

end Tearing
