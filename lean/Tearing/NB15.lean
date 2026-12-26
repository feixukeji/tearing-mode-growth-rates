import Tearing.NB14

/-! # Nonlinear instability for classical solutions, from an unstable state -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate ContDiff

namespace Tearing

noncomputable section

/-- the conclusion of Theorem F -/
def NonlinearInstability (F : ℝ → ℝ) (k ν η : ℝ) : Prop :=
  ∃ c0 > 0, ∃ C0 > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 → ∃ T, 0 < T ∧ T ≤ C0 * Real.log (1 / ε) ∧ ∃ u1 u2 b1 b2 p : ℝ → ℝ → ℝ → ℝ,
    IsMHD F k ν η T u1 u2 b1 b2 p ∧
    -- the solution is continuous in time with values in `H²`
    (∀ t0 ∈ Icc 0 T, Tendsto (fun t => H2sq k (fun x y => u1 t x y - u1 t0 x y) + H2sq k (fun x y => u2 t x y - u2 t0 x y) +
      H2sq k (fun x y => b1 t x y - b1 t0 x y) + H2sq k (fun x y => b2 t x y - b2 t0 x y)) (𝓝[Icc 0 T] t0) (𝓝 0)) ∧
    -- `‖(u, B - F e_y)(0)‖_{H²} ≤ ε`
    H2sq k (u1 0) + H2sq k (u2 0) + H2sq k (b1 0) + H2sq k (fun x y => b2 0 x y - F x) ≤ ENNReal.ofReal (ε ^ 2) ∧
    -- `‖(u, B - F e_y)(T)‖_{L²} ≥ c₀`
    ENNReal.ofReal (c0 ^ 2) ≤ L2sq k (u1 T) + L2sq k (u2 T) + L2sq k (b1 T) + L2sq k (fun x y => b2 T x y - F x)

variable {k : ℝ} (hk : 0 < k) {F F1 F2 F3 : ℝ → ℝ} {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η)
local notation "𝒬" => mhd hk F F1 F2 F3 hν hη

theorem JJ_le (w : H4) : ‖JJ k w‖ ≤ ‖w‖ := by
  have h : ‖JJ k‖ ≤ 1 := Dg_norm zero_le_one fun _ => La_neg_BM (by norm_num)
  calc _ ≤ ‖JJ k‖ * ‖w‖ := (JJ k).le_opNorm w
    _ ≤ 1 * ‖w‖ := by gcongr
    _ = _ := one_mul _

theorem instab_of_state (h1 : C2b F F1 F2) (h2 : C2b F1 F2 F3) {lam0 : ℂ} (hl : 0 < lam0.re) {W : H4} (hW : W ≠ 0)
    (hmild : ∀ t : ℝ, 0 < t → t ≤ 1 → Complex.exp (lam0 * t) • W = (𝒬).E t W + ∫ s in (0:ℝ)..t, (𝒬).K (t - s) ((𝒬).L (Complex.exp (lam0 * s) • W)))
    (hP : P0 k W = W) : NonlinearInstability F k ν η := by
  obtain ⟨τ, hτ, hτ1, c0, hc0, C0, hC0, ε0, hε0, H⟩ := mhd_instab hk h1 h2 hν hη hl hW hmild hP
  have hpi := Real.pi_pos
  set A := √(48 * Real.pi / k) + 1 with hA
  have hA1 : 1 ≤ A := by rw [hA]; linarith [Real.sqrt_nonneg (48 * Real.pi / k)]
  have hA2 : 48 * Real.pi / k ≤ A ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ 48 * Real.pi / k by positivity)
    rw [hA]; nlinarith [Real.sqrt_nonneg (48 * Real.pi / k)]
  have hA0 : 0 < A := by linarith
  refine ⟨√(2 * Real.pi / k) * c0, by positivity, 2 * C0, by positivity, min ε0 (min (1 / A) (c0 / 2)), by positivity, fun ε hε hle => ?_⟩
  have l1 : ε ≤ ε0 := hle.trans (min_le_left _ _)
  have l2 : ε ≤ 1 / A := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l3 : ε ≤ c0 / 2 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε' : ε / A ≤ ε := div_le_self hε.le hA1
  obtain ⟨n, u, w, a0, a1, a2, a3, a4⟩ := H (ε / A) (by positivity) (hε'.trans l1)
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at a3; have := a3.trans ((JJ_le (u 0)).trans a0); linarith
    · exact h
  obtain ⟨V, b0, b1, b2, b3, b4⟩ := chain hk hν hη hτ hτ1 a1 a2
  set T := (n:ℝ) * τ with hT
  have hT0 : 0 < T := by have : (0:ℝ) < n := by exact_mod_cast hn
                         positivity
  have m0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.le⟩
  have mT : T ∈ Icc 0 T := ⟨hT0.le, le_rfl⟩
  have eF : ∀ t, (fun x y => (F x + fd k (V t) 3 x y) - F x) = fd k (V t) 3 := fun t => by funext x y; ring
  refine ⟨T, hT0, ?_, _, _, _, _, _, classical hk hν hη h1 h2 b3 b4, fun t0 ht0 => ?_, ?_, ?_⟩
  · have h3 : T ≤ (n + 1) * τ := by rw [hT]; gcongr; linarith
    have h4 : Real.log (1 / (ε / A)) ≤ 2 * Real.log (1 / ε) := by
      rw [one_div_div, one_div, Real.log_inv, Real.log_div hA0.ne' hε.ne']
      have h5 : Real.log A ≤ Real.log (1 / ε) := Real.log_le_log hA0 (by rw [le_div_iff₀ hε]; rw [le_div_iff₀ hA0] at l2; linarith)
      rw [one_div, Real.log_inv] at h5; linarith
    calc T ≤ C0 * Real.log (1 / (ε / A)) := h3.trans a4
      _ ≤ C0 * (2 * Real.log (1 / ε)) := by gcongr
      _ = _ := by ring
  · have q := fun i => H2_dist hk b2 i ht0
    have e : ∀ t, (fun x y => (F x + fd k (V t) 3 x y) - (F x + fd k (V t0) 3 x y)) = fun x y => fd k (V t) 3 x y - fd k (V t0) 3 x y := fun t => by funext x y; ring
    simp only [e]
    have := (((q 0).add (q 1)).add (q 2)).add (q 3)
    simpa using this
  · simp only [eF]
    have q := fun i => H2sq_le hk (V 0) i
    refine (add_le_add (add_le_add (add_le_add (q 0) (q 1)) (q 2)) (q 3)).trans ?_
    have hp : 0 ≤ 12 * Real.pi / k * ‖V 0‖ ^ 2 := by positivity
    rw [← ENNReal.ofReal_add hp hp, ← ENNReal.ofReal_add (by positivity) hp, ← ENNReal.ofReal_add (by positivity) hp]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : ‖V 0‖ * A ≤ ε := by rw [b0]; rwa [le_div_iff₀ hA0] at a0
    calc _ = 48 * Real.pi / k * ‖V 0‖ ^ 2 := by ring
      _ ≤ A ^ 2 * ‖V 0‖ ^ 2 := by gcongr
      _ = (‖V 0‖ * A) ^ 2 := by ring
      _ ≤ _ := by gcongr
  · simp only [eF]
    have q := L2sq_ge hk (b3 T mT).1 hc0.le (by rw [b1]; exact a3)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact q

end

end Tearing
