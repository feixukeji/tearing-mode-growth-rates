import Tearing.EnC4

/-! # Derivative of the energy along solutions, and Gronwall's inequality -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem hd_lin {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Z] [NormedSpace ℂ Z] (L : X →L[ℂ] Z) {f : ℝ → X} {f' : X} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f f' s t) : HasDerivWithinAt (fun t => L (f t)) (L f') s t :=
  ((L.restrictScalars ℝ).hasFDerivAt (x := f t)).comp_hasDerivWithinAt t h

theorem NB_conj (P : Prof c C) (k a C1 : ℝ) (y y' : H1) (z z' : H10) : conj (NB P k a C1 y z y' z') = NB P k a C1 y' z' y z := by
  unfold NB
  rw [map_add, map_add, Qs_conj, map_mul, Complex.conj_ofReal, map_mul, Complex.conj_conj]
  have : conj (ipk k (z:H1) z') = ipk k (z':H1) z := by unfold ipk; simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, inner_conj_symm]
  rw [this]; ring

theorem hd_inner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {f g : ℝ → X} {f' g' : X} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) : HasDerivWithinAt (fun t => ⟪f t, g t⟫) (⟪f t, g'⟫ + ⟪f', g t⟫) s t := hf.inner ℂ hg

theorem NN_deriv (P : Prof c C) (k a C1 : ℝ) {Y : ℝ → H1} {Z : ℝ → H10} {Y' : H1} {Z' : H10} {s : Set ℝ} {t : ℝ}
    (hY : HasDerivWithinAt Y Y' s t) (hZ : HasDerivWithinAt Z Z' s t) :
    HasDerivWithinAt (fun t => NN P k a C1 (Y t) (Z t)) (2 * (NB P k a C1 Y' Z' (Y t) (Z t)).re) s t := by
  have y0 := hd_lin H1.toL2 hY
  have y1 := hd_lin H1.d hY
  have y2 := hd_lin (mulL P.V) y0
  have y3 := hd_lin (mnL a) y0
  have z0 := hd_lin (H1.toL2.comp H10.subtypeL) hZ
  have z1 := hd_lin (H1.d.comp H10.subtypeL) hZ
  have q := ((((hd_inner y1 y1).add ((hd_inner y0 y0).const_mul ((k:ℂ) ^ 2))).sub (hd_inner y0 y2)).add ((hd_inner z1 z1).add ((hd_inner z0 z0).const_mul ((k:ℂ) ^ 2)))).add ((hd_inner y3 y3).const_mul (((C1 / k : ℝ) : ℂ)))
  have q' := (Complex.reCLM.hasFDerivAt).comp_hasDerivWithinAt t q
  have e0 : ∀ a b : ℂ, ⟪a, b⟫ = b * conj a := fun a b => by simp
  have e1 : ∀ y z y' z', NB P k a C1 y z y' z' = ⟪H1.d y', H1.d y⟫ + (k:ℂ) ^ 2 * ⟪H1.toL2 y', H1.toL2 y⟫ - ⟪H1.toL2 y', mulL P.V (H1.toL2 y)⟫ +
      (⟪H1.d (z':H1), H1.d (z:H1)⟫ + (k:ℂ) ^ 2 * ⟪H1.toL2 (z':H1), H1.toL2 (z:H1)⟫) + ((C1 / k : ℝ) : ℂ) * ⟪mnL a (H1.toL2 y'), mnL a (H1.toL2 y)⟫ := fun y z y' z' => by
    rw [e0]; unfold NB Qs ipk; rfl
  have key : ∀ r, NN P k a C1 (Y r) (Z r) = (NB P k a C1 (Y r) (Z r) (Y r) (Z r)).re := fun r => by rw [NB_self, Complex.ofReal_re]
  have q2 := q'.congr_of_eventuallyEq (f₁ := fun r => NN P k a C1 (Y r) (Z r)) (Eventually.of_forall fun r => by simp only; rw [key, e1]; rfl) (by rw [key, e1]; rfl)
  refine q2.congr_deriv ?_
  have e2 : (NB P k a C1 (Y t) (Z t) Y' Z').re = (NB P k a C1 Y' Z' (Y t) (Z t)).re := by rw [← NB_conj, Complex.conj_re]
  have e3 : 2 * (NB P k a C1 Y' Z' (Y t) (Z t)).re = (NB P k a C1 Y' Z' (Y t) (Z t) + NB P k a C1 (Y t) (Z t) Y' Z').re := by rw [Complex.add_re, e2]; ring
  rw [e3, e1, e1]
  rw [Complex.reCLM_apply]
  congr 1
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]; ring

/-- Gronwall's inequality in the form needed -/
theorem gron {E E' : ℝ → ℝ} {T α b γ : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α) (hb : 0 ≤ b) (hγ : 0 ≤ γ) (h0 : E 0 = 0) (hc : ContinuousOn E (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t) (hle : ∀ t ∈ Ioo 0 T, E' t ≤ α * E t + b * t ^ 2 * Real.exp (2 * γ * t)) :
    ∀ t ∈ Icc 0 T, E t ≤ b * t ^ 3 * Real.exp ((α + 2 * γ) * t) := by
  intro t ht
  set h : ℝ → ℝ := fun t => E t * Real.exp (-(α * t)) - b * t ^ 3 * Real.exp (2 * γ * t) with hh
  have hdh : ∀ t ∈ Ioo 0 T, HasDerivAt h (E' t * Real.exp (-(α * t)) + E t * (-α * Real.exp (-(α * t))) - (b * (3 * t ^ 2) * Real.exp (2 * γ * t) + b * t ^ 3 * (2 * γ * Real.exp (2 * γ * t)))) t := fun t ht => by
    have a1 : HasDerivAt (fun t => Real.exp (-(α * t))) (-α * Real.exp (-(α * t))) t := by
      have := (((hasDerivAt_id t).const_mul α).neg).exp; refine this.congr_deriv ?_; simp; ring
    have a2 : HasDerivAt (fun t => Real.exp (2 * γ * t)) (2 * γ * Real.exp (2 * γ * t)) t := by
      have := ((hasDerivAt_id t).const_mul (2 * γ)).exp; refine this.congr_deriv ?_; simp; ring
    have a3 : HasDerivAt (fun t : ℝ => b * t ^ 3) (b * (3 * t ^ 2)) t := by
      have := (hasDerivAt_pow 3 t).const_mul b; refine this.congr_deriv ?_; norm_num
    exact ((hd t ht).mul a1).sub (a3.mul a2)
  have hm : AntitoneOn h (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ (fun t ht => ?_) fun t ht => ?_
    · exact (hc.mul (by fun_prop)).sub (by fun_prop)
    · rw [interior_Icc] at ht; exact (hdh t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hdh t ht).deriv]
      have e1 := Real.exp_pos (-(α * t)); have e2 := Real.exp_pos (2 * γ * t)
      have e3 : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hα ht.1.le; linarith)
      have e4 := mul_le_mul_of_nonneg_right (hle t ht) e1.le
      have e5 : 0 ≤ b * t ^ 2 * Real.exp (2 * γ * t) := by positivity
      have e6 : 0 ≤ b * t ^ 3 * (2 * γ * Real.exp (2 * γ * t)) := by have := ht.1; positivity
      have e7 := mul_le_mul_of_nonneg_left e3 e5
      nlinarith
  have h1 := hm (left_mem_Icc.2 hT) ht ht.1
  simp only [hh] at h1
  rw [h0] at h1
  have h2 : E t * Real.exp (-(α * t)) ≤ b * t ^ 3 * Real.exp (2 * γ * t) := by simpa using h1
  calc E t = E t * Real.exp (-(α * t)) * Real.exp (α * t) := by rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ b * t ^ 3 * Real.exp (2 * γ * t) * Real.exp (α * t) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

end

end Tearing
