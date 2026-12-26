import Tearing.Hilb
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Lemma 4.2: the perturbation lemma -/

open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate

namespace Tearing

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- a bounded sesquilinear form (conjugate-linear in the first slot) is given by a bounded operator -/
theorem form_op (a : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) {K : ℝ} (hK : ∀ W U, ‖a W U‖ ≤ K * ‖W‖ * ‖U‖) :
    ∃ T : H →L[ℂ] H, ∀ W U, ⟪W, T U⟫ = a W U := by
  refine ⟨(InnerProductSpace.continuousLinearMapOfBilin (a.mkContinuous₂ K hK)).adjoint, fun W U => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply]; rfl

/-- **Lemma 4.2**. The form value `𝖺(U,W)` of the paper is `a W U` here (linear in `U`, conjugate-linear in `W`). The constant is `C' = 6/c`
for the distance; `ε ≤ c/4` is what "small compared with `c`" means. -/
theorem Lem42 (a b : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (ι : H →L[ℂ] ℂ) {K c ε n : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) (hεc : ε ≤ c / 4)
    (haK : ∀ W U, ‖a W U‖ ≤ K * ‖W‖ * ‖U‖) (hsym : ∀ W U, a W U = conj (a U W)) (hco : ∀ U, ι U = 0 → c * ‖U‖ ^ 2 ≤ (a U U).re)
    (hb : ∀ W U, ‖b W U‖ ≤ ε * ‖W‖ * ‖U‖) {Ua : H} (hι : ι Ua = 1) (hn : ‖Ua‖ ≤ n) (hUa : ∀ W, ι W = 0 → a W Ua = 0) :
    ∃ U : H, (ι U = 1 ∧ ∀ W, ι W = 0 → a W U + b W U = 0) ∧ (∀ U', ι U' = 1 → (∀ W, ι W = 0 → a W U' + b W U' = 0) → U' = U) ∧
      ‖U - Ua‖ ≤ 2 / c * ε * n ∧ ‖(a Ua U + b Ua U) - a Ua Ua‖ ≤ 2 * ε * n ^ 2 ∧
      ((∃ V, V ≠ 0 ∧ ∀ W, a W V + b W V = 0) ↔ a Ua U + b Ua U = 0) := by
  obtain ⟨Ta, hTa⟩ := form_op a haK
  obtain ⟨Tb, hTb⟩ := form_op b hb
  have hn0 : 0 ≤ n := (norm_nonneg _).trans hn
  have hT : ∀ W U, ⟪W, (Ta + Tb) U⟫ = a W U + b W U := fun W U => by rw [add_apply, inner_add_right, hTa, hTb]
  have coer : ∀ u, ι u = 0 → c / 2 * ‖u‖ ^ 2 ≤ ‖⟪u, (Ta + Tb) u⟫‖ := fun u hu => by
    rw [hT]
    have h1 := hco u hu
    have h2 := hb u u
    have h3 : (a u u).re - ‖b u u‖ ≤ ‖a u u + b u u‖ := by
      have := Complex.re_le_norm (a u u + b u u)
      have := neg_le_of_abs_le (Complex.abs_re_le_norm (b u u))
      rw [Complex.add_re] at *; linarith
    have h4 : ε * ‖u‖ * ‖u‖ ≤ c / 4 * ‖u‖ ^ 2 := by rw [mul_assoc, ← sq]; gcongr
    nlinarith [sq_nonneg ‖u‖]
  obtain ⟨D, D0, D1, D2⟩ := constrained_solution (Ta + Tb) ι (fun u => ‖u‖) (fun u => norm_nonneg u) one_pos (fun u => by rw [one_mul]) (by positivity : 0 < c / 2) coer (Ua := Ua)
  have hD : ‖D‖ ≤ 2 / c * ε * n := by
    refine (D2 (ε * n) (by positivity) fun W hW => ?_).trans (le_of_eq (by field_simp))
    rw [hT, hUa W hW, zero_add]
    calc _ ≤ ε * ‖W‖ * ‖Ua‖ := hb _ _
      _ ≤ ε * ‖W‖ * n := by gcongr
      _ = _ := by ring
  have hUeq : ∀ W, ι W = 0 → a W (Ua + D) + b W (Ua + D) = 0 := fun W hW => by rw [← hT]; exact D1 W hW
  have uniq : ∀ U1 U2, ι U1 = ι U2 → (∀ W, ι W = 0 → a W U1 + b W U1 = 0) → (∀ W, ι W = 0 → a W U2 + b W U2 = 0) → U1 = U2 := fun U1 U2 h h1 h2 => by
    have h0 : ι (U1 - U2) = 0 := by rw [map_sub, h, sub_self]
    have h3 := coer _ h0
    have h4 : a (U1 - U2) (U1 - U2) + b (U1 - U2) (U1 - U2) = 0 := by
      rw [LinearMap.map_sub (a (U1 - U2)), LinearMap.map_sub (b (U1 - U2))]
      linear_combination h1 _ h0 - h2 _ h0
    rw [hT, h4, norm_zero] at h3
    have : ‖U1 - U2‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))))
  have hιU : ι (Ua + D) = 1 := by rw [map_add, hι, D0, add_zero]
  refine ⟨Ua + D, ⟨hιU, hUeq⟩, fun U' h1 h2 => uniq _ _ (by rw [h1, hιU]) h2 hUeq, by rw [add_sub_cancel_left]; exact hD, ?_, ⟨?_, ?_⟩⟩
  · have e : a Ua D = 0 := by rw [hsym, hUa D D0, map_zero]
    have e2 : a Ua (Ua + D) + b Ua (Ua + D) - a Ua Ua = b Ua (Ua + D) := by rw [map_add, e]; ring
    rw [e2]
    have h1 : ‖Ua + D‖ ≤ 2 * n := by
      refine (norm_add_le _ _).trans ?_
      have : 2 / c * ε * n ≤ 1 * n := by
        gcongr
        calc 2 / c * ε ≤ 2 / c * (c / 4) := by gcongr
          _ ≤ 1 := by field_simp; norm_num
      linarith
    calc _ ≤ ε * ‖Ua‖ * ‖Ua + D‖ := hb _ _
      _ ≤ ε * n * (2 * n) := by gcongr
      _ = _ := by ring
  · rintro ⟨V, hV, h⟩
    have h0 : ι V ≠ 0 := fun h0 => hV (uniq V 0 (by rw [h0, map_zero]) (fun W _ => h W) (fun W _ => by simp))
    have : (ι V)⁻¹ • V = Ua + D := uniq _ _ (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h0, hιU]) (fun W _ => by
      rw [map_smul, map_smul, ← smul_add, h, smul_zero]) hUeq
    rw [← this, map_smul, map_smul, ← smul_add, h, smul_zero]
  · intro h
    refine ⟨Ua + D, fun h0 => by rw [h0, map_zero] at hιU; exact zero_ne_one hιU, fun W => ?_⟩
    have h1 := hUeq (W - (ι W) • Ua) (by rw [map_sub, map_smul, hι, smul_eq_mul, mul_one, sub_self])
    simp only [map_sub, LinearMap.map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    linear_combination h1 + conj (ι W) * h

end

end Tearing
