import Tearing.EnC3

/-! # Eigenvectors: physical norm and energy -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- elements of the graph of `G^c` through `L_N⁻¹` -/
theorem GcG_inv (P : Prof c C) {k η : ℝ} (hk : 0 < k) {y : H1} {φ : H10} {v : H1 × H10} (h : ((y, φ), v) ∈ GcG P.F P.V k η) :
    ∃ w : H1, y = LN k w ∧ v = (-((η:ℂ) • w) + AO k P.F P.F1 φ, BO k P.F P.F1 y) := by
  obtain ⟨y1, y2, h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h4 h5
  have hy : y = LN k ((k:ℂ) ^ 2 • y - y2) := by
    apply (LapOp_bij hk).1
    apply ext_inner_left ℂ; intro v
    rw [inner_LapOp, inner_LapOp, ipk_LN hk]
    have := H1.ibp_inner y1 v
    rw [h3, mul_zero, neg_zero, h1, ← h2] at this
    unfold ipk; rw [map_sub, map_smul, inner_sub_right, inner_smul_right]; linear_combination this
  refine ⟨_, hy, Prod.ext (H1.toL2_injective ?_) ?_⟩
  · rw [h4]
    simp only [AO, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_neg, map_smul, map_sub]
    rw [mH_eq P.C1F, mulH_toL2, neg_smul]; rfl
  · rw [h5]; simp only; rw [h2]; exact (BO_eq P hk h1).symm

end

end Tearing
