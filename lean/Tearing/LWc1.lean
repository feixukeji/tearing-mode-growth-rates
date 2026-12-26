import Tearing.FO

/-! # First-order system for the constant-resistivity problem -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- solutions of the pencil equation with right side `w_*^* h` satisfy the first-order system in the variables `ψ, ψ₁ = ψ'`,
`g = (z²/k²)ξ + Fψ`, `p = g' - 2F'ψ` -/
theorem lw_sys (P : Prof c C) {k η : ℝ} {z : ℂ} {U : HH} {h : L2}
    (H : ∀ W, ⟪W, PcOp P k η z U⟫ = ⟪wL P W, h⟫) :
    ∃ ψ1 g p : H1, H1.f ψ1 0 = 0 ∧ H1.f g 0 = 0 ∧
      (∀ᵐ x ∂μp, H1.d (HH.p1 U) x = H1.f ψ1 x) ∧
      (∀ᵐ x ∂μp, H1.d ψ1 x = k ^ 2 * H1.f (HH.p1 U) x + z / η * (H1.f (HH.p1 U) x - P.F x * H1.f (HH.x U) x) - h x) ∧
      (∀ x, 0 ≤ x → H1.f g x = z ^ 2 / k ^ 2 * H1.f (HH.x U) x + P.F x * H1.f (HH.p1 U) x) ∧
      (∀ᵐ x ∂μp, H1.d g x = H1.f p x + 2 * P.F1 x * H1.f (HH.p1 U) x) ∧ (∀ᵐ x ∂μp, H1.d p x = k ^ 2 * H1.f g x) := by
  set ψ := HH.p1 U with hψ
  set ξ := HH.x U with hξ
  set κ : ℂ := z ^ 2 / k ^ 2 with hκ
  -- flux equation
  have F1 : ∀ χ : H1, ⟪H1.d χ, H1.d ψ⟫ = ⟪H1.toL2 χ, -((k:ℂ) ^ 2 • H1.toL2 ψ + (z / η) • wv P ψ ξ - h)⟫ := by
    intro χ
    have h1 := H (HH.mk χ 0)
    rw [inner_PcOp, Pc, HH.p1_mk, HH.x_mk, wL_apply, HH.p1_mk, HH.x_mk, Qs, ipk, ipk] at h1
    have e1 : wv P χ ((0 : H10) : H1) = H1.toL2 χ := by unfold wv; simp
    rw [e1] at h1
    simp only [Submodule.coe_zero, map_zero, inner_zero_left, mul_zero, add_zero, inner_add_right] at h1
    rw [inner_neg_right, inner_sub_right, inner_add_right, inner_smul_right]
    linear_combination h1
  obtain ⟨ψ1, a1, a2⟩ := regularity (u := ψ) (fun v => F1 v)
  have a3 : H1.f ψ1 0 = 0 := regularity_neumann a1 (fun v => by rw [F1 v, a2, neg_neg])
  rw [neg_neg] at a2
  -- momentum equation
  have F2 : ∀ ζ : H10, ⟪H1.d (ζ : H1), H1.d (κ • ξ)⟫ =
      ⟪H1.toL2 (ζ : H1), -((k:ℂ) ^ 2 • κ • H1.toL2 ξ - mulL P.F (H1.d ψ1 - (k:ℂ) ^ 2 • H1.toL2 ψ + mulL P.V (H1.toL2 ψ)))⟫ := by
    intro ζ
    have h1 := H (HH.mk 0 ζ)
    rw [inner_PcOp, Pc, HH.p1_mk, HH.x_mk, wL_apply, HH.p1_mk, HH.x_mk, Qs, ipk, ipk] at h1
    have e1 : wv P 0 (ζ : H1) = -mulL P.F (H1.toL2 (ζ : H1)) := by unfold wv; simp
    rw [e1] at h1
    have e2 : H1.d ψ1 - (k:ℂ) ^ 2 • H1.toL2 ψ + mulL P.V (H1.toL2 ψ) = ((z / η) • wv P ψ ξ + mulL P.V (H1.toL2 ψ)) - h := by
      rw [a2]; abel
    rw [e2, map_smul, inner_smul_right, inner_neg_right, inner_sub_right, inner_smul_right, inner_smul_right, ← mulL_symm P.bddF, inner_sub_right]
    simp only [map_zero, inner_zero_left, inner_neg_left, mul_zero, add_zero, sub_zero, zero_add] at h1
    linear_combination h1
  obtain ⟨q, b1, b2⟩ := regularity (u := κ • ξ) F2
  rw [neg_neg] at b2
  refine ⟨ψ1, κ • ξ + mulH P.C1F ψ, q + mulH P.C1F ψ1 - mulH P.C1F1 ψ, a3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [H1.f_add, H1.f_smul, mulH_f _ _ le_rfl, P.F0, show H1.f ξ 0 = 0 from (HH.p2 U).2]; simp
  · rw [← a1]; exact H1.ae_eq ψ1
  · rw [a2]
    filter_upwards [Lp.coeFn_sub ((k:ℂ) ^ 2 • H1.toL2 ψ + (z / η) • wv P ψ ξ) h, Lp.coeFn_add ((k:ℂ) ^ 2 • H1.toL2 ψ) ((z / η) • wv P ψ ξ),
      Lp.coeFn_smul ((k:ℂ) ^ 2) (H1.toL2 ψ), Lp.coeFn_smul (z / η) (wv P ψ ξ), wL_ae P U, H1.ae_eq ψ] with x h1 h2 h3 h4 h5 h6
    rw [wL_apply] at h5
    rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6]; rfl
  · intro x hx
    rw [H1.f_add, H1.f_smul, mulH_f _ _ hx]
  · have e1 : H1.d (κ • ξ + mulH P.C1F ψ) = H1.d (κ • ξ) + H1.d (mulH P.C1F ψ) := map_add _ _ _
    rw [e1, ← b1]
    filter_upwards [Lp.coeFn_add (H1.toL2 q) (H1.d (mulH P.C1F ψ)), H1.ae_eq q, mulH_d P.C1F ψ, ae_μp_pos,
      (a1 ▸ H1.ae_eq ψ1 : (H1.d ψ : ℝ → ℂ) =ᵐ[μp] H1.f ψ1)] with x h1 h2 h3 hx h4
    rw [h1, Pi.add_apply, h2, h3, H1.f_sub, H1.f_add, mulH_f _ _ hx.le, mulH_f _ _ hx.le, h4]; ring
  · have e1 : H1.d (q + mulH P.C1F ψ1 - mulH P.C1F1 ψ) = H1.d q + H1.d (mulH P.C1F ψ1) - H1.d (mulH P.C1F1 ψ) := by
      rw [map_sub, map_add]
    rw [e1, b2]
    set R := H1.d ψ1 - (k:ℂ) ^ 2 • H1.toL2 ψ + mulL P.V (H1.toL2 ψ)
    filter_upwards [Lp.coeFn_sub ((k:ℂ) ^ 2 • κ • H1.toL2 ξ - mulL P.F R + H1.d (mulH P.C1F ψ1)) (H1.d (mulH P.C1F1 ψ)),
      Lp.coeFn_add ((k:ℂ) ^ 2 • κ • H1.toL2 ξ - mulL P.F R) (H1.d (mulH P.C1F ψ1)),
      Lp.coeFn_sub ((k:ℂ) ^ 2 • κ • H1.toL2 ξ) (mulL P.F R), Lp.coeFn_smul ((k:ℂ) ^ 2) (κ • H1.toL2 ξ), Lp.coeFn_smul κ (H1.toL2 ξ),
      mulL_ae P.bddF R, Lp.coeFn_add (H1.d ψ1 - (k:ℂ) ^ 2 • H1.toL2 ψ) (mulL P.V (H1.toL2 ψ)), Lp.coeFn_sub (H1.d ψ1) ((k:ℂ) ^ 2 • H1.toL2 ψ),
      Lp.coeFn_smul ((k:ℂ) ^ 2) (H1.toL2 ψ), mulL_ae P.bddV (H1.toL2 ψ), H1.ae_eq ψ, H1.ae_eq ξ, mulH_d P.C1F ψ1, mulH_d P.C1F1 ψ, ae_μp_pos,
      (a1 ▸ H1.ae_eq ψ1 : (H1.d ψ : ℝ → ℂ) =ᵐ[μp] H1.f ψ1)] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hx h15
    rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, Pi.sub_apply, h4, Pi.smul_apply, h5, Pi.smul_apply, h6, h7, Pi.add_apply, h8, Pi.sub_apply,
      h9, Pi.smul_apply, h10, h11, h12, h13, h14, h15, H1.f_add, H1.f_smul, mulH_f _ _ hx.le]
    simp only [smul_eq_mul]; push_cast; ring

end

end Tearing
