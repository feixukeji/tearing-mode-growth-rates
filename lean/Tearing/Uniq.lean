import Tearing.Loc
import Tearing.ThmDbc2

/-! # Uniqueness and simplicity of the eigenvalue near `γ_F` (constant resistivity) -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- divided difference of the pencil in `z` -/
def Rb (P : Prof c C) (k η : ℝ) (m : ℂ) (U W : HH) : ℂ :=
  1 / η * ⟪wL P W, wL P U⟫ + m / k ^ 2 * ipk k (HH.x U) (HH.x W)

theorem Pc_diff (P : Prof c C) (k η : ℝ) (z1 z2 : ℂ) (U W : HH) :
    ⟪W, PcOp P k η z1 U⟫ - ⟪W, PcOp P k η z2 U⟫ = (z1 - z2) * Rb P k η (z1 + z2) U W := by
  rw [inner_PcOp, inner_PcOp, Pc, Pc, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    ← wL_apply, ← wL_apply, Rb]
  ring

theorem ipk_le (k : ℝ) (u v : H1) : ‖ipk k u v‖ ≤ nk k u * nk k v := by
  unfold ipk
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (H1.d v) (H1.d u)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (H1.toL2 v) (H1.toL2 u)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set a := ‖H1.toL2 u‖; set b := ‖H1.d u‖; set a' := ‖H1.toL2 v‖; set b' := ‖H1.d v‖
  have e1 : nk k u * nk k v = √((b ^ 2 + k ^ 2 * a ^ 2) * (b' ^ 2 + k ^ 2 * a' ^ 2)) := by
    unfold nk nk2; rw [Real.sqrt_mul (by positivity)]
  have h3 : b' * b + k ^ 2 * (a' * a) ≤ nk k u * nk k v := by
    rw [e1]
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg (b * a' - b' * a))]
  refine le_trans ?_ h3
  gcongr

theorem Rb_le (P : Prof c C) {k η s : ℝ} (hk : 0 < k) (hη : 0 < η) (hs : 0 < s) {m : ℂ} (hm : ‖m‖ ≤ 3 * s) (U W : HH) :
    ‖Rb P k η m U W‖ ≤ 4 / s * (√(RR P k (s / η) (s ^ 2 / k ^ 2) U) * √(RR P k (s / η) (s ^ 2 / k ^ 2) W)) := by
  have hσ : 0 < s / η := by positivity
  have hκ : 0 < s ^ 2 / k ^ 2 := by positivity
  have hw := fun U => w_le_RR P hk hσ hκ.le U
  have hx : ∀ U : HH, s / k * nk k (HH.x U) ≤ √(RR P k (s / η) (s ^ 2 / k ^ 2) U) := by
    intro U
    have h1 := N0_x (P := P) hk hκ.le U
    rw [Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs.le, Real.sqrt_sq hk.le] at h1
    exact h1.trans (Real.le_sqrt_of_sq_le (RR_parts P hk hσ.le hκ.le U).2.2.2)
  set qU := √(RR P k (s / η) (s ^ 2 / k ^ 2) U)
  set qW := √(RR P k (s / η) (s ^ 2 / k ^ 2) W)
  have hqU : 0 ≤ qU := Real.sqrt_nonneg _
  have hqW : 0 ≤ qW := Real.sqrt_nonneg _
  have hss : (√(s / η))⁻¹ * (√(s / η))⁻¹ = η / s := by
    rw [← mul_inv, Real.mul_self_sqrt hσ.le, inv_div]
  unfold Rb
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_div, norm_div, norm_one, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hη.le, Real.norm_of_nonneg hk.le]
  have hn1 := nk_nonneg k (HH.x U)
  have hn2 := nk_nonneg k (HH.x W)
  calc _ ≤ 1 / η * (((√(s / η))⁻¹ * qW) * ((√(s / η))⁻¹ * qU)) + 3 * s / k ^ 2 * (nk k (HH.x U) * nk k (HH.x W)) := by
        gcongr
        · exact (norm_inner_le_norm _ _).trans (mul_le_mul (hw W) (hw U) (norm_nonneg _) (by positivity))
        · exact ipk_le _ _ _
    _ = 1 / η * (((√(s / η))⁻¹ * (√(s / η))⁻¹) * (qU * qW)) + 3 / s * ((s / k * nk k (HH.x U)) * (s / k * nk k (HH.x W))) := by
        field_simp
    _ ≤ 1 / η * (η / s * (qU * qW)) + 3 / s * (qU * qW) := by
        rw [hss]
        have := hx U; have := hx W
        gcongr
    _ = _ := by field_simp; ring

theorem RR_smul_zero (P : Prof c C) (k σ κ : ℝ) (U V : HH) :
    RR P k σ κ (U + V) + RR P k σ κ (U - V) = 2 * RR P k σ κ U + 2 * RR P k σ κ V := by
  have pQ : ∀ u v : H1, Qr P k (u + v) + Qr P k (u - v) = 2 * Qr P k u + 2 * Qr P k v := by
    intro u v
    have h : ((Qr P k (u + v) + Qr P k (u - v) : ℝ) : ℂ) = ((2 * Qr P k u + 2 * Qr P k v : ℝ) : ℂ) := by
      push_cast
      rw [← Qs_self, ← Qs_self, ← Qs_self, ← Qs_self, sub_eq_add_neg, ← neg_one_smul ℂ v]
      simp only [Qs_add_left, Qs_add_right, Qs_smul_left, Qs_smul_right]; simp; ring
    exact_mod_cast h
  have pn : ∀ u v : H1, nk2 k (u + v) + nk2 k (u - v) = 2 * nk2 k u + 2 * nk2 k v := by
    intro u v
    have h : ((nk2 k (u + v) + nk2 k (u - v) : ℝ) : ℂ) = ((2 * nk2 k u + 2 * nk2 k v : ℝ) : ℂ) := by
      push_cast
      rw [← ipk_self, ← ipk_self, ← ipk_self, ← ipk_self, sub_eq_add_neg, ← neg_one_smul ℂ v]
      simp only [ipk_add_left, ipk_add_right, ipk_smul_left, ipk_smul_right]; simp; ring
    exact_mod_cast h
  have pw : ‖wL P U + wL P V‖ ^ 2 + ‖wL P U - wL P V‖ ^ 2 = 2 * ‖wL P U‖ ^ 2 + 2 * ‖wL P V‖ ^ 2 := by
    have := parallelogram_law_with_norm ℂ (wL P U) (wL P V); nlinarith
  have e1 : HH.p1 (U + V) - HH.p0 (U + V) • P.e k = (HH.p1 U - HH.p0 U • P.e k) + (HH.p1 V - HH.p0 V • P.e k) := by
    rw [map_add, map_add, add_smul]; abel
  have e2 : HH.p1 (U - V) - HH.p0 (U - V) • P.e k = (HH.p1 U - HH.p0 U • P.e k) - (HH.p1 V - HH.p0 V • P.e k) := by
    rw [map_sub, map_sub, sub_smul]; abel
  have q1 := pQ (HH.p1 U - HH.p0 U • P.e k) (HH.p1 V - HH.p0 V • P.e k)
  have q2 := pn (HH.x U) (HH.x V)
  unfold RR
  rw [e1, e2, map_add, map_sub, map_add, map_sub]
  linear_combination q1 + σ * pw + κ * q2

theorem RR_J (P : Prof c C) {k σ κ : ℝ} (hk : 0 < k) (U : HH) : RR P k σ κ (HH.J U) = RR P k σ κ U := by
  have h1 := Em_RR (σ := σ) (κ := κ) P hk U
  have h2 := Em_RR (σ := σ) (κ := κ) P hk (HH.J U)
  have h3 : ‖wL P (HH.J U)‖ = ‖wL P U‖ := by
    have := inner_conj_ae (wL_J P U) (wL_J P U)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have h4 : (‖wL P (HH.J U)‖ : ℝ) ^ 2 = ‖wL P U‖ ^ 2 := by
      have h5 : ((‖wL P (HH.J U)‖ ^ 2 : ℝ) : ℂ) = ((‖wL P U‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; rw [show ((‖wL P (HH.J U)‖ : ℂ)) ^ 2 = conj ((‖wL P U‖ : ℂ) ^ 2) from this]; simp
      exact_mod_cast h5
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h4
  have h4 : nk2 k (HH.x (HH.J U)) = nk2 k (HH.x U) := by
    have := ipk_JJ k (HH.x U) (HH.x U)
    rw [ipk_self, ipk_self, Complex.conj_ofReal] at this
    exact Complex.ofReal_injective this
  have h5 : Qr P k (HH.p1 (HH.J U)) = Qr P k (HH.p1 U) := by
    have e : Qs P k (H1.J (HH.p1 U)) (H1.J (HH.p1 U)) = conj (Qs P k (HH.p1 U) (HH.p1 U)) := by
      rw [Qs_J, H1.J_J]
    rw [Qs_self, Qs_self, Complex.conj_ofReal] at e
    exact Complex.ofReal_injective e
  have h6 : ‖HH.p0 (HH.J U)‖ = ‖HH.p0 U‖ := by rw [HH.p0_J, RCLike.norm_conj]
  rw [wq_const] at h1 h2
  rw [h3, h4, h5, h6] at h2
  linarith

/-- antisymmetric part of the pencil as a bilinear form -/
theorem Pc_antisymm (P : Prof c C) (k η : ℝ) (z : ℂ) (U W : HH) :
    ⟪HH.J W, PcOp P k η z U⟫ - ⟪HH.J U, PcOp P k η z W⟫ =
      ⟪wL P (HH.J W), Vψ P U⟫ - ⟪wL P (HH.J U), Vψ P W⟫ := by
  have s1 : Qs P k (HH.p1 U) (H1.J (HH.p1 W)) = Qs P k (HH.p1 W) (H1.J (HH.p1 U)) := by
    have := Qs_J P k (HH.p1 U) (H1.J (HH.p1 W))
    rw [H1.J_J] at this
    have h2 := Qs_J P k (HH.p1 W) (HH.p1 U)
    rw [← Qs_conj P k (H1.J (HH.p1 W)) (HH.p1 U), h2, Complex.conj_conj]
  have s2 : ipk k (HH.x U) (H1.J (HH.x W)) = ipk k (HH.x W) (H1.J (HH.x U)) := by
    have := ipk_JJ k (HH.x W) (H1.J (HH.x U))
    rw [H1.J_J] at this
    rw [← ipk_conj, this, Complex.conj_conj]
  have s3 : ⟪wL P (HH.J W), wL P U⟫ = ⟪wL P (HH.J U), wL P W⟫ := by
    have h1 := wL_J P W; have h2 := wL_J P U
    rw [L2.inner_eq, L2.inner_eq]
    apply integral_congr_ae
    filter_upwards [h1, h2] with x a b
    rw [a, b]; simp; ring
  rw [inner_PcOp, inner_PcOp]
  simp only [Pc, HH.p1_J, HH.x_J, ← HH.p1_J, ← HH.x_J, ← wL_apply, inner_add_right, inner_smul_right]
  rw [HH.p1_J, HH.p1_J, HH.x_J, HH.x_J, s1, s2, s3]
  unfold Vψ; ring

end

end Tearing
