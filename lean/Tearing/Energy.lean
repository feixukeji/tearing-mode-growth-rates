import Tearing.CFA
import Tearing.Curve

/-! # The energy identity for constant resistivity (Lemma 3.1) -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C)

/-- kinetic energy `K = |z|² ‖ξ‖_k² / k²` -/
def Kin (k : ℝ) (z : ℂ) (U : HH) : ℝ := ‖z‖ ^ 2 / k ^ 2 * nk2 k (HH.x U)

/-- `V ψ` -/
def Vψ (U : HH) : L2 := mulL P.V (H1.toL2 (HH.p1 U))

theorem mk_p1 (U : HH) : HH.p1 (HH.mk (HH.p1 U) 0) = HH.p1 U := rfl

/-- the pencil equation tested with the flux, and with the displacement -/
theorem Pc_tests {k η : ℝ} {z : ℂ} {U : HH} (h : ∀ W, ⟪W, PcOp P k η z U⟫ = 0) :
    (∀ χ : H1, ipk k (HH.p1 U) χ + z / η * ⟪H1.toL2 χ, wL P U⟫ = 0) ∧
    (Qr P k (HH.p1 U) : ℂ) + ⟪H1.toL2 (HH.p1 U), (z / η) • wL P U + Vψ P U⟫ = 0 ∧
    ⟪mulL P.F (H1.toL2 (HH.x U)), (z / η) • wL P U + Vψ P U⟫ = z ^ 2 / k ^ 2 * nk2 k (HH.x U) := by
  have t1 : ∀ χ : H1, Qs P k (HH.p1 U) χ + ⟪H1.toL2 χ, (z / η) • wL P U + Vψ P U⟫ = 0 := by
    intro χ
    have := h (HH.mk χ 0)
    rw [inner_PcOp] at this
    simp only [Pc, HH.p1_mk, HH.x_mk] at this
    have e1 : wv P χ ((0 : H10) : H1) = H1.toL2 χ := by simp [wv]
    rw [e1] at this
    have e2 : ipk k (HH.x U) ((0 : H10) : H1) = 0 := by simp [ipk]
    rw [e2, mul_zero, add_zero] at this
    exact this
  refine ⟨fun χ => ?_, ?_, ?_⟩
  · have := t1 χ
    rw [inner_add_right, inner_smul_right, Qs, Vψ] at this
    linear_combination this
  · have := t1 (HH.p1 U); rwa [Qs_self] at this
  · have := h (HH.mk 0 (HH.p2 U))
    rw [inner_PcOp] at this
    simp only [Pc, HH.p1_mk, HH.x_mk] at this
    have e1 : wv P 0 ((HH.p2 U : H10) : H1) = -mulL P.F (H1.toL2 (HH.x U)) := by simp [wv, HH.x_eq]
    have e2 : Qs P k (HH.p1 U) 0 = 0 := by simp [Qs, ipk]
    rw [e1, e2, inner_neg_left, ← HH.x_eq, ipk_self] at this
    unfold Vψ; rw [wL_apply]
    linear_combination -this

/-- **Lemma 3.1**, equation (3.1), with `η Lψ = -z w`. -/
theorem energy1 {k η : ℝ} (hη : 0 < η) {z : ℂ} {U : HH} (h : ∀ W, ⟪W, PcOp P k η z U⟫ = 0) :
    z.re * (Qr P k (HH.p1 U) + Kin k z U) + ‖z‖ ^ 2 / η * ‖wL P U‖ ^ 2 +
      (conj z * ⟪wL P U, Vψ P U⟫).re = 0 := by
  obtain ⟨-, h1, h2⟩ := Pc_tests P h
  set g := (z / η) • wL P U + Vψ P U with hg
  have e1 : ⟪wL P U, g⟫ = -(Qr P k (HH.p1 U) : ℂ) - z ^ 2 / k ^ 2 * nk2 k (HH.x U) := by
    have : wL P U = H1.toL2 (HH.p1 U) - mulL P.F (H1.toL2 (HH.x U)) := rfl
    rw [this, inner_sub_left, h2]; linear_combination h1
  have e2 : ⟪wL P U, g⟫ = z / η * (‖wL P U‖ ^ 2 : ℝ) + ⟪wL P U, Vψ P U⟫ := by
    rw [hg, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hz : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e3 : conj z * ⟪wL P U, Vψ P U⟫ + ((‖z‖ ^ 2 / η * ‖wL P U‖ ^ 2 : ℝ) : ℂ) +
      conj z * (Qr P k (HH.p1 U) : ℝ) + z * (Kin k z U : ℝ) = 0 := by
    unfold Kin; push_cast at e2 ⊢
    have hz' : conj z * z = (‖z‖ : ℂ) ^ 2 := by rw [hz]; push_cast; rfl
    linear_combination conj z * (e1 - e2) + (- ‖wL P U‖ ^ 2 / η - z * nk2 k (HH.x U) / k ^ 2 : ℂ) * hz'
  have e4 := congrArg Complex.re e3
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal, Complex.conj_re, Complex.zero_re] at e4
  linarith

/-- **Lemma 3.1**, equation (3.2) -/
theorem energy2 {k η : ℝ} (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) {U : HH}
    (h : ∀ W, ⟪W, PcOp P k η z U⟫ = 0) {θ : ℝ} (hθ : 0 < θ) :
    Qr P k (HH.p1 U) + Kin k z U + (1 - θ) * (‖z‖ ^ 2 / (z.re * η)) * ‖wL P U‖ ^ 2 ≤
      η / (4 * θ * z.re) * ‖Vψ P U‖ ^ 2 := by
  have h1 := energy1 P hη h
  have h2 : -(‖z‖ * (‖wL P U‖ * ‖Vψ P U‖)) ≤ (conj z * ⟪wL P U, Vψ P U⟫).re := by
    have : ‖conj z * ⟪wL P U, Vψ P U⟫‖ ≤ ‖z‖ * (‖wL P U‖ * ‖Vψ P U‖) := by
      rw [norm_mul, RCLike.norm_conj]; gcongr; exact norm_inner_le_norm _ _
    linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans this)]
  have h3 : ‖z‖ * (‖wL P U‖ * ‖Vψ P U‖) ≤ θ * (‖z‖ ^ 2 / η * ‖wL P U‖ ^ 2) + η / (4 * θ) * ‖Vψ P U‖ ^ 2 := by
    have : 0 ≤ (2 * θ * ‖z‖ * ‖wL P U‖ - η * ‖Vψ P U‖) ^ 2 / (4 * θ * η) := by positivity
    have e : (2 * θ * ‖z‖ * ‖wL P U‖ - η * ‖Vψ P U‖) ^ 2 / (4 * θ * η) =
      θ * (‖z‖ ^ 2 / η * ‖wL P U‖ ^ 2) + η / (4 * θ) * ‖Vψ P U‖ ^ 2 - ‖z‖ * (‖wL P U‖ * ‖Vψ P U‖) := by
      field_simp; ring
    linarith
  have h4 : z.re * (Qr P k (HH.p1 U) + Kin k z U + (1 - θ) * (‖z‖ ^ 2 / (z.re * η)) * ‖wL P U‖ ^ 2) ≤
      z.re * (η / (4 * θ * z.re) * ‖Vψ P U‖ ^ 2) := by
    calc _ = z.re * (Qr P k (HH.p1 U) + Kin k z U) + (1 - θ) * (‖z‖ ^ 2 / η * ‖wL P U‖ ^ 2) := by field_simp
      _ ≤ η / (4 * θ) * ‖Vψ P U‖ ^ 2 := by linarith
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left h4 hz

/-- **Lemma 3.1**, last part: no spectrum if `k² > max |V|`. -/
theorem stable_large_k {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re)
    (hV : ∃ v, v < k ^ 2 ∧ ∀ x, 0 ≤ x → |P.V x| ≤ v) : z ∈ (Gc P.F P.V k η).resolventSet := by
  obtain ⟨v, hv, hVv⟩ := hV
  have hv0 : 0 ≤ v := (abs_nonneg _).trans (hVv 0 le_rfl)
  rw [Gc_resolvent_iff P hk hη hz]
  intro U hU
  obtain ⟨h0, -, h2⟩ := Pc_tests P hU
  have h1 := energy1 P hη hU
  have hz0 : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  set n := ‖H1.toL2 (HH.p1 U)‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hw0 : 0 ≤ ‖wL P U‖ := norm_nonneg _
  have hVn : ‖Vψ P U‖ ≤ v * n := by
    unfold Vψ
    apply L2.norm_le_of_ae hv0
    filter_upwards [mulL_ae P.bddV (H1.toL2 (HH.p1 U)), ae_μp_pos] with x a hx
    rw [a, norm_mul, Complex.norm_real]
    gcongr; exact hVv x hx.le
  -- `‖Lψ‖ ≥ k²‖ψ‖`
  have hL : k ^ 2 * n ≤ ‖z‖ / η * ‖wL P U‖ := by
    have h3 := h0 (HH.p1 U)
    rw [ipk_self] at h3
    have h4 : nk2 k (HH.p1 U) ≤ ‖z‖ / η * (n * ‖wL P U‖) := by
      have h5 : ‖((nk2 k (HH.p1 U) : ℝ) : ℂ)‖ = ‖z / η * ⟪H1.toL2 (HH.p1 U), wL P U⟫‖ := by
        rw [eq_neg_of_add_eq_zero_left h3, norm_neg]
      rw [Complex.norm_real, Real.norm_of_nonneg (nk2_nonneg _ _), norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hη.le] at h5
      rw [h5]; gcongr; exact norm_inner_le_norm _ _
    have h6 : k ^ 2 * n ^ 2 ≤ nk2 k (HH.p1 U) := by unfold nk2; nlinarith [sq_nonneg ‖H1.d (HH.p1 U)‖]
    rcases hn0.eq_or_lt with h7 | h7
    · rw [← h7]; simp; positivity
    · exact le_of_mul_le_mul_right (by nlinarith : (k ^ 2 * n) * n ≤ (‖z‖ / η * ‖wL P U‖) * n) h7
  have hQ : (k ^ 2 - v) * n ^ 2 ≤ Qr P k (HH.p1 U) := by
    have h5 : |Vq P (HH.p1 U)| ≤ v * n ^ 2 := by
      have h7 : (Vq P (HH.p1 U) : ℂ) = ⟪H1.toL2 (HH.p1 U), Vψ P U⟫ := (inner_V_self P _).symm
      rw [← Real.norm_eq_abs, ← Complex.norm_real, h7]
      refine (norm_inner_le_norm _ _).trans ?_
      calc _ ≤ n * (v * n) := by gcongr
        _ = _ := by ring
    have h6 : Qr P k (HH.p1 U) = nk2 k (HH.p1 U) - Vq P (HH.p1 U) := rfl
    have h7 : k ^ 2 * n ^ 2 ≤ nk2 k (HH.p1 U) := by unfold nk2; nlinarith [sq_nonneg ‖H1.d (HH.p1 U)‖]
    rw [h6]; nlinarith [(abs_le.1 h5).2]
  have hK : 0 ≤ Kin k z U := by unfold Kin; have := nk2_nonneg k (HH.x U); positivity
  have hc : -(‖z‖ * ‖wL P U‖ * (v * n)) ≤ (conj z * ⟪wL P U, Vψ P U⟫).re := by
    have : ‖conj z * ⟪wL P U, Vψ P U⟫‖ ≤ ‖z‖ * ‖wL P U‖ * (v * n) := by
      rw [norm_mul, RCLike.norm_conj, mul_assoc]; gcongr; exact (norm_inner_le_norm _ _).trans (by gcongr)
    linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans this)]
  have hd : ‖z‖ * ‖wL P U‖ * (v * n) ≤ ‖z‖ ^ 2 / η * ‖wL P U‖ ^ 2 := by
    have : v * n ≤ ‖z‖ / η * ‖wL P U‖ := le_trans (by gcongr) hL
    calc _ ≤ ‖z‖ * ‖wL P U‖ * (‖z‖ / η * ‖wL P U‖) := by gcongr
      _ = _ := by ring
  have hQn : 0 ≤ (k ^ 2 - v) * n ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hs : z.re * (Qr P k (HH.p1 U) + Kin k z U) ≤ 0 := by linarith
  have hs2 : Qr P k (HH.p1 U) + Kin k z U ≤ 0 := by
    by_contra hcon; push Not at hcon; have := mul_pos hz hcon; linarith
  have f1 : n = 0 := by
    have : (k ^ 2 - v) * n ^ 2 ≤ 0 := by linarith
    have h8 : n ^ 2 ≤ 0 := by
      by_contra hcon; push Not at hcon; have := mul_pos (by linarith : 0 < k ^ 2 - v) hcon; linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h8 (sq_nonneg _))
  have f2 : Kin k z U = 0 := le_antisymm (by linarith) hK
  refine HH.ext' ?_ ?_
  · rw [map_zero]; exact H1.toL2_injective (by rw [map_zero]; exact norm_eq_zero.1 f1)
  · rw [map_zero]
    have h9 : nk2 k (HH.x U) = 0 := by
      unfold Kin at f2
      exact (mul_eq_zero.1 f2).resolve_left (by positivity)
    have h10 := nk2_ge (k := k) (HH.x U)
    rw [h9] at h10
    have h11 : 0 < min 1 (k ^ 2) := lt_min one_pos (by positivity)
    have h12 : ‖HH.x U‖ ^ 2 ≤ 0 := by
      by_contra hcon; push Not at hcon; have := mul_pos h11 hcon; linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h12 (sq_nonneg _)))

end

end Tearing
