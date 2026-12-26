import Tearing.EnC1
import Tearing.OpT

/-! # The energy estimate (Lemma 8.1) in the original flux variable -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- the energy form -/
def NB (P : Prof c C) (k a C1 : ℝ) (y : H1) (z : H10) (y' : H1) (z' : H10) : ℂ :=
  Qs P k y y' + ipk k (z : H1) z' + ((C1 / k : ℝ) : ℂ) * (mnL a (H1.toL2 y) * conj (mnL a (H1.toL2 y')))

/-- the energy `N²` -/
def NN (P : Prof c C) (k a C1 : ℝ) (y : H1) (z : H10) : ℝ := XC P k a C1 y + nk2 k (z : H1)

theorem NB_self (P : Prof c C) (k a C1 : ℝ) (y : H1) (z : H10) : NB P k a C1 y z y z = (NN P k a C1 y z : ℂ) := by
  unfold NB NN XC
  rw [Qs_self, ipk_self, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **Lemma 8.1**, autonomous part: `Re ⟨G^c U, U⟩_N ≤ K k² N²` for `η ≤ C₂ k⁴` -/
theorem NB_diss (hc : 0 < c) (hC : 1 ≤ C) {kb t0 C1 K C2 : ℝ} (hkb : 0 < kb) (ht0 : 0 < t0) (hC1 : 0 < C1) (hK : 1 ≤ K) (hC2 : 0 < C2)
    (hco : ∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ kb → ∀ ψ : H1,
      0 ≤ XC P k (t0 * k) C1 ψ ∧ ‖mnL (t0 * k) (H1.toL2 ψ)‖ ≤ K * √(k * XC P k (t0 * k) C1 ψ) ∧
      (∀ x, 0 ≤ x → ‖H1.f ψ x‖ ≤ K * √(XC P k (t0 * k) C1 ψ / k) * (1 + √x)) ∧
      ‖mulL P.V (H1.toL2 ψ)‖ ≤ K * √(XC P k (t0 * k) C1 ψ / k) ∧ nk2 k ψ ≤ K / k * XC P k (t0 * k) C1 ψ) :
    ∃ K', 0 < K' ∧ ∀ (P : Prof c C) (k η : ℝ), 0 < k → k ≤ kb → 0 < η → η ≤ C2 * k ^ 4 → ∀ (w : H1) (z : H10),
      (NB P k (t0 * k) C1 (-((η:ℂ) • w) + AO k P.F P.F1 z) (BO k P.F P.F1 (LN k w)) (LN k w) z).re ≤ K' * k ^ 2 * NN P k (t0 * k) C1 (LN k w) z := by
  have hC0 : 0 < C := by linarith
  refine ⟨K ^ 2 * C2 * kb + C1 ^ 2 * K ^ 2 / t0 * C2 + C1 * C * K * (t0 * √t0), by positivity, fun P k η hk hkb' hη hηk w z => ?_⟩
  set a := t0 * k with ha
  have ha0 : 0 < a := by positivity
  set y := LN k w with hy
  obtain ⟨x0, x1, -, x3, -⟩ := hco P k hk hkb' y
  set X := XC P k a C1 y with hX
  set l := H1.toL2 w with hl
  set Z := nk2 k (z : H1) with hZ
  have hZ0 : 0 ≤ Z := nk2_nonneg _ _
  obtain ⟨y1, y2, r1, r2, r3, r4⟩ := LN_strong hk w
  rw [← hy] at r1 r4
  -- `Q(y,χ) = ⟨χ, l - V y⟩`
  have q1 : ∀ χ : H1, Qs P k y χ = ⟪H1.toL2 χ, l - mulL P.V (H1.toL2 y)⟫ := fun χ => by
    unfold Qs; rw [hy, ipk_LN hk, ← hy, inner_sub_right]
  set M := l - mulL P.V (H1.toL2 y) with hM
  -- the velocity equation
  have q2 : ipk k (BO k P.F P.F1 y : H1) z = -(k:ℂ) * ⟪mulL P.F (H1.toL2 (z:H1)), M⟫ := by
    rw [BO_eq P hk r1]
    have e1 : ipk k ((-(k:ℂ) • LDinv k (mulL P.F ((k:ℂ) ^ 2 • H1.toL2 y - H1.d y1 - mulL P.V (H1.toL2 y))) : H10) : H1) z = -(k:ℂ) * ipk k (LDinv k (mulL P.F ((k:ℂ) ^ 2 • H1.toL2 y - H1.d y1 - mulL P.V (H1.toL2 y))) : H1) z := by
      simp only [ipk, Submodule.coe_smul, map_smul, inner_smul_right]; ring
    rw [e1, ipk_LDinv hk, ← mulL_symm P.bddF]
    congr 3
    rw [hl]; conv_rhs => rw [r4, map_sub, map_smul, r2]
  set W := -((η:ℂ) • w) + AO k P.F P.F1 z with hW
  have hWL : H1.toL2 W = -((η:ℂ) • l) + (k:ℂ) • mulL P.F (H1.toL2 (z:H1)) := by
    rw [hW]; simp only [AO, map_add, map_neg, map_smul, smul_apply, ContinuousLinearMap.comp_apply]
    rw [mH_eq P.C1F, mulH_toL2]; rfl
  have q3 : (Qs P k W y + ipk k (BO k P.F P.F1 y : H1) z).re = -(η * ‖l‖ ^ 2) + η * (⟪mulL P.V (H1.toL2 y), l⟫).re := by
    rw [← Qs_conj, q1, hWL, q2, ← inner_conj_symm (mulL P.F (H1.toL2 (z:H1))) M, inner_conj_symm, inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right]
    have e1 : ⟪M, l⟫ = ((‖l‖ ^ 2 : ℝ) : ℂ) - ⟪mulL P.V (H1.toL2 y), l⟫ := by
      rw [hM, inner_sub_left, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [e1]
    simp only [Complex.add_re, Complex.neg_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.conj_re, Complex.ofReal_re, neg_mul]; ring
  -- the mean
  have q4 : mnL a (H1.toL2 W) = -((η:ℂ) * mnL a l) + (k:ℂ) * mnL a (H1.toL2 (mulH P.C1F (z:H1))) := by
    rw [hWL, mulH_toL2, map_add, map_neg, map_smul, map_smul]; rfl
  have hsa : 0 < √a := Real.sqrt_pos.2 ha0
  have m1 : ‖mnL a (H1.toL2 (mulH P.C1F (z:H1)))‖ ≤ C * (a * √a) * √Z := by
    have := mnL_pt ha0 (mulH P.C1F (z:H1)) 0 (G := C * (a * √a) * √Z) fun x hx hxa => by
      rw [sub_zero, mulH_f _ _ hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.F_nonneg hx)]
      calc _ ≤ (C * a) * (√a * √Z) := by
            gcongr
            · exact (P.F_le_mul hx).trans (by gcongr)
            · exact (H10_le_sqrt k z hx).trans (by unfold nk; gcongr)
        _ = _ := by ring
    rwa [sub_zero] at this
  have m2 : ‖mnL a (H1.toL2 W)‖ ≤ η * ((√a)⁻¹ * ‖l‖) + k * (C * (a * √a) * √Z) := by
    rw [q4]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hη.le, Real.norm_of_nonneg hk.le]
    gcongr; exact mnL_le ha0 l
  have hsX : 0 ≤ √X := Real.sqrt_nonneg _
  have hsX2 : √X ^ 2 = X := Real.sq_sqrt x0
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hsk2 : √k ^ 2 = k := Real.sq_sqrt hk.le
  have hst : 0 < √t0 := Real.sqrt_pos.2 ht0
  have hst2 : √t0 ^ 2 = t0 := Real.sq_sqrt ht0.le
  have hsZ : 0 ≤ √Z := Real.sqrt_nonneg _
  have hsZ2 : √Z ^ 2 = Z := Real.sq_sqrt hZ0
  have ea : √a = √t0 * √k := Real.sqrt_mul ht0.le _
  rw [Real.sqrt_mul hk.le] at x1
  rw [Real.sqrt_div x0] at x3
  -- assembling
  have t1 : (⟪mulL P.V (H1.toL2 y), l⟫).re ≤ K * (√X / √k) * ‖l‖ :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by gcongr))
  have t2 : (((C1 / k : ℝ) : ℂ) * (mnL a (H1.toL2 W) * conj (mnL a (H1.toL2 y)))).re ≤ C1 / k * ((η * ((√a)⁻¹ * ‖l‖) + k * (C * (a * √a) * √Z)) * (K * (√k * √X))) := by
    rw [Complex.re_ofReal_mul]
    gcongr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]; gcongr
  unfold NB
  rw [Complex.add_re, q3]
  have u1 : η * (K * (√X / √k) * ‖l‖) ≤ η * ‖l‖ ^ 2 / 4 + K ^ 2 * C2 * kb * k ^ 2 * X := by
    have e1 : η * (K * (√X / √k) * ‖l‖) ≤ η * ‖l‖ ^ 2 / 4 + η * (K * (√X / √k)) ^ 2 := by nlinarith [mul_nonneg hη.le (sq_nonneg (‖l‖ / 2 - K * (√X / √k)))]
    have e2 : η * (K * (√X / √k)) ^ 2 ≤ K ^ 2 * C2 * kb * k ^ 2 * X := by
      calc _ = η * K ^ 2 * X / k := by rw [mul_pow, div_pow, hsX2, hsk2]; ring
        _ ≤ (C2 * k ^ 4) * K ^ 2 * X / k := by gcongr
        _ = K ^ 2 * C2 * k * k ^ 2 * X := by field_simp
        _ ≤ _ := by gcongr
    linarith
  have u2 : C1 / k * (η * ((√a)⁻¹ * ‖l‖) * (K * (√k * √X))) ≤ η * ‖l‖ ^ 2 / 4 + C1 ^ 2 * K ^ 2 / t0 * C2 * k ^ 2 * X := by
    have e0 : C1 / k * (η * ((√a)⁻¹ * ‖l‖) * (K * (√k * √X))) = η * (‖l‖ * (C1 * K * √X / (k * √t0))) := by rw [ea]; field_simp
    have e1 : η * (‖l‖ * (C1 * K * √X / (k * √t0))) ≤ η * ‖l‖ ^ 2 / 4 + η * (C1 * K * √X / (k * √t0)) ^ 2 := by nlinarith [mul_nonneg hη.le (sq_nonneg (‖l‖ / 2 - C1 * K * √X / (k * √t0)))]
    have e2 : η * (C1 * K * √X / (k * √t0)) ^ 2 ≤ C1 ^ 2 * K ^ 2 / t0 * C2 * k ^ 2 * X := by
      calc _ = η * (C1 ^ 2 * K ^ 2 / t0 * X / k ^ 2) := by rw [div_pow, mul_pow, mul_pow, mul_pow, hsX2, hst2]; field_simp
        _ ≤ (C2 * k ^ 4) * (C1 ^ 2 * K ^ 2 / t0 * X / k ^ 2) := by gcongr
        _ = _ := by field_simp
    rw [e0]; linarith
  have u3 : C1 / k * (k * (C * (a * √a) * √Z) * (K * (√k * √X))) ≤ C1 * C * K * (t0 * √t0) * k ^ 2 * (X + Z) := by
    calc _ = C1 * C * K * (t0 * √t0) * k * (√k ^ 2) * (√X * √Z) := by rw [ea, ha]; field_simp
      _ = C1 * C * K * (t0 * √t0) * k ^ 2 * (√X * √Z) := by rw [hsk2]; ring
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg (√X - √Z)]
  have u4 : 0 ≤ η * ‖l‖ ^ 2 := by positivity
  have hNN : NN P k a C1 y z = X + Z := rfl
  have u5 := mul_le_mul_of_nonneg_left t1 hη.le
  have u6 : C1 / k * ((η * ((√a)⁻¹ * ‖l‖) + k * (C * (a * √a) * √Z)) * (K * (√k * √X))) = C1 / k * (η * ((√a)⁻¹ * ‖l‖) * (K * (√k * √X))) + C1 / k * (k * (C * (a * √a) * √Z) * (K * (√k * √X))) := by ring
  rw [u6] at t2
  have u7 : 0 ≤ (K ^ 2 * C2 * kb * k ^ 2 + C1 ^ 2 * K ^ 2 / t0 * C2 * k ^ 2) * Z := by positivity
  rw [hNN]; linarith

end

end Tearing
