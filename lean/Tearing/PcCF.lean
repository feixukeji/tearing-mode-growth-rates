import Tearing.ThmDb

/-! # Constant resistivity in the constant-flux regime -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- `‖V e_k‖ ≤ K E` and `‖V χ‖ ≤ K k^{-1/2} Q(χ)^{1/2}` for `χ(0)=0` -/
theorem V_bounds (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) : ∃ K, 0 < K ∧
    ∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ kb →
      (∀ E, EB P k E → ‖mulL P.V (H1.toL2 (P.e k))‖ ≤ K * E) ∧
      ∀ χ : H10, ‖mulL P.V (H1.toL2 (χ : H1))‖ ≤ K * (√k)⁻¹ * √(Qr P k χ) := by
  obtain ⟨K2, hK2, h2⟩ := H10_pointwise hc hC kb hkb
  have hC0 : 0 < C := by linarith
  obtain ⟨i2, l2⟩ := exp_sq_int hc
  set J := ∫ x in Ioi (0:ℝ), x * Real.exp (-(c * x)) with hJ
  have iJ : IntegrableOn (fun x : ℝ => x * Real.exp (-(c * x))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := c) (by norm_num) one_pos hc
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun x hx => mul_nonneg (le_of_lt hx) (Real.exp_pos _).le
  have hV : ∀ (P : Prof c C) (x : ℝ), 0 < x → |P.V x| ^ 2 ≤ C ^ 2 * Real.exp (-(c * x)) := by
    intro P x hx
    have h1 := P.V_dec x hx.le
    have h2 : Real.exp (-(c * x)) ^ 2 ≤ Real.exp (-(c * x)) := by
      have h3 : Real.exp (-(c * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have := Real.exp_pos (-(c * x)); nlinarith
    calc _ ≤ (C * Real.exp (-(c * x))) ^ 2 := by gcongr
      _ = C ^ 2 * Real.exp (-(c * x)) ^ 2 := by ring
      _ ≤ _ := by gcongr
  set K := C * √(1 / c) + C * K2 * √(2 * (J * kb + 1 / c)) + 1 with hK
  have hKp : 0 < K := by positivity
  refine ⟨K, hKp, fun P k hk hkb' => ⟨fun E hE => ?_, fun χ => ?_⟩⟩
  · have hE0 : 0 < E := one_pos.trans_le hE.E1
    have h1 : ‖mulL P.V (H1.toL2 (P.e k))‖ ≤ C * √(1 / c) * E := by
      refine L2_norm_le_of (G := fun x => C ^ 2 * E ^ 2 * Real.exp (-(c * x))) (by positivity) ?_ (i2.const_mul _) ?_
      · filter_upwards [mulL_ae P.bddV (H1.toL2 (P.e k)), H1.ae_eq (P.e k), ae_μp_pos] with x a b hx
        rw [a, b, P.f_e hk hx.le, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs]
        calc _ ≤ C ^ 2 * Real.exp (-(c * x)) * E ^ 2 := by gcongr; exacts [hV P x hx, hE.e_le x hx.le]
          _ = _ := by ring
      · rw [integral_const_mul, l2, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; apply le_of_eq; ring
    refine h1.trans ?_
    gcongr
    rw [hK]; have : 0 ≤ C * K2 * √(2 * (J * kb + 1 / c)) := by positivity
    linarith
  · set q := √(Qr P k χ) with hq
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hsk : 0 < √k := Real.sqrt_pos.2 hk
    have h1 : ‖mulL P.V (H1.toL2 (χ:H1))‖ ≤ C * K2 * √(2 * (J * kb + 1 / c)) * (√k)⁻¹ * q := by
      have iG : IntegrableOn (fun x => (2 * C ^ 2 * K2 ^ 2 * q ^ 2) * (x * Real.exp (-(c * x))) +
        (2 * C ^ 2 * K2 ^ 2 * q ^ 2 * k⁻¹) * Real.exp (-(c * x))) (Ioi 0) := (iJ.const_mul _).add (i2.const_mul _)
      refine L2_norm_le_of (G := fun x => (2 * C ^ 2 * K2 ^ 2 * q ^ 2) * (x * Real.exp (-(c * x))) +
        (2 * C ^ 2 * K2 ^ 2 * q ^ 2 * k⁻¹) * Real.exp (-(c * x))) (by positivity) ?_ iG ?_
      · filter_upwards [mulL_ae P.bddV (H1.toL2 (χ:H1)), H1.ae_eq (χ:H1), ae_μp_pos] with x a b hx
        rw [a, b, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs]
        have g1 := h2 P k hk hkb' χ x hx.le
        have g2 : (√x + (√k)⁻¹ * min x 1) ^ 2 ≤ 2 * (x + k⁻¹) := by
          have g3 : 0 ≤ min x 1 := le_min hx.le zero_le_one
          have g4 : (√k)⁻¹ * min x 1 ≤ (√k)⁻¹ := mul_le_of_le_one_right (by positivity) (min_le_right _ _)
          have g5 : (√k)⁻¹ ^ 2 = k⁻¹ := by rw [inv_pow, Real.sq_sqrt hk.le]
          have g6 := Real.sq_sqrt hx.le
          calc _ ≤ (√x + (√k)⁻¹) ^ 2 := by gcongr
            _ ≤ 2 * (√x ^ 2 + (√k)⁻¹ ^ 2) := by nlinarith [sq_nonneg (√x - (√k)⁻¹)]
            _ = _ := by rw [g5, g6]
        calc _ ≤ C ^ 2 * Real.exp (-(c * x)) * (K2 * (√x + (√k)⁻¹ * min x 1) * q) ^ 2 := by gcongr; exact hV P x hx
          _ = C ^ 2 * Real.exp (-(c * x)) * (K2 ^ 2 * q ^ 2) * (√x + (√k)⁻¹ * min x 1) ^ 2 := by ring
          _ ≤ C ^ 2 * Real.exp (-(c * x)) * (K2 ^ 2 * q ^ 2) * (2 * (x + k⁻¹)) := by gcongr
          _ = _ := by ring
      · rw [integral_add (iJ.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, l2, ← hJ,
          mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (show 0 ≤ 2 * (J * kb + 1 / c) by positivity), inv_pow, Real.sq_sqrt hk.le]
        have g1 : J ≤ J * kb * k⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hk]; gcongr
        calc _ = 2 * C ^ 2 * K2 ^ 2 * q ^ 2 * (J + k⁻¹ * (1 / c)) := by ring
          _ ≤ 2 * C ^ 2 * K2 ^ 2 * q ^ 2 * (J * kb * k⁻¹ + k⁻¹ * (1 / c)) := by gcongr
          _ = _ := by ring
    refine h1.trans ?_
    gcongr
    rw [hK]; have : 0 ≤ C * √(1 / c) := by positivity
    linarith

variable {P : Prof c C} {kb k E σ κ a : ℝ}

theorem bdd_const (σ : ℝ) : BddM (fun _ => σ) := .of_continuous continuous_const ⟨|σ|, fun _ _ => le_rfl⟩

theorem mulL_const (σ : ℝ) (w : L2) : mulL (fun _ => σ) w = (σ:ℂ) • w := by
  apply Lp.ext
  filter_upwards [mulL_ae (bdd_const σ) w, Lp.coeFn_smul (σ:ℂ) w] with x a b
  rw [a, b]; rfl

theorem wq_const (σ : ℝ) (w : L2) : wq (fun _ => σ) w = σ * ‖w‖ ^ 2 := by
  have h := inner_mulL_self (bdd_const σ) w
  rw [mulL_const, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  have : ((wq (fun _ => σ) w : ℝ) : ℂ) = ((σ * ‖w‖ ^ 2 : ℝ) : ℂ) := by rw [← h]; push_cast; rfl
  exact_mod_cast this

/-- `P^c_s = E_s + ∫ V ψ w̄_*` for real `s` -/
theorem Pc_split (P : Prof c C) (k η s : ℝ) (U W : HH) : ⟪W, PcOp P k η s U⟫ =
    ⟪W, Em P k (fun _ => s / η) (s ^ 2 / k ^ 2) U⟫ + ⟪wL P W, Vψ P U⟫ := by
  rw [inner_PcOp, inner_Em, mulL_const, Pc, ← wL_apply, ← wL_apply, inner_add_right, Vψ]
  push_cast; ring

/-- `Q(ψ - ψ(0)e) + (s/η)‖w‖² + (s²/k²)‖ξ‖_k²` -/
def RR (P : Prof c C) (k σ κ : ℝ) (U : HH) : ℝ :=
  Qr P k (HH.p1 U - HH.p0 U • P.e k) + σ * ‖wL P U‖ ^ 2 + κ * nk2 k (HH.x U)

theorem RR_parts (P : Prof c C) (hk : 0 < k) (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (U : HH) :
    0 ≤ RR P k σ κ U ∧ Qr P k (HH.p1 U - HH.p0 U • P.e k) ≤ RR P k σ κ U ∧ σ * ‖wL P U‖ ^ 2 ≤ RR P k σ κ U ∧
      N0 P k κ U ^ 2 ≤ RR P k σ κ U := by
  have h1 := N0_rad (P := P) hk hκ U
  have h2 : 0 ≤ σ * ‖wL P U‖ ^ 2 := by positivity
  rw [N0_sq hk hκ]
  unfold RR
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem Em_RR (P : Prof c C) (hk : 0 < k) (U : HH) :
    Qr P k (HH.p1 U) + wq (fun _ => σ) (wL P U) + κ * nk2 k (HH.x U) =
      RR P k σ κ U - P.D k * ‖HH.p0 U‖ ^ 2 := by
  have := Q_split P hk (HH.p1 U)
  rw [wq_const, this, RR, HH.p0_apply]; ring

theorem w_le_RR (P : Prof c C) (hk : 0 < k) (hσ : 0 < σ) (hκ : 0 ≤ κ) (U : HH) :
    ‖wL P U‖ ≤ (√σ)⁻¹ * √(RR P k σ κ U) := by
  have h1 := (RR_parts P hk hσ.le hκ U).2.2.1
  have h2 : 0 < √σ := Real.sqrt_pos.2 hσ
  rw [inv_mul_eq_div, le_div_iff₀ h2]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hσ.le]; linarith

theorem Vψ_split (P : Prof c C) (k : ℝ) (U : HH) :
    Vψ P U = HH.p0 U • mulL P.V (H1.toL2 (P.e k)) + mulL P.V (H1.toL2 (HH.p1 U - HH.p0 U • P.e k)) := by
  rw [Vψ, ← map_smul, ← map_smul, ← map_add, ← map_add]; congr 2; abel

theorem Vψ_le (P : Prof c C) {Kv : ℝ} (hk : 0 < k)
    (h1 : ‖mulL P.V (H1.toL2 (P.e k))‖ ≤ Kv * E)
    (h2 : ∀ χ : H10, ‖mulL P.V (H1.toL2 (χ : H1))‖ ≤ Kv * (√k)⁻¹ * √(Qr P k χ)) (hKv : 0 ≤ Kv)
    (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (U : HH) :
    ‖Vψ P U‖ ≤ ‖HH.p0 U‖ * (Kv * E) + Kv * (√k)⁻¹ * √(RR P k σ κ U) := by
  rw [Vψ_split P k]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have h3 := h2 ⟨_, sub_mem (P := P) hk (HH.p1 U)⟩
  have h4 : √(Qr P k (HH.p1 U - HH.p0 U • P.e k)) ≤ √(RR P k σ κ U) :=
    Real.sqrt_le_sqrt (RR_parts P hk hσ hκ U).2.1
  have : 0 ≤ Kv * (√k)⁻¹ := by positivity
  gcongr
  exact h3.trans (mul_le_mul_of_nonneg_left h4 this)

/-- `RR` controls the norm on `{ψ(0)=0}` -/
theorem RR_norm (P : Prof c C) (hk : 0 < k) (hσ : 0 ≤ σ) (hκ : 0 < κ) : ∃ d, 0 < d ∧ ∀ U : HH, HH.p0 U = 0 →
    d * ‖U‖ ^ 2 ≤ RR P k σ κ U := by
  have hC := P.C_pos
  set m := min (k ^ 2 / (k ^ 2 + C)) κ with hm
  have hm0 : 0 < m := lt_min (by positivity) hκ
  refine ⟨m * min 1 (k ^ 2), mul_pos hm0 (lt_min one_pos (by positivity)), fun U hU => ?_⟩
  have h1 := Qr_coercive P hk ⟨HH.p1 U, hU⟩
  have h2 : 0 ≤ σ * ‖wL P U‖ ^ 2 := by positivity
  have h4 := nk2_ge (k := k) (HH.p1 U)
  have h5 := nk2_ge (k := k) (HH.x U)
  have h6 : m * nk2 k (HH.p1 U) ≤ Qr P k (HH.p1 U) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (nk2_nonneg _ _)).trans h1
  have h7 : m * nk2 k (HH.x U) ≤ κ * nk2 k (HH.x U) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (nk2_nonneg _ _)
  have h8 := mul_le_mul_of_nonneg_left h4 hm0.le
  have h9 := mul_le_mul_of_nonneg_left h5 hm0.le
  rw [HH.norm_sq, RR, hU, zero_smul, sub_zero]
  nlinarith

/-- coercivity of `P^c_s` on `{ψ(0) = 0}` -/
theorem Pc_coer (P : Prof c C) {η s Kv : ℝ} (hk : 0 < k) (hη : 0 < η) (hs : 0 < s) (hKv : 0 < Kv)
    (h2 : ∀ χ : H10, ‖mulL P.V (H1.toL2 (χ : H1))‖ ≤ Kv * (√k)⁻¹ * √(Qr P k χ))
    (hν : η / (s * k) ≤ (1 / (2 * Kv)) ^ 2) (U : HH) (hU : HH.p0 U = 0) :
    1 / 2 * RR P k (s / η) (s ^ 2 / k ^ 2) U ≤ ‖⟪U, PcOp P k η s U⟫‖ := by
  have hσ : 0 < s / η := by positivity
  have hκ : 0 < s ^ 2 / k ^ 2 := by positivity
  set R := RR P k (s / η) (s ^ 2 / k ^ 2) U with hR
  have hR0 := (RR_parts P hk hσ.le hκ.le U).1
  have h3 := w_le_RR P hk hσ hκ.le U
  have h4 : ‖Vψ P U‖ ≤ Kv * (√k)⁻¹ * √R := by
    have := Vψ_le P (E := ‖mulL P.V (H1.toL2 (P.e k))‖ / Kv) hk (by field_simp; exact le_rfl) h2 hKv.le hσ.le hκ.le U
    rwa [hU, norm_zero, zero_mul, zero_add] at this
  have h5 : (√(s / η))⁻¹ * (√k)⁻¹ ≤ 1 / (2 * Kv) := by
    rw [← mul_inv, ← Real.sqrt_mul hσ.le, ← Real.sqrt_inv, Real.sqrt_le_left (by positivity)]
    refine le_trans (le_of_eq ?_) hν
    field_simp
  have h6 : ‖⟪wL P U, Vψ P U⟫‖ ≤ 1 / 2 * R := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc _ ≤ ((√(s / η))⁻¹ * √R) * (Kv * (√k)⁻¹ * √R) := by gcongr
      _ = Kv * ((√(s / η))⁻¹ * (√k)⁻¹) * (√R * √R) := by ring
      _ ≤ Kv * (1 / (2 * Kv)) * (√R * √R) := by gcongr
      _ = _ := by rw [Real.mul_self_sqrt hR0]; field_simp; exact hR.symm
  have h7 : ⟪U, PcOp P k η s U⟫ = (R : ℂ) + ⟪wL P U, Vψ P U⟫ := by
    rw [Pc_split, Em_self P k (bdd_const _), Em_RR P hk, hU]; simp; exact hR.symm
  rw [h7]
  have h8 : ‖(R:ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR0]
  have h9 := norm_sub_le ((R:ℂ) + ⟪wL P U, Vψ P U⟫) ⟪wL P U, Vψ P U⟫
  rw [add_sub_cancel_right, h8] at h9
  linarith

end

end Tearing
