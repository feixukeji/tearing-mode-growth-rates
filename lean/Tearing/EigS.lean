import Tearing.EnC3
import Tearing.VA13
import Tearing.ThmAii

/-! # Structure of the eigenvectors in the regime `k ~ η^{1/4}` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem Qr_two (P : Prof c C) (k : ℝ) (u v : H10) : Qr P k ((u:H1) + v) ≤ 2 * Qr P k (u:H1) + 2 * Qr P k (v:H1) := by
  have h1 : Qs P k ((u:H1) + v) ((u:H1) + v) + Qs P k ((u:H1) - v) ((u:H1) - v) = 2 * Qs P k u u + 2 * Qs P k v v := by
    simp only [Qs, ipk, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]; ring
  rw [Qs_self, Qs_self, Qs_self, Qs_self] at h1
  have h2 : Qr P k ((u:H1) + v) + Qr P k ((u:H1) - v) = 2 * Qr P k (u:H1) + 2 * Qr P k (v:H1) := by exact_mod_cast h1
  have h3 := le_trans (by positivity) (Qr_ge P k (u - v))
  rw [Submodule.coe_sub] at h3; linarith

theorem NV2_two (P : Prof c C) {k σ κ : ℝ} (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (U W : HH) :
    NV2 P k (fun _ => σ) κ (U + W) ≤ 2 * NV2 P k (fun _ => σ) κ U + 2 * NV2 P k (fun _ => σ) κ W := by
  unfold NV2; rw [wq_const, wq_const, wq_const]
  have e1 : chi P (U + W) = chi P U + chi P W := by
    apply Subtype.ext
    have a := p1_chi P (U + W); have b := p1_chi P U; have d := p1_chi P W
    rw [map_add, b, d, map_add, add_smul] at a
    have : (chi P (U + W) : H1) = (chi P U : H1) + chi P W := by
      have h := congrArg (fun x => x - (HH.p0 U • P.e 1 + HH.p0 W • P.e 1)) a
      simp only [add_sub_cancel_right] at h
      rw [← h]; abel
    rw [this]; rfl
  have h1 := Qr_two P k (chi P U) (chi P W)
  rw [e1, Submodule.coe_add, map_add, map_add]
  have h2 := nk2_le_two k (HH.x U) (HH.x W)
  have h3 : ‖wL P U + wL P W‖ ^ 2 ≤ 2 * ‖wL P U‖ ^ 2 + 2 * ‖wL P W‖ ^ 2 := by
    have := norm_add_le (wL P U) (wL P W)
    nlinarith [sq_nonneg (‖wL P U‖ - ‖wL P W‖), norm_nonneg (wL P U + wL P W)]
  have h4 := mul_le_mul_of_nonneg_left h3 hσ
  have h5 := mul_le_mul_of_nonneg_left h2 hκ
  linarith

theorem NV2_smul (P : Prof c C) {k σ κ : ℝ} (a : ℂ) (U : HH) : NV2 P k (fun _ => σ) κ (a • U) = ‖a‖ ^ 2 * NV2 P k (fun _ => σ) κ U := by
  unfold NV2; rw [wq_const, wq_const]
  have e1 : (chi P (a • U) : H1) = a • (chi P U : H1) := by
    have h1 := p1_chi P (a • U); have b := p1_chi P U
    rw [map_smul, b, map_smul, smul_add, smul_smul, smul_eq_mul] at h1
    exact (add_right_cancel h1).symm
  have e2 : nk2 k (HH.x (a • U)) = ‖a‖ ^ 2 * nk2 k (HH.x U) := by
    unfold nk2; rw [map_smul, map_smul, map_smul, norm_smul, norm_smul]; ring
  rw [e1, Qs_smul_smul, map_smul, norm_smul, e2]; ring

set_option maxHeartbeats 3000000 in
/-- an eigenvector is dominated by its outer amplitude `χ(1)` -/
theorem eig_struct (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ 1) :
    ∃ K d1, 1 ≤ K ∧ 0 < d1 ∧ d1 ≤ 1 ∧ ∀ (P : Prof c C) (k δ l η s τ : ℝ) (_ : TP P Ko Ki l0 1 k δ l), δ ≤ d1 → s / η = l / δ ^ 2 →
      s ^ 2 / k ^ 2 = (l * P.b * δ) ^ 2 → |τ - 1| ≤ 1 / 2 → ∀ U, (∀ W, ⟪W, PcOp P k η (τ * s : ℝ) U⟫ = 0) →
      NV2 P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) U ≤ K * δ * ‖iA P U‖ ^ 2 := by
  obtain ⟨K1, d1, hK1, hd1, hd11, h1⟩ := ua_c hc hC hKo hKi hl0 hl01
  obtain ⟨K2, d2, hK2, hd2, -, h2⟩ := Pc_coer0 (l1 := 2) hc hC (half_pos hl0)
  obtain ⟨K3, d3, hK3, hd3, -, h3⟩ := Pc_coer0 (l1 := 2) hc hC hl0
  set R := K1 + 2 * K1 + K3 * K1 with hR
  have hR0 : 0 < R := by positivity
  refine ⟨2 * K1 ^ 4 + 2 * (16 * K1 * R) ^ 2, min d1 (min d2 d3), by nlinarith [one_le_pow₀ (n := 4) hK1, sq_nonneg (16 * K1 * R)], lt_min hd1 (lt_min hd2 hd3), (min_le_left _ _).trans hd11,
    fun P k δ l η s τ h hδ1 e1 e2 hτ U hU => ?_⟩
  have hδ := h.hδ
  have hb := P.b_pos
  have hlp := h.l_pos
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1 P k δ l h (hδ1.trans (min_le_left _ _))
  have hδ2 : δ ≤ d2 := hδ1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ ≤ d3 := hδ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  set t := δ ^ (1/4:ℝ) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := Real.rpow_le_one hδ.le h.hδ1 (by norm_num)
  have hs0 : 0 ≤ √δ := Real.sqrt_nonneg _
  have hss : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  have hsd1 : √δ ≤ 1 := Real.sqrt_le_one.2 h.hδ1
  set σ := l / δ ^ 2 with hσ
  set κ := (l * P.b * δ) ^ 2 with hκ
  have hσ0 : 0 < σ := by positivity
  have hκ0 : 0 < κ := by positivity
  set Ua := UA h with hUa
  have hA0 : iA P Ua ≠ 0 := by
    intro h0; rw [h0, norm_zero] at a6
    have : 0 < 1 / K1 := by positivity
    linarith
  set α := iA P U * (iA P Ua)⁻¹ with hα
  set Y := U - α • Ua with hY
  have hYA : iA P Y = 0 := by rw [hY, map_sub, map_smul, hα, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hA0, mul_one, sub_self]
  have eU : U = α • Ua + Y := by rw [hY]; abel
  set Pc' := PcOp P k η (τ * s : ℝ) with hPc'
  have hsh := fun U W => Pc_shift P k η s τ σ κ e1 e2 U W
  set N := NV P k (fun _ => σ) κ Y with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have R1 : ‖⟪Y, Pc' Ua⟫‖ ≤ R * √δ * N := by
    have b1 := a8 Y hYA
    have b2 := shift_bd P h.hk hσ0.le hκ0.le hτ (by norm_num) Ua Y
    obtain ⟨-, b3⟩ := (h3 P k δ l η s h.hk h.hk1 hδ hδ3 h.hl (h.hl1.trans one_le_two) e1 e2 Y hYA).2
    have b4 : ‖⟪wL P Y, Vψ P Ua⟫‖ ≤ (K3 * δ * N) * K1 := (norm_inner_le_norm _ _).trans (by gcongr)
    have b5 : ⟪Y, Pc' Ua⟫ = ⟪Y, Em P k (fun _ => σ) κ Ua⟫ + ((((τ - 1) * σ : ℝ) : ℂ) * ⟪wL P Y, wL P Ua⟫ +
        ((τ ^ 2 - 1) * κ : ℝ) * ipk k (HH.x Ua) (HH.x Y)) + ⟪wL P Y, Vψ P Ua⟫ := by rw [hPc', hsh]; ring
    rw [b5]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    have b6 : 4 * (1 / 2) * (NV P k (fun _ => σ) κ Ua * N) ≤ 2 * (K1 * √δ * N) := by
      have : NV P k (fun _ => σ) κ Ua * N ≤ K1 * √δ * N := by gcongr
      linarith
    have b7 : K1 * (√δ * t) * N ≤ K1 * (√δ * 1) * N := by gcongr
    have b8 : (K3 * δ * N) * K1 ≤ K3 * K1 * √δ * N := by
      calc _ = K3 * K1 * (√δ * √δ) * N := by rw [hss]; ring
        _ ≤ K3 * K1 * (√δ * 1) * N := by gcongr
        _ = _ := by ring
    calc _ ≤ K1 * (√δ * 1) * N + 2 * (K1 * √δ * N) + K3 * K1 * √δ * N := by linarith
      _ = _ := by rw [hR]; ring
  have hα1 : ‖α‖ ≤ K1 * ‖iA P U‖ := by
    rw [hα, norm_mul, norm_inv, mul_comm]
    gcongr
    calc _ ≤ (1 / K1)⁻¹ := by gcongr
      _ = K1 := by simp
  obtain ⟨hτa, hτb⟩ := abs_le.1 hτ
  have c3 : N ^ 2 = NV2 P k (fun _ => σ) κ Y := (NV_parts (P := P) (m := fun _ => σ) h.hk (fun _ _ => hσ0.le) hκ0.le Y).2.1
  have R3 : N ≤ 16 * R * ‖α‖ * √δ := by
    have hτ0 : 1 / 2 ≤ τ := by linarith
    have hτ1 : τ ≤ 3 / 2 := by linarith
    have c0 := (h2 P k δ (τ * l) η (τ * s) h.hk h.hk1 hδ hδ2 (by nlinarith [h.hl]) (by nlinarith [h.hl1])
      (by rw [mul_div_assoc, e1]; ring) (by rw [mul_pow, mul_div_assoc, e2, hκ]; ring) Y hYA).1
    have c1 := NV2_mono P (σ := σ) (σ' := τ * l / δ ^ 2) (κ := κ) (κ' := (τ * l * P.b * δ) ^ 2) (R := 4) h.hk (by positivity)
      (by positivity) (by norm_num) (by rw [mul_div_assoc]; nlinarith) (by
        rw [show (τ * l * P.b * δ) ^ 2 = τ ^ 2 * κ by rw [hκ]; ring]
        have : 1 / 4 ≤ τ ^ 2 := by nlinarith
        nlinarith) Y
    have c2 : ⟪Y, Pc' Y⟫ = -(α * ⟪Y, Pc' Ua⟫) := by
      have := hU Y
      rw [eU, map_add, map_smul, inner_add_right, inner_smul_right] at this
      linear_combination this
    rw [← hPc', c2, norm_neg, norm_mul] at c0
    have c4 : N * N ≤ 16 * R * ‖α‖ * √δ * N := by
      have : ‖α‖ * ‖⟪Y, Pc' Ua⟫‖ ≤ ‖α‖ * (R * √δ * N) := by gcongr
      nlinarith
    rcases hN0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right c4 h0
  have c5 : NV2 P k (fun _ => σ) κ Ua ≤ K1 ^ 2 * δ := by
    have := (NV_parts (P := P) (m := fun _ => σ) h.hk (fun _ _ => hσ0.le) hκ0.le Ua)
    rw [← this.2.1]
    refine (pow_le_pow_left₀ this.1 a3 2).trans (le_of_eq ?_)
    rw [mul_pow, pow_two (√δ), hss]
  rw [eU]
  refine (NV2_two P hσ0.le hκ0.le _ _).trans ?_
  rw [NV2_smul, ← c3, ← eU]
  calc _ ≤ 2 * ((K1 * ‖iA P U‖) ^ 2 * (K1 ^ 2 * δ)) + 2 * (16 * R * (K1 * ‖iA P U‖) * √δ) ^ 2 := by
        have z1 : ‖α‖ ^ 2 ≤ (K1 * ‖iA P U‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hα1 2
        have z2 : N ≤ 16 * R * (K1 * ‖iA P U‖) * √δ := R3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα1 (by positivity)) hs0)
        have z3 := pow_le_pow_left₀ hN0 z2 2
        have z4 := (NV_parts (P := P) (m := fun _ => σ) h.hk (fun _ _ => hσ0.le) hκ0.le Ua)
        have z5 : 0 ≤ NV2 P k (fun _ => σ) κ Ua := by rw [← z4.2.1]; positivity
        have z6 := mul_le_mul z1 c5 z5 (sq_nonneg _)
        linarith
    _ = 2 * ((K1 * ‖iA P U‖) ^ 2 * (K1 ^ 2 * δ)) + 2 * (16 * R * (K1 * ‖iA P U‖)) ^ 2 * (√δ * √δ) := by ring
    _ = _ := by rw [hss]; ring

end

end Tearing
