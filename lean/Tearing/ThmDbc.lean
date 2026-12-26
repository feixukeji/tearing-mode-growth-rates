import Tearing.PcCF

/-! # Theorem D (b) for constant resistivity -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem weight_c {σ : ℝ} (hσ : 0 ≤ σ) : ∀ x > 0, |σ - σ| ≤ (0:ℝ) * (1 + σ * x ^ (3/4:ℝ)) := by
  intro x _; simp

set_option maxHeartbeats 1000000 in
/-- the scalar of the constrained problem for `P^c_s`, in the constant-flux regime -/
theorem pc_scalar (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {g1 g2 : ℝ} (hg1 : 0 < g1) (hg2 : 0 < g2)
    {ε : ℝ} (hε : 0 < ε) : ∃ M, 0 < M ∧ ∀ (P : Prof c C) (k η s : ℝ), 0 < k → k ≤ kb → 0 < η → M * η ≤ k ^ 4 →
      0 < s → g1 / k ≤ Gf P.b k η s → Gf P.b k η s ≤ g2 / k →
      (∃ d > 0, ∀ U, HH.p0 U = 0 → d * ‖U‖ ^ 2 ≤ ‖⟪U, PcOp P k η s U⟫‖) ∧
      ∀ U, HH.p0 U = 1 → (∀ W, HH.p0 W = 0 → ⟪W, PcOp P k η s U⟫ = 0) →
        ‖⟪U, PcOp P k η s U⟫ - ((-P.D k + Gf P.b k η s * C0 : ℝ) : ℂ)‖ ≤ ε / k := by
  obtain ⟨K, hK, hE, hap⟩ := cf_apply hc hC kb hkb g1 g2 hg1 hg2
  obtain ⟨Kv, hKv, hV⟩ := V_bounds hc hC kb hkb
  obtain ⟨K1, hK1, h1⟩ := cf_res hc hC kb hkb (M0 := 0) le_rfl
  obtain ⟨K2, hK2, h2⟩ := cf_value hc hC kb hkb (M0 := 0) le_rfl
  have hC0 := C0_pos
  have hK0 : 0 < K := by linarith
  set g := g2 * (C0 + K2) with hg
  have hg0 : 0 < g := by positivity
  set X1 := 2 * K1 * √g2 + Kv * K with hX1
  have hX10 : 0 < X1 := by positivity
  set X := K2 * g2 + √g * (Kv * K) + (2 * K1 * √g2 + √g * Kv) * (2 * X1) with hX
  have hX0 : 0 < X := by positivity
  set ν := min 1 (min ((1 / (2 * Kv)) ^ 2) ((ε / X) ^ 2)) with hν
  have hν0 : 0 < ν := lt_min one_pos (lt_min (by positivity) (by positivity))
  have v1 : ν ≤ 1 := min_le_left _ _
  have v2 : ν ≤ (1 / (2 * Kv)) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have v3 : ν ≤ (ε / X) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M, hM, h3⟩ := hap ν hν0
  refine ⟨M, hM, fun P k η s hk hkb' hη hMk hs hG1 hG2 => ?_⟩
  obtain ⟨hcf, hω, hηk⟩ := h3 P k η s hk hkb' hη hMk hs hG1 hG2
  obtain ⟨hVe, hVχ⟩ := hV P k hk hkb'
  have hVe := hVe _ hcf.hE
  set G := Gf P.b k η s with hGd
  have hσ : 0 < s / η := by positivity
  have hκ : 0 < s ^ 2 / k ^ 2 := by positivity
  have hν' : η / (s * k) ≤ (1 / (2 * Kv)) ^ 2 := hηk.trans v2
  have hco := fun U hU => Pc_coer P hk hη hs hKv hVχ hν' U hU
  obtain ⟨d, hd, hdn⟩ := RR_norm P hk hσ.le hκ
  refine ⟨⟨1 / 2 * d, by positivity, fun U hU => le_trans ?_ (hco U hU)⟩, fun U hU hUW => ?_⟩
  · rw [mul_assoc]; gcongr; exact hdn U hU
  have hGp : 0 < G := lt_of_lt_of_le (by positivity) hG1
  set Ut := Ua P hcf with hUt
  set D := U - Ut with hD
  have hD0 : HH.p0 D = 0 := by rw [hD, map_sub, hU, hUt, Ua_p0]; ring
  set R := RR P k (s / η) (s ^ 2 / k ^ 2) D with hR
  have hR0 := (RR_parts P hk hσ.le hκ.le D).1
  set q := √R with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q * q = R := Real.mul_self_sqrt hR0
  have hom : 0 ≤ omR (K / k) (s / η) (P.b * k / √(s * η)) := by
    have := hcf.E0; have := hcf.a0; have := hcf.hσ; unfold omR; positivity
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hsν : 0 < √ν := Real.sqrt_pos.2 hν0
  have hsν1 : √ν ≤ 1 := by rw [Real.sqrt_le_one]; exact v1
  have hsνε : √ν ≤ ε / X := by rw [Real.sqrt_le_left (by positivity)]; exact v3
  have hskk : (√k)⁻¹ * (√k)⁻¹ = 1 / k := by rw [← mul_inv, Real.mul_self_sqrt hk.le, one_div]
  -- size of the residual
  have hrho : rhoR (K / k) (s / η) (P.b * k / √(s * η)) ≤ 2 * √g2 * √ν * (√k)⁻¹ := by
    have h5 := rhoR_sq hcf.E0 hcf.hσ hcf.a1 hcf.Ea
    have h6 : (s / η * (P.b * k / √(s * η)) ^ (-(1/2):ℝ)) = G := rfl
    rw [h6] at h5
    apply le_of_sq_le_sq _ (by positivity)
    refine h5.trans ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hg2.le, Real.sq_sqrt hν0.le, inv_pow, Real.sq_sqrt hk.le]
    calc _ ≤ 4 * (g2 / k) * ν := by gcongr
      _ = _ := by ring
  have hrho0 : 0 ≤ rhoR (K / k) (s / η) (P.b * k / √(s * η)) := by
    have := hcf.E0; have := hcf.a0; unfold rhoR; positivity
  -- `(s/η)^{-1/2} ≤ √(ν k)`
  have hsσ : (√(s / η))⁻¹ ≤ √ν * √k := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul hν0.le]
    apply Real.sqrt_le_sqrt
    calc (s / η)⁻¹ = η / (s * k) * k := by field_simp
      _ ≤ _ := by gcongr
  -- the value on the trial pair
  have hval := h2 P k (K / k) (s / η) (s ^ 2 / k ^ 2) _ hcf (fun _ => s / η) (bdd_const _) (weight_c hσ.le)
  rw [← hUt] at hval
  have hGe : (s / η * (P.b * k / √(s * η)) ^ (-(1/2):ℝ)) = G := rfl
  rw [hGe] at hval
  have hval2 : K2 * G * omR (K / k) (s / η) (P.b * k / √(s * η)) ≤ K2 * g2 * √ν * (1 / k) := by
    have : ν ≤ √ν := by
      have := Real.mul_self_sqrt hν0.le; nlinarith
    calc _ ≤ K2 * (g2 / k) * √ν := by gcongr; exact hω.trans this
      _ = _ := by ring
  have hwa : ‖wL P Ut‖ ≤ √g * √ν := by
    have hq1 : s / η * ‖wL P Ut‖ ^ 2 ≤ G * (C0 + K2) := by
      have a1 := (abs_le.1 hval).2
      rw [wq_const] at a1
      have a2 : 0 ≤ s ^ 2 / k ^ 2 * nk2 k (HH.x Ut) := mul_nonneg hκ.le (nk2_nonneg _ _)
      have a3 : K2 * G * omR (K / k) (s / η) (P.b * k / √(s * η)) ≤ K2 * G * 1 := by gcongr; exact hω.trans v1
      linarith
    rw [← Real.sqrt_mul hg0.le]
    apply Real.le_sqrt_of_sq_le
    calc ‖wL P Ut‖ ^ 2 = (s / η)⁻¹ * (s / η * ‖wL P Ut‖ ^ 2) := by field_simp
      _ ≤ (s / η)⁻¹ * (g2 / k * (C0 + K2)) := mul_le_mul_of_nonneg_left (hq1.trans (by gcongr)) (by positivity)
      _ = g * (η / (s * k)) := by rw [hg]; field_simp
      _ ≤ _ := by gcongr
  have hES : ∀ W, HH.p0 W = 0 → ‖⟪W, Em P k (fun _ => s / η) (s ^ 2 / k ^ 2) Ut⟫‖ ≤
      2 * K1 * √g2 * √ν * (√k)⁻¹ * √(RR P k (s / η) (s ^ 2 / k ^ 2) W) := by
    intro W hW
    have := h1 P k (K / k) (s / η) (s ^ 2 / k ^ 2) _ hcf (fun _ => s / η) (bdd_const _) (weight_c hσ.le) W hW
    refine this.trans ?_
    have h7 : N0 P k (s ^ 2 / k ^ 2) W ≤ √(RR P k (s / η) (s ^ 2 / k ^ 2) W) :=
      Real.le_sqrt_of_sq_le (RR_parts P hk hσ.le hκ.le W).2.2.2
    calc _ ≤ K1 * (2 * √g2 * √ν * (√k)⁻¹) * √(RR P k (s / η) (s ^ 2 / k ^ 2) W) := by
          have := N0_nonneg (P := P) (k := k) (κ := s ^ 2 / k ^ 2) W
          gcongr
      _ = _ := by ring
  have hVU : Vψ P Ut = mulL P.V (H1.toL2 (P.e k)) := rfl
  -- bound of `D`
  have hDq : q ≤ 2 * (X1 * √ν * (√k)⁻¹) := by
    have h8 : ⟪D, PcOp P k η s D⟫ = -⟪D, PcOp P k η s Ut⟫ := by
      have := hUW D hD0
      have e : U = Ut + D := by rw [hD]; abel
      rw [e, map_add, inner_add_right] at this
      linear_combination this
    have h9 := hco D hD0
    rw [h8, norm_neg, ← hR] at h9
    have h10 : ‖⟪D, PcOp P k η s Ut⟫‖ ≤ X1 * √ν * (√k)⁻¹ * q := by
      rw [Pc_split]
      refine (norm_add_le _ _).trans ((add_le_add (hES D hD0) (norm_inner_le_norm _ _)).trans ?_)
      rw [hVU, ← hR, ← hq]
      have w1 := w_le_RR P hk hσ hκ.le D
      rw [← hR, ← hq] at w1
      have w2 : ‖wL P D‖ * ‖mulL P.V (H1.toL2 (P.e k))‖ ≤ Kv * K * √ν * (√k)⁻¹ * q := by
        calc _ ≤ ((√ν * √k) * q) * (Kv * (K / k)) := by
              gcongr
              exact w1.trans (by gcongr)
          _ = Kv * K * √ν * (√k * (1 / k)) * q := by ring
          _ = Kv * K * √ν * (√k * ((√k)⁻¹ * (√k)⁻¹)) * q := by rw [hskk]
          _ = _ := by field_simp
      calc _ ≤ 2 * K1 * √g2 * √ν * (√k)⁻¹ * q + Kv * K * √ν * (√k)⁻¹ * q := by gcongr
        _ = _ := by rw [hX1]; ring
    rcases hq0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : (1 / 2 * q) * q ≤ (X1 * √ν * (√k)⁻¹) * q := by
        calc _ = 1 / 2 * R := by rw [← hqq]; ring
          _ ≤ _ := h9.trans h10
      have := le_of_mul_le_mul_right this h0
      linarith
  -- decomposition of the scalar
  have e1 : ⟪U, PcOp P k η s U⟫ = ⟪Ut, PcOp P k η s Ut⟫ + ⟪Ut, PcOp P k η s D⟫ := by
    have := hUW D hD0
    have e : U = Ut + D := by rw [hD]; abel
    nth_rewrite 1 [e]
    rw [inner_add_left, this, add_zero]
    nth_rewrite 1 [e]
    rw [map_add, inner_add_right]
  have hQ : Qr P k (HH.p1 Ut) = -P.D k := by
    have := Qs_e P hk (P.e k)
    rw [Qs_self, (P.outer hk).e0, map_one, mul_one] at this
    exact_mod_cast this
  have e2 : ⟪U, PcOp P k η s U⟫ - ((-P.D k + G * C0 : ℝ) : ℂ) =
      ((wq (fun _ => s / η) (wL P Ut) + s ^ 2 / k ^ 2 * nk2 k (HH.x Ut) - G * C0 : ℝ) : ℂ) + ⟪wL P Ut, Vψ P Ut⟫ +
      (conj ⟪D, Em P k (fun _ => s / η) (s ^ 2 / k ^ 2) Ut⟫ + ⟪wL P Ut, Vψ P D⟫) := by
    rw [e1, Pc_split, Pc_split, Em_self P k (bdd_const _), hQ, Em_symm P k (bdd_const _) _ Ut D]
    push_cast; ring
  rw [e2]
  have f1 : ‖((wq (fun _ => s / η) (wL P Ut) + s ^ 2 / k ^ 2 * nk2 k (HH.x Ut) - G * C0 : ℝ) : ℂ)‖ ≤
      K2 * g2 * √ν * (1 / k) := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hval.trans hval2
  have f2 : ‖⟪wL P Ut, Vψ P Ut⟫‖ ≤ √g * (Kv * K) * √ν * (1 / k) := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hVU]
    calc _ ≤ (√g * √ν) * (Kv * (K / k)) := by gcongr
      _ = _ := by ring
  have f3 : ‖(starRingEnd ℂ) ⟪D, Em P k (fun _ => s / η) (s ^ 2 / k ^ 2) Ut⟫‖ ≤
      (2 * K1 * √g2) * (2 * X1) * √ν * (1 / k) := by
    rw [RCLike.norm_conj]
    refine (hES D hD0).trans ?_
    rw [← hR, ← hq]
    calc _ ≤ 2 * K1 * √g2 * √ν * (√k)⁻¹ * (2 * (X1 * √ν * (√k)⁻¹)) := by gcongr
      _ = (2 * K1 * √g2) * (2 * X1) * √ν * √ν * ((√k)⁻¹ * (√k)⁻¹) := by ring
      _ ≤ (2 * K1 * √g2) * (2 * X1) * √ν * 1 * ((√k)⁻¹ * (√k)⁻¹) := by gcongr
      _ = _ := by rw [hskk, mul_one]
  have f4 : ‖⟪wL P Ut, Vψ P D⟫‖ ≤ (√g * Kv) * (2 * X1) * √ν * (1 / k) := by
    refine (norm_inner_le_norm _ _).trans ?_
    have w3 := Vψ_le P hk hVe hVχ hKv.le hσ.le hκ.le D
    rw [hD0, norm_zero, zero_mul, zero_add, ← hR, ← hq] at w3
    calc _ ≤ (√g * √ν) * (Kv * (√k)⁻¹ * (2 * (X1 * √ν * (√k)⁻¹))) := by gcongr; exact w3.trans (by gcongr)
      _ = (√g * Kv) * (2 * X1) * √ν * √ν * ((√k)⁻¹ * (√k)⁻¹) := by ring
      _ ≤ (√g * Kv) * (2 * X1) * √ν * 1 * ((√k)⁻¹ * (√k)⁻¹) := by gcongr
      _ = _ := by rw [hskk, mul_one]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add f1 f2))
    ((norm_add_le _ _).trans (add_le_add f3 f4))).trans ?_)
  calc _ = X * √ν * (1 / k) := by rw [hX]; ring
    _ ≤ X * (ε / X) * (1 / k) := by gcongr
    _ = _ := by field_simp

end

end Tearing
