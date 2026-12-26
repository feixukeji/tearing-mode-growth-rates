import Tearing.VA6
import Tearing.WL8

/-! # Residual bound -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

set_option maxHeartbeats 1600000 in
/-- coefficient of `ζ`, for test functions with `ζ(0) ≠ 0` -/
theorem rs2_bound0 (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 M0 : ℝ} (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hM0 : 0 ≤ M0) : ∃ K, 1 ≤ K ∧
    ∀ (P : Prof c C) (k δ l σ κ : ℝ) (m : ℝ → ℝ), TQ P Ko Ki l0 l1 k δ l → σ = l / δ ^ 2 → κ = (l * P.b * δ) ^ 2 →
      (∀ x > 0, |m x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) → ∃ G : ℝ → ℝ, IntegrableOn G (Ioi 0) ∧
        ∫ x in Ioi (0:ℝ), G x ≤ K * δ ^ 2 ∧ ∀ x > 0, √δ * |rs2 P δ l σ κ m x| ≤ G x := by
  obtain ⟨J0, hJ0, w0⟩ := wintδ (p := 1) (n := 2) (by norm_num) (by norm_num)
  obtain ⟨J1, hJ1, w1⟩ := wintδ (p := 7/4) (n := 2) (by norm_num) (by norm_num)
  obtain ⟨J2, hJ2, w2⟩ := wintδ (p := 2) (n := 2) (by norm_num) (by norm_num)
  obtain ⟨J, hJ, iJ, lJ⟩ := exp_lin one_pos
  have hKi0 : 0 < Ki := by linarith
  have hC0 : 0 < C := by linarith
  have hl1 : 0 < l1 := hl0.trans_le hl01
  set K := C * M0 * Ki * (J0 + l1 * J1) + l1 * (C ^ 2 + 2 * C) * Ki * J2 + l1 ^ 2 * C * Ki * J with hK
  refine ⟨1 + K, by have : 0 ≤ K := by positivity
                    linarith, fun P k δ l σ κ m h hσ hκ hms => ?_⟩
  have hδ := h.hδ; have hδ1 := h.hδ1; have hl := h.l_pos; have hb := P.b_pos; have hbC := P.b_le
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  obtain ⟨i0, e0⟩ := w0 δ hδ
  obtain ⟨i1, e1⟩ := w1 δ hδ
  obtain ⟨i2, e2⟩ := w2 δ hδ
  refine ⟨fun x => (√δ * (C * M0 * Ki * δ) * (x ^ (1:ℝ) / (1 + (x / δ) ^ 2) ^ 2 + σ * (x ^ (7/4:ℝ) / (1 + (x / δ) ^ 2) ^ 2)) +
    √δ * (l1 / δ * (C ^ 2 + 2 * C) * Ki) * (x ^ (2:ℝ) / (1 + (x / δ) ^ 2) ^ 2)) + l1 ^ 2 * C * Ki * δ ^ 2 * ((1 + x) ^ 2 * Real.exp (-(1 * x))),
    (I4 i0 i1 i2 iJ _ _ _ _).1, ?_, fun x hx => ?_⟩
  · have e : ∫ x in Ioi (0:ℝ), ((√δ * (C * M0 * Ki * δ) * (x ^ (1:ℝ) / (1 + (x / δ) ^ 2) ^ 2 + σ * (x ^ (7/4:ℝ) / (1 + (x / δ) ^ 2) ^ 2)) +
      √δ * (l1 / δ * (C ^ 2 + 2 * C) * Ki) * (x ^ (2:ℝ) / (1 + (x / δ) ^ 2) ^ 2)) + l1 ^ 2 * C * Ki * δ ^ 2 * ((1 + x) ^ 2 * Real.exp (-(1 * x)))) =
        (√δ * (C * M0 * Ki * δ) * ((∫ x in Ioi (0:ℝ), x ^ (1:ℝ) / (1 + (x / δ) ^ 2) ^ 2) + σ * ∫ x in Ioi (0:ℝ), x ^ (7/4:ℝ) / (1 + (x / δ) ^ 2) ^ 2) +
        √δ * (l1 / δ * (C ^ 2 + 2 * C) * Ki) * ∫ x in Ioi (0:ℝ), x ^ (2:ℝ) / (1 + (x / δ) ^ 2) ^ 2) +
        l1 ^ 2 * C * Ki * δ ^ 2 * ∫ x in Ioi (0:ℝ), (1 + x) ^ 2 * Real.exp (-(1 * x)) :=
      (I4 i0 i1 i2 iJ _ _ _ _).2
    rw [e]
    have p2 : δ ^ 2 = δ ^ (2:ℝ) := (Real.rpow_two δ).symm
    have hs1 : √δ ≤ 1 := by rw [Real.sqrt_le_one]; exact hδ1
    have hs0 : 0 ≤ √δ := Real.sqrt_nonneg _
    have d0 : √δ * (δ * δ ^ ((1:ℝ) + 1)) ≤ δ ^ 2 := by
      have : δ * δ ^ ((1:ℝ) + 1) ≤ δ ^ 2 := by
        rw [p2, ← Real.rpow_one_add' hδ.le (by norm_num)]; exact dpow hδ hδ1 (by norm_num)
      calc _ ≤ 1 * δ ^ 2 := by gcongr
        _ = _ := one_mul _
    have d1 : √δ * (δ * (σ * δ ^ ((7/4:ℝ) + 1))) ≤ l1 * δ ^ 2 := by
      have : √δ * (δ * (σ * δ ^ ((7/4:ℝ) + 1))) = l * δ ^ (9/4:ℝ) := by
        have e4 : δ ^ (9/4:ℝ) = √δ * δ ^ (7/4:ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hδ]; norm_num
        rw [hσ, Real.rpow_add hδ, Real.rpow_one, e4]; field_simp
      rw [this, p2]
      exact mul_le_mul h.hl1 (dpow hδ hδ1 (by norm_num)) (by positivity) hl1.le
    have d2 : √δ * (1 / δ * δ ^ ((2:ℝ) + 1)) ≤ δ ^ 2 := by
      have : 1 / δ * δ ^ ((2:ℝ) + 1) = δ ^ 2 := by rw [Real.rpow_add hδ, Real.rpow_one, p2]; field_simp
      rw [this]; calc _ ≤ 1 * δ ^ 2 := by gcongr
        _ = _ := one_mul _
    calc _ ≤ (√δ * (C * M0 * Ki * δ) * (J0 * δ ^ ((1:ℝ) + 1) + σ * (J1 * δ ^ ((7/4:ℝ) + 1))) + √δ * (l1 / δ * (C ^ 2 + 2 * C) * Ki) * (J2 * δ ^ ((2:ℝ) + 1))) +
          l1 ^ 2 * C * Ki * δ ^ 2 * J := by gcongr
      _ = C * M0 * Ki * (J0 * (√δ * (δ * δ ^ ((1:ℝ) + 1))) + J1 * (√δ * (δ * (σ * δ ^ ((7/4:ℝ) + 1))))) + l1 * (C ^ 2 + 2 * C) * Ki * J2 * (√δ * (1 / δ * δ ^ ((2:ℝ) + 1))) +
          l1 ^ 2 * C * Ki * J * δ ^ 2 := by ring
      _ ≤ C * M0 * Ki * (J0 * δ ^ 2 + J1 * (l1 * δ ^ 2)) + l1 * (C ^ 2 + 2 * C) * Ki * J2 * δ ^ 2 + l1 ^ 2 * C * Ki * J * δ ^ 2 := by gcongr
      _ = K * δ ^ 2 := by rw [hK]; ring
      _ ≤ _ := by gcongr; linarith
  · have hX : 0 ≤ x / δ := by positivity
    set X := x / δ with hXd
    have hxX : x = δ * X := by rw [hXd]; field_simp
    have b1 := h.hI.w_le X hX; have b2 := h.hI.V1_le X hX
    have a1 := abs_nonneg (wi l X); have a2 := abs_nonneg (V1 l X)
    have hE := Ec_nonneg hx.le; have hE1 := Ec_le_one hx.le
    have he := Real.exp_pos (-x)
    have hsx := Real.sqrt_nonneg δ
    have c1 : |wi l X| ≤ Ki / (1 + X ^ 2) ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    have q1 : x = x ^ (1:ℝ) := (Real.rpow_one x).symm
    have q2 : x * x ^ (3/4:ℝ) = x ^ (7/4:ℝ) := by nth_rewrite 1 [q1]; rw [← Real.rpow_add hx]; norm_num
    have q3 : x ^ 2 = x ^ (2:ℝ) := (Real.rpow_two x).symm
    have hF := P.F_nonneg hx.le
    have t1 : √δ * |P.F x * (m x - σ) * (δ * Ec x * wi l X)| ≤
        √δ * (C * M0 * Ki * δ) * (x ^ (1:ℝ) / (1 + X ^ 2) ^ 2 + σ * (x ^ (7/4:ℝ) / (1 + X ^ 2) ^ 2)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hδ, abs_of_nonneg hE, abs_of_nonneg hF]
      calc _ ≤ √δ * ((C * x) * (M0 * (1 + σ * x ^ (3/4:ℝ))) * (δ * 1 * (Ki / (1 + X ^ 2) ^ 2))) := by
            gcongr
            · exact P.F_le_mul hx.le
            · exact hms x hx
        _ = √δ * (C * M0 * Ki * δ) * (x / (1 + X ^ 2) ^ 2 + σ * ((x * x ^ (3/4:ℝ)) / (1 + X ^ 2) ^ 2)) := by ring
        _ = _ := by rw [q2, Real.rpow_one]
    have t2 : √δ * |l / δ * (P.b * x - P.F x) * Ec x * wi l X| ≤ √δ * (l1 / δ * (C ^ 2 + 2 * C) * Ki) * (x ^ (2:ℝ) / (1 + X ^ 2) ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hE, abs_of_pos (div_pos hl hδ)]
      have f1 : |P.b * x - P.F x| ≤ (C ^ 2 + 2 * C) * x ^ 2 := by
        rw [abs_sub_comm]
        rcases le_total x 1 with hx1 | hx1
        · have := P.F_sub_le hx.le
          have h3 : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one hx.le hx1 (by norm_num)
          calc _ ≤ C ^ 2 * x ^ 3 := this
            _ ≤ C ^ 2 * x ^ 2 := by gcongr
            _ ≤ _ := by gcongr; linarith
        · have := P.F_le_mul hx.le
          have h3 : |P.F x - P.b * x| ≤ 2 * C * x := by
            rw [abs_le]; constructor <;> nlinarith
          calc _ ≤ 2 * C * x := h3
            _ ≤ 2 * C * x ^ 2 := by gcongr; nlinarith
            _ ≤ _ := by gcongr; nlinarith [sq_nonneg C]
      calc _ ≤ √δ * (l1 / δ * ((C ^ 2 + 2 * C) * x ^ 2) * 1 * (Ki / (1 + X ^ 2) ^ 2)) := by gcongr; exact h.hl1
        _ = √δ * (l1 / δ * (C ^ 2 + 2 * C) * Ki) * (x ^ 2 / (1 + X ^ 2) ^ 2) := by ring
        _ = _ := by rw [q3]
    have t3 : √δ * |κ * (Ec1 x * V1 l X / (δ * P.b))| ≤ l1 ^ 2 * C * Ki * δ ^ 2 * ((1 + x) ^ 2 * Real.exp (-(1 * x))) := by
      have hκ0 : 0 < κ := by rw [hκ]; positivity
      have f1 : |Ec1 x| = x * Real.exp (-x) := by unfold Ec1; rw [abs_mul, abs_neg, abs_of_pos hx, abs_of_pos he]
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hκ0, abs_of_pos (mul_pos hδ hb), f1, one_mul]
      have f2 : X * |V1 l X| ≤ Ki := (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (X - 1)]) a2).trans b2
      have f3 : √δ ≤ (1 + x) ^ 2 := by
        have : √δ ≤ 1 := by rw [Real.sqrt_le_one]; exact hδ1
        nlinarith
      have f4 : l ^ 2 ≤ l1 ^ 2 := by have := h.hl1; gcongr
      calc _ = l ^ 2 * P.b * (X * |V1 l X|) * δ ^ 2 * (√δ * Real.exp (-x)) := by
            rw [hκ]; nth_rewrite 1 [hxX]; field_simp
        _ ≤ l1 ^ 2 * C * Ki * δ ^ 2 * ((1 + x) ^ 2 * Real.exp (-x)) := by gcongr
    have hs : √δ * |rs2 P δ l σ κ m x| ≤ √δ * |P.F x * (m x - σ) * (δ * Ec x * wi l X)| +
        √δ * |l / δ * (P.b * x - P.F x) * Ec x * wi l X| + √δ * |κ * (Ec1 x * V1 l X / (δ * P.b))| := by
      rw [← mul_add, ← mul_add]
      gcongr
      unfold rs2
      refine (abs_sub _ _).trans ?_
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
    simp only
    linarith

end

end Tearing
