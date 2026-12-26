import Tearing.WL19

/-! # Whole line, small wavenumbers: the flux at the neutral line is small and the cross terms are absorbed -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

variable {c C : ℝ}

set_option maxHeartbeats 1000000 in
/-- window estimate in scaled variables -/
theorem win2 (hc : 0 < c) (hC : 1 ≤ C) : ∃ K x1, 1 ≤ K ∧ 0 < x1 ∧ x1 ≤ 1 ∧ ∀ (P1 P2 : Prof c C) (k σ κ G En : ℝ) (m1 m2 : ℝ → ℝ) (v1 v2 : L2) (U : HR),
    SmD P1 P2 k σ κ G En m1 m2 v1 v2 U → ∀ τ ρ N e h : ℝ, 0 < τ → 0 < ρ → 1 ≤ N → 0 ≤ e → 0 < h → σ = τ / ρ ^ 2 → (N * ρ) ^ 2 ≤ κ → G ≤ e * √En → 2 * (h * ρ) ≤ x1 →
      (∀ x > 0, x ≤ 2 * (h * ρ) → σ / 2 ≤ m1 x) → (∀ x > 0, x ≤ 2 * (h * ρ) → σ / 2 ≤ m2 x) →
      ∃ J : ℝ, 1 / (K * (h * ρ)) ≤ J ∧ J ≤ K / (h * ρ) ∧
        ‖faS P1 (HR.P U) + faS P2 (HR.M U) + HR.p0 U * J‖ ≤ K * (√En / √ρ) * (1 / (√τ * (h * √h)) + (1 + e) / √h + √h / N) := by
  obtain ⟨K, x1, hK, hx1, hx1', H⟩ := win hc hC
  refine ⟨K, x1, hK, hx1, hx1', fun P1 P2 k σ κ G En m1 m2 v1 v2 U D τ ρ N e h hτ hρ hN he hh hσ hκ hG hX l1 l2 => ?_⟩
  obtain ⟨J, J1, J2, J3⟩ := H P1 P2 k σ κ G En m1 m2 v1 v2 U D (h * ρ) (by positivity) hX
    (fun x hx => l1 x ((by positivity : 0 < h * ρ).trans hx.1) hx.2.le) (fun x hx => l2 x ((by positivity : 0 < h * ρ).trans hx.1) hx.2.le)
  refine ⟨J, J1, J2, J3.trans ?_⟩
  have hN0 : 0 < N := by linarith
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hρ
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ
  have hq : 0 ≤ √En := Real.sqrt_nonneg _
  have e1 : √σ = √τ / ρ := by rw [hσ, Real.sqrt_div hτ.le, Real.sqrt_sq hρ.le]
  have e2 : √(h * ρ) = √h * √ρ := Real.sqrt_mul hh.le _
  have e3 : N * ρ ≤ √κ := Real.le_sqrt_of_sq_le hκ
  have hρs : ρ = √ρ * √ρ := (Real.mul_self_sqrt hρ.le).symm
  rw [mul_assoc K (√En / √ρ)]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [e1, e2]
  have a1 : √En / (√τ / ρ * (h * ρ * (√h * √ρ))) = √En / √ρ * (1 / (√τ * (h * √h))) := by field_simp
  have a2 : G / (√h * √ρ) ≤ √En / √ρ * (e / √h) := by
    calc _ ≤ e * √En / (√h * √ρ) := by gcongr
      _ = _ := by field_simp
  have a3 : √h * √ρ * (√En / √κ) ≤ √En / √ρ * (√h / N) := by
    calc _ ≤ √h * √ρ * (√En / (N * ρ)) := by gcongr
      _ = √En / √ρ * (√h / N) * (√ρ * √ρ / ρ) := by field_simp
      _ = _ := by rw [← hρs, div_self hρ.ne', mul_one]
  have a4 : √En / (√h * √ρ) = √En / √ρ * (1 / √h) := by field_simp
  rw [a1, a4]
  calc _ ≤ √En / √ρ * (1 / (√τ * (h * √h))) + √En / √ρ * (e / √h) + √En / √ρ * (√h / N) + √En / √ρ * (1 / √h) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **small wavenumbers**: the flux at the neutral line is `O(√(ρE))`, and the outer energies change by `εE` -/
theorem coreL (hc : 0 < c) (hC : 1 ≤ C) {τ : ℝ} (hτ : 0 < τ) : ∃ Kp, 0 < Kp ∧ ∀ ε > 0, ∃ H N e ρ0, 0 < H ∧ 1 ≤ N ∧ 0 < e ∧ 0 < ρ0 ∧ ρ0 ≤ 1 ∧
    ∀ (P1 P2 : Prof c C) (k σ κ G En : ℝ) (m1 m2 : ℝ → ℝ) (v1 v2 : L2) (U : HR), P1.b = P2.b →
    SmD P1 P2 k σ κ G En m1 m2 v1 v2 U → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 → σ = τ / ρ ^ 2 → (N * ρ) ^ 2 ≤ κ → G ≤ e * √En →
      (∀ x > 0, x ≤ H * ρ → σ / 2 ≤ m1 x) → (∀ x > 0, x ≤ H * ρ → σ / 2 ≤ m2 x) →
      ‖HR.p0 U‖ ≤ Kp * √ρ * √En ∧
      |QtL P1 P2 k U - (Qr P1 k (chS P1 (HR.P U)) + Qr P2 k (chS P2 (HR.M U)))| ≤ ε * En := by
  obtain ⟨K, x1, hK, hx1, hx1', W⟩ := win2 hc hC
  obtain ⟨K2, hK2, HQ⟩ := Q_side hc hC
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ
  set Λ := 2 * K ^ 2 with hΛ
  have hΛ1 : 1 ≤ Λ := by nlinarith
  have hΛ0 : 0 < Λ := by linarith
  set Mδ := 2 / √τ + 5 + √Λ with hMδ
  have hMδ0 : 0 < Mδ := by positivity
  set Kq := 2 * K ^ 2 * Mδ with hKq
  have hKq0 : 0 < Kq := by positivity
  refine ⟨Kq, hKq0, fun ε hε => ?_⟩
  set θ := ε / (8 * C * Kq * K) with hθ
  have hθ0 : 0 < θ := by positivity
  set A := 1 / √τ + 2 + Kq with hA
  have hA0 : 0 < A := by positivity
  set h := max 1 ((A / θ) ^ 2) with hh
  have hh1 : 1 ≤ h := le_max_left _ _
  have hh0 : 0 < h := by linarith
  have hsh : A / θ ≤ √h := Real.le_sqrt_of_sq_le (le_max_right _ _)
  have hsh1 : 1 ≤ √h := Real.one_le_sqrt.2 hh1
  have hsh0 : 0 < √h := by linarith
  set N := max 1 (√h / θ) with hN
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN0 : 0 < N := by linarith
  set H := max Λ h with hH
  have hH1 : 1 ≤ H := hΛ1.trans (le_max_left _ _)
  have hH0 : 0 < H := by linarith
  set ν := min 1 (ε / (4 * K2 * (Kq + Kq ^ 2))) with hν
  have hν0 : 0 < ν := lt_min one_pos (by positivity)
  set ρ0 := min (x1 / (2 * H)) (ν ^ 2) with hρ0
  have hρ00 : 0 < ρ0 := lt_min (by positivity) (by positivity)
  have hν1 : ν ≤ 1 := min_le_left _ _
  refine ⟨2 * H, N, 1, ρ0, by positivity, hN1, one_pos, hρ00, (min_le_right _ _).trans (pow_le_one₀ hν0.le hν1),
    fun P1 P2 k σ κ G En m1 m2 v1 v2 U hb D ρ hρ hρ1 hσ hκ hG l1 l2 => ?_⟩
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hρ
  have hρs : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ.le
  have hE := D.hE
  have hq : 0 ≤ √En := Real.sqrt_nonneg _
  have hqq : √En * √En = En := Real.mul_self_sqrt hE
  set q := √En with hqd
  have hHρ : 2 * (H * ρ) ≤ x1 := by
    have := hρ1.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have app : ∀ g : ℝ, 0 < g → g ≤ H → ∃ J : ℝ, 1 / (K * (g * ρ)) ≤ J ∧ J ≤ K / (g * ρ) ∧
      ‖faS P1 (HR.P U) + faS P2 (HR.M U) + HR.p0 U * J‖ ≤ K * (q / √ρ) * (1 / (√τ * (g * √g)) + (1 + 1) / √g + √g / N) := fun g hg hgH => by
    have : g * ρ ≤ H * ρ := by gcongr
    refine W P1 P2 k σ κ G En m1 m2 v1 v2 U D τ ρ N 1 g hτ hρ hN1 zero_le_one hg hσ hκ hG (by linarith)
      (fun x hx hx2 => l1 x hx (by linarith)) (fun x hx hx2 => l2 x hx (by linarith))
  set S := faS P1 (HR.P U) + faS P2 (HR.M U) with hS
  set p := HR.p0 U with hp
  have hp0 : 0 ≤ ‖p‖ := norm_nonneg p
  obtain ⟨J1, a1, -, a3⟩ := app 1 one_pos hH1
  obtain ⟨J2, b1, b2, b3⟩ := app Λ hΛ0 (le_max_left _ _)
  obtain ⟨J3, d1, d2, d3⟩ := app h hh0 (le_max_right _ _)
  -- the flux
  have hpb : ‖p‖ ≤ Kq * √ρ * q := by
    have e1 : J2 ≤ 1 / (2 * K * ρ) := b2.trans (le_of_eq (by rw [hΛ]; field_simp))
    have e2 : 1 / (2 * K * ρ) ≤ J1 - J2 := by
      have : 1 / (K * (1 * ρ)) = 1 / (2 * K * ρ) + 1 / (2 * K * ρ) := by field_simp; norm_num
      linarith
    have e3 : ‖p * (J1 - J2 : ℝ)‖ ≤ K * (q / √ρ) * Mδ := by
      have : p * (J1 - J2 : ℝ) = (S + p * J1) - (S + p * J2) := by push_cast; ring
      rw [this]
      refine (norm_sub_le _ _).trans ((add_le_add a3 b3).trans ?_)
      rw [← mul_add]
      gcongr
      have f1 : 1 / (√τ * (Λ * √Λ)) ≤ 1 / √τ := by
        have : 1 ≤ √Λ := Real.one_le_sqrt.2 hΛ1
        gcongr
        exact le_mul_of_one_le_right hsτ.le (by nlinarith)
      have f2 : (1 + 1) / √Λ ≤ 2 := by
        have : 1 ≤ √Λ := Real.one_le_sqrt.2 hΛ1
        rw [div_le_iff₀ (by linarith)]; linarith
      have f3 : √Λ / N ≤ √Λ := div_le_self (Real.sqrt_nonneg _) hN1
      have f4 : 1 / N ≤ 1 := by rw [div_le_one hN0]; exact hN1
      rw [Real.sqrt_one, hMδ]
      have : 2 / √τ = 1 / √τ + 1 / √τ := by ring
      norm_num at f1 f2 f3 f4 ⊢
      rw [show 2 / √τ = (√τ)⁻¹ + (√τ)⁻¹ by ring]
      linarith
    have e4 : 0 ≤ J1 - J2 := le_trans (by positivity) e2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg e4] at e3
    have e5 : ‖p‖ * (1 / (2 * K * ρ)) ≤ K * (q / √ρ) * Mδ := (mul_le_mul_of_nonneg_left e2 hp0).trans e3
    calc ‖p‖ = ‖p‖ * (1 / (2 * K * ρ)) * (2 * K * ρ) := by field_simp
      _ ≤ K * (q / √ρ) * Mδ * (2 * K * ρ) := by gcongr
      _ = K * (q / √ρ) * Mδ * (2 * K * (√ρ * √ρ)) := by rw [hρs]
      _ = _ := by rw [hKq]; field_simp
  refine ⟨hpb, ?_⟩
  -- the sum of the amplitudes
  have hSb : ‖S‖ ≤ K * (q / √ρ) * (2 * θ) := by
    have e1 : S = (S + p * J3) - p * J3 := by ring
    have J30 : 0 ≤ J3 := le_trans (by positivity) d1
    have e2 : ‖p * J3‖ ≤ K * (q / √ρ) * (Kq / √h) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg J30]
      calc _ ≤ (Kq * √ρ * q) * (K / (h * ρ)) := by gcongr
        _ = K * (q / √ρ) * (Kq / h) * (√ρ * √ρ / ρ) := by field_simp
        _ = K * (q / √ρ) * (Kq / h) := by rw [hρs, div_self hρ.ne', mul_one]
        _ ≤ _ := by
          gcongr
          exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    rw [e1]
    refine (norm_sub_le _ _).trans ((add_le_add d3 e2).trans ?_)
    rw [← mul_add]
    gcongr
    have f1 : 1 / (√τ * (h * √h)) ≤ 1 / √τ / √h := by
      rw [div_div]; gcongr; exact le_mul_of_one_le_left hsh0.le hh1
    have f2 : A / √h ≤ θ := by
      rw [div_le_iff₀ hsh0]; rw [div_le_iff₀ hθ0] at hsh; linarith
    have f3 : √h / N ≤ θ := by
      rw [div_le_iff₀ hN0]
      have := le_max_right 1 (√h / θ)
      rw [← hN, div_le_iff₀ hθ0] at this; linarith
    calc _ ≤ 1 / √τ / √h + (1 + 1) / √h + √h / N + Kq / √h := by gcongr
      _ = A / √h + √h / N := by rw [hA]; ring
      _ ≤ _ := by linarith
  -- cross terms
  have g1 := HQ P1 k (HR.P U) D.hk D.hk1
  have g2 := HQ P2 k (HR.M U) D.hk D.hk1
  rw [← HR.p0_P] at g1
  rw [← HR.p0_M] at g2
  rw [← hp] at g1 g2
  have hk2 : |k ^ 2 - 1| ≤ 1 := by
    have := D.hk; have := D.hk1; rw [abs_le]; constructor <;> nlinarith
  have hb0 : |P1.b| ≤ C := by rw [abs_of_pos P1.b_pos]; exact P1.b_le
  have g3 : |2 * (k ^ 2 - 1) * P1.b * (conj p * S).re| ≤ ε / 2 * En := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    calc _ ≤ 2 * 1 * C * (‖p‖ * ‖S‖) := by
          gcongr
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, RCLike.norm_conj]
      _ ≤ 2 * 1 * C * ((Kq * √ρ * q) * (K * (q / √ρ) * (2 * θ))) := by gcongr
      _ = 4 * C * Kq * K * θ * (q * (√ρ * (q / √ρ))) := by ring
      _ = 4 * C * Kq * K * θ * En := by rw [mul_div_cancel₀ q hsρ.ne', hqq]
      _ = _ := by
        have : 4 * C * Kq * K * θ = ε / 2 := by rw [hθ]; field_simp; norm_num
        rw [this]
  have hsν : √ρ ≤ ν := Real.sqrt_le_iff.2 ⟨hν0.le, hρ1.trans (min_le_right _ _)⟩
  have hsρ1 : √ρ ≤ 1 := hsν.trans hν1
  have g4 : ∀ Q0 : ℝ, Q0 ≤ En → K2 * (‖p‖ * √Q0 + ‖p‖ ^ 2) ≤ ε / 4 * En := fun Q0 hQ0 => by
    have i1 : √Q0 ≤ q := Real.sqrt_le_sqrt hQ0
    calc _ ≤ K2 * ((Kq * √ρ * q) * q + (Kq * √ρ * q) ^ 2) := by gcongr
      _ = K2 * (Kq + Kq ^ 2 * √ρ) * √ρ * (q * q) := by ring
      _ ≤ K2 * (Kq + Kq ^ 2 * 1) * (ε / (4 * K2 * (Kq + Kq ^ 2))) * (q * q) := by
          gcongr; exact hsν.trans (min_le_right _ _)
      _ = _ := by rw [hqq]; field_simp
  have g5 := g1.trans (g4 _ D.E1)
  have g6 := g2.trans (g4 _ D.E2)
  rw [← hb] at g6
  have e : 2 * (k ^ 2 - 1) * P1.b * (conj p * S).re = 2 * (k ^ 2 - 1) * P1.b * (conj p * faS P1 (HR.P U)).re + 2 * (k ^ 2 - 1) * P1.b * (conj p * faS P2 (HR.M U)).re := by
    rw [hS, mul_add, Complex.add_re]; ring
  rw [e] at g3
  unfold QtL
  rw [abs_le] at g3 g5 g6 ⊢
  constructor <;> linarith [g3.1, g3.2, g5.1, g5.2, g6.1, g6.2]

end

end Tearing
