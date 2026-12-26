import Tearing.WL20

/-! # Whole line, small wavenumbers: preliminary bounds, transported resistivity -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

set_option maxHeartbeats 1000000 in
/-- a first bound of the flux at the neutral line -/
theorem p_first (hc : 0 < c) (hC : 1 ≤ C) {τ : ℝ} (hτ : 0 < τ) : ∃ K H ρ0, 0 < K ∧ 0 < H ∧ 0 < ρ0 ∧
    ∀ (P1 P2 : Prof c C) (k σ κ G En : ℝ) (m1 m2 : ℝ → ℝ) (v1 v2 : L2) (U : HR), 0 < En →
    SmD P1 P2 k σ κ G En m1 m2 v1 v2 U → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 → σ = τ / ρ ^ 2 → ρ ^ 2 ≤ κ →
      (∀ x > 0, x ≤ H * ρ → σ / 2 ≤ m1 x) → (∀ x > 0, x ≤ H * ρ → σ / 2 ≤ m2 x) →
      ‖HR.p0 U‖ ≤ K * √ρ * (√En + G) := by
  obtain ⟨K, x1, hK, hx1, hx1', W⟩ := win2 hc hC
  have hK0 : 0 < K := by linarith
  have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ
  set Λ := 2 * K ^ 2 with hΛ
  have hΛ1 : 1 ≤ Λ := by nlinarith
  have hΛ0 : 0 < Λ := by linarith
  have hsΛ : 1 ≤ √Λ := Real.one_le_sqrt.2 hΛ1
  set Mδ := 2 / √τ + 3 + √Λ with hMδ
  have hMδ0 : 0 < Mδ := by positivity
  refine ⟨2 * K ^ 2 * Mδ, 2 * Λ, x1 / (2 * Λ), by positivity, by positivity, by positivity, fun P1 P2 k σ κ G En m1 m2 v1 v2 U hEn D ρ hρ hρ1 hσ hκ l1 l2 => ?_⟩
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hρ
  have hρs : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ.le
  have hG0 := D.hG
  have hq : 0 < √En := Real.sqrt_pos.2 hEn
  set q := √En with hqd
  rw [le_div_iff₀ (by positivity)] at hρ1
  have he : 0 ≤ G / q := by positivity
  have app : ∀ g : ℝ, 0 < g → g ≤ Λ → ∃ J : ℝ, 1 / (K * (g * ρ)) ≤ J ∧ J ≤ K / (g * ρ) ∧
      ‖faS P1 (HR.P U) + faS P2 (HR.M U) + HR.p0 U * J‖ ≤ K * (q / √ρ) * (1 / (√τ * (g * √g)) + (1 + G / q) / √g + √g / 1) := fun g hg hgH => by
    have : g * ρ ≤ Λ * ρ := by gcongr
    refine W P1 P2 k σ κ G En m1 m2 v1 v2 U D τ ρ 1 (G / q) g hτ hρ le_rfl he hg hσ (by rwa [one_mul]) (le_of_eq (by rw [div_mul_cancel₀ _ hq.ne'])) (by linarith)
      (fun x hx hx2 => l1 x hx (by linarith)) (fun x hx hx2 => l2 x hx (by linarith))
  set S := faS P1 (HR.P U) + faS P2 (HR.M U) with hS
  set p := HR.p0 U with hp
  obtain ⟨J1, a1, -, a3⟩ := app 1 one_pos hΛ1
  obtain ⟨J2, b1, b2, b3⟩ := app Λ hΛ0 le_rfl
  have e1 : J2 ≤ 1 / (2 * K * ρ) := b2.trans (le_of_eq (by rw [hΛ]; field_simp))
  have e2 : 1 / (2 * K * ρ) ≤ J1 - J2 := by
    have : 1 / (K * (1 * ρ)) = 1 / (2 * K * ρ) + 1 / (2 * K * ρ) := by field_simp; norm_num
    linarith
  have e3 : ‖p * (J1 - J2 : ℝ)‖ ≤ K * (q / √ρ) * (Mδ * (1 + G / q)) := by
    have : p * (J1 - J2 : ℝ) = (S + p * J1) - (S + p * J2) := by push_cast; ring
    rw [this]
    refine (norm_sub_le _ _).trans ((add_le_add a3 b3).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have f1 : 1 / (√τ * (Λ * √Λ)) ≤ 1 / √τ := by
      gcongr
      exact le_mul_of_one_le_right hsτ.le (by nlinarith)
    have f2 : (1 + G / q) / √Λ ≤ 1 + G / q := div_le_self (by positivity) hsΛ
    have f5 : 1 / √τ + √Λ + 1 / √τ + 1 ≤ (1 / √τ + √Λ + 1 / √τ + 1) * (1 + G / q) := le_mul_of_one_le_right (by positivity) (by linarith)
    rw [Real.sqrt_one, hMδ, show 2 / √τ = 1 / √τ + 1 / √τ by ring]
    simp only [mul_one, div_one]
    linarith
  have e4 : 0 ≤ J1 - J2 := le_trans (by positivity) e2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg e4] at e3
  have e5 : ‖p‖ * (1 / (2 * K * ρ)) ≤ K * (q / √ρ) * (Mδ * (1 + G / q)) := (mul_le_mul_of_nonneg_left e2 (norm_nonneg _)).trans e3
  calc ‖p‖ = ‖p‖ * (1 / (2 * K * ρ)) * (2 * K * ρ) := by field_simp
    _ ≤ K * (q / √ρ) * (Mδ * (1 + G / q)) * (2 * K * ρ) := by gcongr
    _ = 2 * K ^ 2 * Mδ * (ρ / √ρ) * (q * (1 + G / q)) := by ring
    _ = _ := by rw [Real.div_sqrt, show q * (1 + G / q) = q + G by field_simp]

/-- a first bound of the outer amplitude on one side -/
theorem f_first (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 0 < K ∧ ∀ (P : Prof c C) (k σ s G En : ℝ) (v : L2) (W : HS),
    0 < k → 1 ≤ σ → 0 < s → 0 ≤ G → 0 ≤ En → Qr P k (chS P W) ≤ En → σ / 2 * ‖v‖ ^ 2 ≤ En → s ^ 2 / k ^ 2 * nk2 k (HS.x W) ≤ En →
    (∀ᵐ x ∂μp, ‖wS P W x‖ ≤ ‖v x‖ + G * √x) →
    ‖faS P W‖ ≤ K * (√En + G + ‖H1.f (HS.p W) 0‖ + √En * √k / s) := by
  obtain ⟨K1, hK1, h1⟩ := e1_facts hc hC
  refine ⟨8 / c + 2 * K1 / c + 1, by positivity, fun P k σ s G En v W hk hσ hs hG hE hQ hv hx hw => ?_⟩
  obtain ⟨a1, -, -, -⟩ := h1 P
  have hq : 0 ≤ √En := Real.sqrt_nonneg _
  have hσ0 : 0 < σ := by linarith
  obtain ⟨x, hx1, ⟨r1, w1⟩, hvx⟩ := pickx v 0 (bdd_const (σ / 2)) (bdd_const (σ / 2)) (fun _ _ => by positivity) (fun _ _ => by positivity) hσ0 (X := 1 / 2) (by norm_num)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (E := En) (by rw [wq_const, wq_const, norm_zero]; linarith) ((wS_rel P W).and hw)
  have hx0 : 0 < x := by have := hx1.1; linarith
  have hx2 : x ≤ 1 := by have := hx1.2; linarith
  have hsx1 : √x ≤ 1 := Real.sqrt_le_one.2 hx2
  have hsx2 : 1 / 2 ≤ √x := by apply Real.le_sqrt_of_sq_le; have := hx1.1; linarith
  have hF : c / 2 ≤ P.F x := by
    have := P.F_ge x hx0.le
    rw [min_eq_left hx2] at this
    have := hx1.1; nlinarith
  have hF0 : 0 < P.F x := P.F_pos hx0
  have hvn : ‖v x‖ ≤ 2 * √En := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hE]
    have : 2 * En / (σ * (1 / 2)) ≤ 4 * En := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have := sq_nonneg ‖(0 : L2) x‖
    linarith
  have t1 : ‖wS P W x / P.F x‖ ≤ 2 / c * (2 * √En + G) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hF0.le]
    calc _ ≤ (2 * √En + G * 1) / (c / 2) := by gcongr; exact w1.trans (by gcongr)
      _ = _ := by field_simp
  have t2 : ‖H1.f (HS.p W) 0 * (P.er 1 x / P.F x : ℝ)‖ ≤ 2 * K1 / c * ‖H1.f (HS.p W) 0‖ := by
    have he : |P.er 1 x| ≤ K1 := by
      have := a1 x hx0.le
      rw [P.f_e one_pos hx0.le, Complex.norm_real, Real.norm_eq_abs] at this
      exact this.trans (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 (by linarith)))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hF0]
    calc _ ≤ ‖H1.f (HS.p W) 0‖ * (K1 / (c / 2)) := by gcongr
      _ = _ := by field_simp
  have t3 : ‖H1.f (HS.x W) x‖ ≤ √En * √k / s := by
    have a2 := f_le_nk hk (HS.x W) hx0.le
    have a3 : nk k (HS.x W) ≤ √En * (k / s) := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hE]
      calc _ = s ^ 2 / k ^ 2 * nk2 k (HS.x W) * (k / s) ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    have hsk : 0 < √k := Real.sqrt_pos.2 hk
    calc _ ≤ (√k)⁻¹ * (√En * (k / s)) := a2.trans (by gcongr)
      _ = √En * (k / √k) / s := by field_simp
      _ = _ := by rw [Real.div_sqrt]
  have t4 : ‖H1.f (chS P W : H1) x / P.F x - faS P W‖ ≤ 2 / c * √En := by
    refine (chS_q1 P k W hx0 hx2).trans ?_
    calc _ ≤ 1 / (c * (1 / 2)) * √En := by gcongr
      _ = _ := by field_simp
  have e : faS P W = wS P W x / P.F x - H1.f (HS.p W) 0 * (P.er 1 x / P.F x : ℝ) + H1.f (HS.x W) x - (H1.f (chS P W : H1) x / P.F x - faS P W) := by
    linear_combination r1
  have hp0 := norm_nonneg (H1.f (HS.p W) 0)
  have hR : 0 ≤ √En * √k / s := by positivity
  have hc1 : 0 < 1 / c := by positivity
  calc _ ≤ 2 / c * (2 * √En + G) + 2 * K1 / c * ‖H1.f (HS.p W) 0‖ + √En * √k / s + 2 / c * √En := by
        conv_lhs => rw [e]
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add t1 t2)) t3)) t4)
    _ ≤ _ := by
        have g1 : 0 ≤ (2 / c + 2 * K1 / c + 1) * √En := by positivity
        have g2 : 0 ≤ (6 / c + 2 * K1 / c + 1) * G := by positivity
        have g3 : 0 ≤ (8 / c + 1) * ‖H1.f (HS.p W) 0‖ := by positivity
        have g4 : 0 ≤ (8 / c + 2 * K1 / c) * (√En * √k / s) := by positivity
        have : (8 / c + 2 * K1 / c + 1) * (√En + G + ‖H1.f (HS.p W) 0‖ + √En * √k / s) -
          (2 / c * (2 * √En + G) + 2 * K1 / c * ‖H1.f (HS.p W) 0‖ + √En * √k / s + 2 / c * √En) =
          (2 / c + 2 * K1 / c + 1) * √En + (6 / c + 2 * K1 / c + 1) * G + (8 / c + 1) * ‖H1.f (HS.p W) 0‖ + (8 / c + 2 * K1 / c) * (√En * √k / s) := by ring
        linarith

theorem side_zero (P : Prof c C) {k : ℝ} (hk : 0 < k) (W : HS) (h1 : Qr P k (chS P W) ≤ 0) (h2 : nk2 k (HS.x W) ≤ 0) :
    HS.p W = H1.f (HS.p W) 0 • P.e 1 ∧ HS.x W = 0 ∧ faS P W = 0 := by
  have hz : ∀ v : H1, k ^ 2 * ‖H1.toL2 v‖ ^ 2 ≤ 0 → v = 0 := fun v hv => by
    apply H1.toL2_injective
    rw [map_zero, ← norm_eq_zero]
    have : 0 < k ^ 2 := by positivity
    have := norm_nonneg (H1.toL2 v)
    by_contra hne
    have : 0 < ‖H1.toL2 v‖ := lt_of_le_of_ne this (Ne.symm hne)
    have : 0 < k ^ 2 * ‖H1.toL2 v‖ ^ 2 := by positivity
    linarith
  have a1 := hz _ ((Qr_ge P k (chS P W)).trans h1)
  have a2 : HS.x W = 0 := hz _ (le_trans (by unfold nk2; nlinarith [sq_nonneg ‖H1.d (HS.x W)‖]) h2)
  refine ⟨?_, a2, ?_⟩
  · conv_lhs => rw [p_chS P W, a1, zero_add]
  · unfold faS; rw [a1, show H1.f (0:H1) 1 = 0 from (H1.ev 1).map_zero]; simp

/-- the total energy vanishes only for the zero state -/
theorem En_pos (P1 P2 : Prof c C) {k κ w1 w2 : ℝ} {v1 v2 : L2} {U : HR} (hk : 0 < k) (hκ : 0 < κ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hU : U ≠ 0)
    (z1 : w1 ≤ 0 → faS P1 (HR.P U) = 0 → wS P1 (HR.P U) = 0) :
    0 < Qr P1 k (chS P1 (HR.P U)) + Qr P2 k (chS P2 (HR.M U)) + (w1 + w2) + κ * (nk2 k (HS.x (HR.P U)) + nk2 k (HS.x (HR.M U))) := by
  by_contra hcon
  push Not at hcon
  have a1 := Q_chS P1 k (HR.P U)
  have a2 := Q_chS P2 k (HR.M U)
  have a3 := mul_nonneg hκ.le (nk2_nonneg k (HS.x (HR.P U)))
  have a4 := mul_nonneg hκ.le (nk2_nonneg k (HS.x (HR.M U)))
  have a5 : κ * nk2 k (HS.x (HR.P U)) ≤ 0 := by linarith
  have a6 : κ * nk2 k (HS.x (HR.M U)) ≤ 0 := by linarith
  obtain ⟨b1, b2, b3⟩ := side_zero P1 hk (HR.P U) (by linarith) (nonpos_of_mul_nonpos_right a5 hκ)
  obtain ⟨d1, d2, d3⟩ := side_zero P2 hk (HR.M U) (by linarith) (nonpos_of_mul_nonpos_right a6 hκ)
  have hw := z1 (by linarith) b3
  have hp : HR.p0 U = 0 := by
    have e1 : wS P1 (HR.P U) = H1.toL2 (HS.p (HR.P U)) - mulL P1.F (H1.toL2 (HS.x (HR.P U))) := rfl
    rw [e1, b2, map_zero, map_zero, sub_zero] at hw
    have : HS.p (HR.P U) = 0 := H1.toL2_injective (by rw [hw, map_zero])
    rw [HR.p0_P, this]; exact (H1.ev 0).map_zero
  rw [← HR.p0_P, hp, zero_smul] at b1
  rw [← HR.p0_M, hp, zero_smul] at d1
  apply hU
  apply HR.ext_sides
  · exact HS.ext' (by rw [b1, map_zero, map_zero]) (by rw [b2, map_zero, map_zero])
  · exact HS.ext' (by rw [d1, map_zero, map_zero]) (by rw [d2, map_zero, map_zero])

set_option maxHeartbeats 1000000 in
/-- **small wavenumbers, transported resistivity**: no spectrum in `Re z ≥ τ η^{1/2}` for `k ≤ κ₀ η^{1/4}` (here `η = ρ⁴`) -/
theorem smallT (hc : 0 < c) (hC : 1 ≤ C) {τ : ℝ} (hτ : 0 < τ) : ∃ κ0 ρ0, 0 < κ0 ∧ 0 < ρ0 ∧ ∀ (P1 P2 : Prof c C) (F V r : ℝ → ℝ), LP F V r P1 P2 → P1.Mono → P2.Mono →
    ∀ k ρ : ℝ, 0 < k → 0 < ρ → ρ ≤ ρ0 → k ≤ κ0 * ρ → ∀ z : ℂ, τ * ρ ^ 2 ≤ z.re → z ∈ (GtR F V r k (ρ ^ 4)).resolventSet := by
  obtain ⟨Kp, hKp, hcore⟩ := coreL hc hC hτ
  obtain ⟨H, N, e, ρ1, hH, hN, he, hρ1, hρ11, hcore⟩ := hcore (1 / 2) (by norm_num)
  obtain ⟨M0, hM0, hw⟩ := weight_t hc hC
  have hN0 : 0 < N := by linarith
  set κ0 := min 1 (τ / N) with hκ0
  have hκ00 : 0 < κ0 := lt_min one_pos (by positivity)
  set ρ0 := min ρ1 (min (min 1 ((1 / (4 * (M0 + 1))) ^ 2) / H) (min 1 (τ / (4 * (M0 + 1))))) with hρ0
  have hρ00 : 0 < ρ0 := lt_min hρ1 (lt_min (by positivity) (lt_min one_pos (by positivity)))
  refine ⟨κ0, ρ0, hκ00, hρ00, fun P1 P2 F V r L hP1 hP2 k ρ hk hρ hρρ hkρ => ?_⟩
  have hρ2 : ρ ≤ ρ1 := hρρ.trans (min_le_left _ _)
  have hρ3 : H * ρ ≤ min 1 ((1 / (4 * (M0 + 1))) ^ 2) := by
    have := hρρ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hH] at this; linarith
  have hρ4 : ρ ≤ min 1 (τ / (4 * (M0 + 1))) := hρρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ41 := hρ4.trans (min_le_left _ _)
  have hk1 : k ≤ 1 := hkρ.trans (by have := min_le_left 1 (τ / N); nlinarith)
  have hσe : τ * ρ ^ 2 / ρ ^ 4 = τ / ρ ^ 2 := by field_simp
  have hσ0 : 0 < τ / ρ ^ 2 := by positivity
  have hM : M0 ≤ τ / ρ ^ 2 / 4 := by
    have : ρ ^ 2 ≤ τ / (4 * (M0 + 1)) := by
      have := hρ4.trans (min_le_right _ _); nlinarith
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [sq_nonneg ρ]
  have hlow : ∀ P : Prof c C, ∀ x > 0, x ≤ H * ρ → τ / ρ ^ 2 / 2 ≤ mT P (τ / ρ ^ 2) x := fun P x hx hxH => by
    have b1 := (abs_le.1 (hw P _ hσ0.le x hx)).1
    have hx1 : x ≤ 1 := hxH.trans (hρ3.trans (min_le_left _ _))
    have b2 : x ^ (3/4:ℝ) ≤ 1 / (4 * (M0 + 1)) := by
      have c1 : x ^ (3/4:ℝ) ≤ x ^ (1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num)
      refine c1.trans ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
      exact hxH.trans (hρ3.trans (min_le_right _ _))
    have b3 : M0 * (τ / ρ ^ 2 * x ^ (3/4:ℝ)) ≤ τ / ρ ^ 2 / 4 := by
      calc _ ≤ (M0 + 1) * (τ / ρ ^ 2 * (1 / (4 * (M0 + 1)))) := by gcongr; linarith
        _ = _ := by field_simp
    unfold mT; nlinarith
  refine exclT L hP1 hP2 hk (by positivity) (by positivity) fun U hU => ?_
  rw [hσe]
  set σ := τ / ρ ^ 2 with hσ
  set κ := (τ * ρ ^ 2) ^ 2 / k ^ 2 with hκ
  have hκp : 0 < κ := by positivity
  have hκN : (N * ρ) ^ 2 ≤ κ := by
    rw [hκ, ← div_pow]
    gcongr
    rw [le_div_iff₀ hk]
    calc _ ≤ N * ρ * (τ / N * ρ) := by gcongr; exact hkρ.trans (by gcongr; exact min_le_right _ _)
      _ = _ := by field_simp
  have n1 := mT_nonneg P1 hP1 hσ0.le
  have n2 := mT_nonneg P2 hP2 hσ0.le
  have q1 := Q_chS P1 k (HR.P U)
  have q2 := Q_chS P2 k (HR.M U)
  have w1 := wq_nonneg n1 (wS P1 (HR.P U))
  have w2 := wq_nonneg n2 (wS P2 (HR.M U))
  have x1 := mul_nonneg hκp.le (nk2_nonneg k (HS.x (HR.P U)))
  have x2 := mul_nonneg hκp.le (nk2_nonneg k (HS.x (HR.M U)))
  have hEn := En_pos P1 P2 (v1 := 0) (v2 := 0) hk hκp w1 w2 hU (fun h _ => by
    refine wq_eq_zero (mT_bdd P1 σ) (fun x hx => ?_) (le_antisymm h w1)
    have a1 := hP1.V_nonneg x (le_of_lt hx)
    have a2 : 0 < P1.r x := div_pos (hP1.F1_pos x (le_of_lt hx)) P1.b_pos
    unfold mT; positivity)
  set En := Qr P1 k (chS P1 (HR.P U)) + Qr P2 k (chS P2 (HR.M U)) + (wq (mT P1 σ) (wS P1 (HR.P U)) + wq (mT P2 σ) (wS P2 (HR.M U))) +
    κ * (nk2 k (HS.x (HR.P U)) + nk2 k (HS.x (HR.M U))) with hEnd
  have D : SmD P1 P2 k σ κ 0 En (mT P1 σ) (mT P2 σ) (wS P1 (HR.P U)) (wS P2 (HR.M U)) U :=
    ⟨hk, hk1, hσ0, hκp, le_rfl, hEn.le, mT_bdd _ _, mT_bdd _ _, n1, n2, Eventually.of_forall fun x => by simp, Eventually.of_forall fun x => by simp,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨-, h2⟩ := hcore P1 P2 k σ κ 0 En _ _ _ _ U L.hb D ρ hρ hρ2 rfl hκN (by positivity) (hlow P1) (hlow P2)
  have h3 := (abs_le.1 h2).1
  have e1 : ELv P1 P2 k (mT P1 σ) (mT P2 σ) κ U = QtL P1 P2 k U + (wq (mT P1 σ) (wS P1 (HR.P U)) + wq (mT P2 σ) (wS P2 (HR.M U))) +
    κ * (nk2 k (HS.x (HR.P U)) + nk2 k (HS.x (HR.M U))) := by unfold ELv ESv QtL; ring
  rw [e1]
  linarith

end

end Tearing
