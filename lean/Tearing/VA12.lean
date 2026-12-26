import Tearing.VA11

/-! # Theorem D (a), constant resistivity: conclusion -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem excl_arith {K δ a N : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : 1 / K * (δ * a ^ 2 + N ^ 2) ≤ δ / (2 * K) * (a ^ 2 + N ^ 2)) : a = 0 ∧ N ^ 2 = 0 := by
  have h1 : 2 * (δ * a ^ 2 + N ^ 2) ≤ δ * (a ^ 2 + N ^ 2) := by
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * K by positivity)
    calc _ = 2 * K * (1 / K * (δ * a ^ 2 + N ^ 2)) := by field_simp
      _ ≤ _ := this
      _ = _ := by field_simp
  have h2 : δ * N ^ 2 ≤ 1 * N ^ 2 := by gcongr
  have h3 : 0 ≤ δ * a ^ 2 := by positivity
  have h4 := sq_nonneg N
  have h5 : δ * a ^ 2 = 0 := by linarith
  exact ⟨by simpa [hδ.ne'] using h5, by linarith⟩

set_option maxHeartbeats 1600000 in
/-- no spectrum with `Re z ≥ (1+ε)s` -/
theorem excl_c (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) : ∃ d1, 0 < d1 ∧ d1 ≤ 1 ∧
      ∀ (P : Prof c C) (k δ l η s : ℝ) (_ : TP P Ko Ki l0 1 k δ l), δ ≤ d1 → 0 < η → 0 < s → s / η = l / δ ^ 2 →
        s ^ 2 / k ^ 2 = (l * P.b * δ) ^ 2 → ∀ z : ℂ, (1 + ε) * s ≤ z.re → z ∈ (Gc P.F P.V k η).resolventSet := by
  obtain ⟨K1, d1, hK1, hd1, hd11, h1⟩ := ua_c hc hC hKo hKi hl0 hl01
  obtain ⟨K2, d2, hK2, hd2, -, h2⟩ := Pc_coer0 (l1 := 1) hc hC hl0
  obtain ⟨K3, d3, hK3, hd3, -, h3⟩ := E_pos hc hC hKo hKi hl0 hl01 (le_refl (0:ℝ)) hε hε1
  obtain ⟨d4, hd4, -, h4⟩ := NV2_norm (l1 := 1) hc hC hl0
  set V := K1 ^ 2 + K2 ^ 2 with hV
  have hV0 : 1 ≤ V := by nlinarith
  set d5 := l0 * ε / (2 * K3 * V) with hd5
  have hd50 : 0 < d5 := by positivity
  refine ⟨min (min d1 d2) (min (min d3 d4) d5), lt_min (lt_min hd1 hd2) (lt_min (lt_min hd3 hd4) hd50),
    (min_le_left _ _).trans ((min_le_left _ _).trans hd11), fun P k δ l η s h hδ1 hη hs e1 e2 z hz => ?_⟩
  have hδ := h.hδ
  have hb := P.b_pos
  have hlp := h.l_pos
  have hz0 : 0 < z.re := lt_of_lt_of_le (by positivity) hz
  rw [Gc_resolvent_iff P h.hk hη hz0]
  intro U hU
  obtain ⟨a1, -⟩ := h1 P k δ l h (hδ1.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ2 : δ ≤ d2 := hδ1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : δ ≤ d3 := hδ1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ4 : δ ≤ d4 := hδ1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ5 : δ ≤ d5 := hδ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hv := VP_const P (M0 := 0) hl0 le_rfl h.hk h.hk1 hδ hδ3 h.hl h.hl1
  obtain ⟨-, a2⟩ := h3 P k δ l _ _ _ h hv
  obtain ⟨α, Y, eU, hYA, a3⟩ := a2 U
  obtain ⟨-, a4, -⟩ := h2 P k δ l η s h.hk h.hk1 hδ hδ2 h.hl h.hl1 e1 e2 Y hYA
  obtain ⟨d, hd, hdY⟩ := h4 P k δ l h.hk h.hk1 hδ hδ4 h.hl h.hl1
  have hdY := hdY Y hYA
  set σ := l / δ ^ 2 with hσ
  set κ := (l * P.b * δ) ^ 2 with hκ
  have hσ0 : 0 < σ := by positivity
  have hκ0 : 0 < κ := by positivity
  have c3 : NV P k (fun _ => σ) κ Y ^ 2 = NV2 P k (fun _ => σ) κ Y := (NV_parts (P := P) (m := fun _ => σ) h.hk (fun _ _ => hσ0.le) hκ0.le Y).2.1
  set N := NV P k (fun _ => σ) κ Y with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hE := energy2 P (k := k) hη hz0 hU (θ := ε / 2) (by positivity)
  have hzn : (1 + ε) * s ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  -- the left side dominates
  have b1 : EV P k (fun _ => σ) κ U + ε * (κ * nk2 k (HH.x U)) ≤
      Qr P k (HH.p1 U) + Kin k z U + (1 - ε / 2) * (‖z‖ ^ 2 / (z.re * η)) * ‖wL P U‖ ^ 2 := by
    unfold EV Kin
    rw [wq_const]
    have q1 : σ ≤ (1 - ε / 2) * (‖z‖ ^ 2 / (z.re * η)) := by
      have r1 : (1 + ε) * σ ≤ ‖z‖ ^ 2 / (z.re * η) := by
        rw [le_div_iff₀ (by positivity), ← e1]
        calc (1 + ε) * (s / η) * (z.re * η) = (1 + ε) * s * z.re := by field_simp
          _ ≤ ‖z‖ * ‖z‖ := by gcongr; exact Complex.re_le_norm z
          _ = _ := by ring
      calc σ = 1 * σ := (one_mul _).symm
        _ ≤ ((1 - ε / 2) * (1 + ε)) * σ := by gcongr; nlinarith
        _ = (1 - ε / 2) * ((1 + ε) * σ) := by ring
        _ ≤ _ := by gcongr; linarith
    have q2 : (1 + ε) * κ ≤ ‖z‖ ^ 2 / k ^ 2 := by
      have hk := h.hk
      rw [← e2, ← mul_div_assoc]
      gcongr
      calc (1 + ε) * s ^ 2 ≤ ((1 + ε) * s) ^ 2 := by rw [mul_pow]; gcongr; nlinarith
        _ ≤ _ := by gcongr
    have q3 := mul_le_mul_of_nonneg_right q1 (sq_nonneg ‖wL P U‖)
    have q4 := mul_le_mul_of_nonneg_right q2 (nk2_nonneg k (HH.x U))
    linarith
  have b2 : ‖Vψ P U‖ ^ 2 ≤ 2 * V * (‖α‖ ^ 2 + N ^ 2) := by
    have : ‖Vψ P U‖ ≤ ‖α‖ * K1 + K2 * N := by
      have e : Vψ P U = α • Vψ P (UA h) + Vψ P Y := by
        rw [eU]; unfold Vψ; simp only [map_add, map_smul]
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]; gcongr
    calc _ ≤ (‖α‖ * K1 + K2 * N) ^ 2 := by gcongr
      _ ≤ _ := by rw [hV]; nlinarith [sq_nonneg (‖α‖ * K1 - K2 * N), sq_nonneg (‖α‖ * K2), sq_nonneg (K1 * N)]
  have b3 : η / (4 * (ε / 2) * z.re) * ‖Vψ P U‖ ^ 2 ≤ δ / (2 * K3) * (‖α‖ ^ 2 + N ^ 2) := by
    have q1 : η / (4 * (ε / 2) * z.re) ≤ δ ^ 2 / (2 * ε * l0) := by
      have : η = s * δ ^ 2 / l := by rw [hσ] at e1; field_simp at e1 ⊢; linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity), this]
      calc s * δ ^ 2 / l * (2 * ε * l0) ≤ s * δ ^ 2 / l * (2 * ε * l) := by gcongr; exact h.hl
        _ = δ ^ 2 * (2 * ε * s) := by field_simp
        _ ≤ δ ^ 2 * (4 * (ε / 2) * z.re) := by
          have : s ≤ z.re := by nlinarith
          have : 2 * ε * s ≤ 2 * ε * z.re := by gcongr
          nlinarith [sq_nonneg δ]
    calc _ ≤ δ ^ 2 / (2 * ε * l0) * (2 * V * (‖α‖ ^ 2 + N ^ 2)) := by gcongr
      _ = δ * (δ * V / (ε * l0)) * (‖α‖ ^ 2 + N ^ 2) := by field_simp
      _ ≤ δ * (1 / (2 * K3)) * (‖α‖ ^ 2 + N ^ 2) := by
        have : δ * V / (ε * l0) ≤ 1 / (2 * K3) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := mul_le_mul_of_nonneg_right hδ5 (show 0 ≤ V * (2 * K3) by positivity)
          rw [hd5] at this
          calc _ = δ * (V * (2 * K3)) := by ring
            _ ≤ _ := this
            _ = _ := by field_simp
        gcongr
      _ = _ := by ring
  rw [← c3] at a3
  have b4 : 1 / K3 * (δ * ‖α‖ ^ 2 + N ^ 2) ≤ δ / (2 * K3) * (‖α‖ ^ 2 + N ^ 2) := a3.trans (b1.trans (hE.trans b3))
  obtain ⟨b6, b7⟩ := excl_arith (by linarith) hδ h.hδ1 b4
  have b8 : ‖Y‖ ^ 2 ≤ 0 := by
    rw [← c3, b7] at hdY
    by_contra hcon
    push Not at hcon
    have := mul_pos hd hcon
    linarith
  have b9 : Y = 0 := by rw [← norm_eq_zero]; nlinarith [norm_nonneg Y]
  have b10 : α = 0 := norm_eq_zero.1 b6
  rw [eU, b9, b10, zero_smul, add_zero]

/-- the parameters written with `η` -/
def SD (P : Prof c C) (k η : ℝ) : ℝ := lam (1 / (P.D k * dl P.b k η)) * (k * P.b * dl P.b k η)

/-- **Theorem D (a)**, constant resistivity -/
theorem Da_c0 (hc : 0 < c) (hC : 1 ≤ C) {C1 : ℝ} (hC1 : 0 < C1) : ∃ ε0 > 0, ε0 ≤ 1 / 16 ∧ ∀ ε, 0 < ε → ε ≤ ε0 →
    ∃ d0 > 0, ∀ (P : Prof c C) (k η : ℝ), 0 < k → 0 < η → k ^ 4 ≤ C1 * η → η ≤ d0 * k → 0 < SD P k η ∧
      (∃ γ : ℝ, (1 - ε) * SD P k η ≤ γ ∧ γ ≤ (1 + ε) * SD P k η ∧ (γ : ℂ) ∉ (Gc P.F P.V k η).resolventSet) ∧
      ∀ z : ℂ, (1 + ε) * SD P k η ≤ z.re → z ∈ (Gc P.F P.V k η).resolventSet := by
  obtain ⟨Ko, Ki, l0, hKo, hKi, hl0, hl01, hg⟩ := glue hc hC hC1
  obtain ⟨ε0, hε0, hε02, hs⟩ := sc_sign hc hC hKo hKi hl0 hl01
  obtain ⟨K2, d2, hK2, hd2, -, h2⟩ := Pc_coer0 (l1 := 2) hc hC (half_pos hl0)
  obtain ⟨d4, hd4, -, h4⟩ := NV2_norm (l1 := 2) hc hC (half_pos hl0)
  obtain ⟨K6, d6, hK6, hd6, -, h6⟩ := ua_c hc hC hKo hKi hl0 hl01
  refine ⟨min ε0 (1 / 16), lt_min hε0 (by norm_num), min_le_right _ _, fun ε hε hε1 => ?_⟩
  have hε16 : ε ≤ 1 / 16 := hε1.trans (min_le_right _ _)
  obtain ⟨d1, hd1, -, hs⟩ := hs ε hε (hε1.trans (min_le_left _ _))
  obtain ⟨d3, hd3, -, hx⟩ := excl_c hc hC hKo hKi hl0 hl01 hε hε16
  obtain ⟨d0, hd0, hg⟩ := hg (min (min d1 d2) (min d3 (min d4 d6))) (lt_min (lt_min hd1 hd2) (lt_min hd3 (lt_min hd4 hd6)))
  refine ⟨d0, hd0, fun P k η hk hη hk4 hηk => ?_⟩
  obtain ⟨hT, hδ1, -⟩ := hg P k η hk hη hk4 hηk
  unfold SD
  set δ := dl P.b k η with hδd
  set l := lam (1 / (P.D k * δ)) with hld
  have hδ := hT.hδ; have hl := hT.l_pos; have hb := P.b_pos
  set s := l * (k * P.b * δ) with hsd
  have hs0 : 0 < s := by positivity
  obtain ⟨e1, e2⟩ := s_scale (l := l) hb hk hη
  rw [← hδd, ← hsd] at e1 e2
  have hδa : δ ≤ d1 := hδ1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδb : δ ≤ d2 := hδ1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδc : δ ≤ d3 := hδ1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδe : δ ≤ d4 := hδ1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨hs0, ?_, hx P k δ l η s hT hδc hη hs0 e1 e2⟩
  have hA0 : iA P (UA hT) ≠ 0 := by
    have q := (h6 P k δ l hT (hδ1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).2.2.2.2.2.1
    intro h0
    rw [h0, norm_zero] at q
    have : 0 < 1 / K6 := by positivity
    linarith
  have hs1 : 0 < (1 - ε) * s := mul_pos (by linarith) hs0
  obtain ⟨γ, hγ, hγ2⟩ := exists_real_eig' P hk hη hs1 (show (1 - ε) * s ≤ (1 + ε) * s by nlinarith) (iA P) (iA_J P)
    (Ua := (iA P (UA hT))⁻¹ • UA hT) (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hA0])
    (fun s' hs' => by
      set τ := s' / s with hτ
      have es : s' = τ * s := by rw [hτ]; field_simp
      have t1 : 1 - ε ≤ τ := by rw [hτ, le_div_iff₀ hs0]; exact hs'.1
      have t2 : τ ≤ 1 + ε := by rw [hτ, div_le_iff₀ hs0]; exact hs'.2
      have l1 : l0 / 2 ≤ τ * l := by nlinarith [hT.hl]
      have l2 : τ * l ≤ 2 := by nlinarith [hT.hl1]
      obtain ⟨d, hd, h5⟩ := h4 P k δ (τ * l) hk hT.hk1 hδ hδe l1 l2
      refine ⟨d / 4, by positivity, fun Y hY => ?_⟩
      have c0 := (h2 P k δ (τ * l) η s' hk hT.hk1 hδ hδb l1 l2
        (by rw [es, mul_div_assoc, e1]; ring) (by rw [es, mul_pow, mul_div_assoc, e2]; ring) Y hY).1
      have c1 := h5 Y hY
      linarith)
    (fun U hU hor => by
      have := hs P k δ l η s (-ε) hT hδa e1 e2 (Or.inr rfl) U hU (by
        intro W hW; have := hor W hW; rwa [show (1 + -ε) * s = (1 - ε) * s by ring])
      rw [show (1 + -ε) * s = (1 - ε) * s by ring] at this
      nlinarith)
    (fun U hU hor => by
      have := hs P k δ l η s ε hT hδa e1 e2 (Or.inl rfl) U hU hor
      exact nonneg_of_mul_nonneg_right this hε)
  exact ⟨γ, hγ.1, hγ.2, hγ2⟩

end

end Tearing
