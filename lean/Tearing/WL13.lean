import Tearing.WL12
import Tearing.VA13

/-! # Whole line: growth rates at `k ≍ η^{1/4}` -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

variable {c C : ℝ}

/-- mean of the two half-line jumps -/
def Dm (P1 P2 : Prof c C) (k : ℝ) : ℝ := (P1.D k + P2.D k) / 2
/-- `B_e²` -/
def Be2 (P1 P2 : Prof c C) : ℝ := 2 * (P1.B ^ 2 * P2.B ^ 2) / (P1.B ^ 2 + P2.B ^ 2)

/-- `lam` at nearby parameters -/
theorem lam_unif (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ d > 0, ∀ x ∈ Icc 0 M, ∀ y ∈ Icc 0 M, |x - y| < d → |lam x - lam y| ≤ ε := by
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0:ℝ)) (b := M)).uniformContinuousOn_of_continuous (lam_cont.mono Icc_subset_Ici_self)) ε hε
  refine ⟨d, hd, fun x hx y hy h => ?_⟩
  have := hu x hx y hy (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at this; exact this.le

/-- parameters -/
theorem glueD (hc : 0 < c) (hC : 1 ≤ C) {c2 C1 : ℝ} (hc2 : 0 < c2) (hC1 : 0 < C1) : ∃ Ko Ki l0 c1, 1 ≤ Ko ∧ 1 ≤ Ki ∧ 0 < l0 ∧ l0 ≤ 1 ∧ 0 < c1 ∧
    ∀ ε > 0, ∀ d1 > 0, ∃ η0 > 0, ∀ (P1 P2 : Prof c C) (k η : ℝ), P1.b = P2.b → 0 < k → 0 < η → c2 * η ≤ k ^ 4 → k ^ 4 ≤ C1 * η → η ≤ η0 →
      0 < Dm P1 P2 k ∧ TQ P1 Ko Ki l0 1 k (dl P1.b k η) (lam (1 / (Dm P1 P2 k * dl P1.b k η))) ∧
      TQ P2 Ko Ki l0 1 k (dl P1.b k η) (lam (1 / (Dm P1 P2 k * dl P1.b k η))) ∧
      Hd (lam (1 / (Dm P1 P2 k * dl P1.b k η))) = 1 / (Dm P1 P2 k * dl P1.b k η) ∧
      dl P1.b k η ≤ d1 ∧ c1 * dl P1.b k η ≤ k ∧
      |lam (1 / (Dm P1 P2 k * dl P1.b k η)) - lam (Be2 P1 P2 * k / (P1.b ^ 2 * dl P1.b k η))| ≤ ε := by
  have hC0 : 0 < C := by linarith
  obtain ⟨Ko, k1, hKo, hk1, hk11, hO⟩ := outer_small hc hC
  set a := (C1 * C) ^ (1/3:ℝ) with ha
  have ha0 : 0 < a := by positivity
  have ha3 : a ^ 3 = C1 * C := by rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  set c1 := (c2 * c) ^ (1/3:ℝ) with hc1d
  have hc10 : 0 < c1 := by positivity
  have hc13 : c1 ^ 3 = c2 * c := by rw [hc1d, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hKo0 : 0 < Ko := by linarith
  have hM : 0 ≤ Ko * a := by positivity
  obtain ⟨q1, q2, q3⟩ := lam_spec hM
  obtain ⟨Ki, hKi, hI⟩ := inner_bounds q1 q2
  refine ⟨Ko, Ki, lam (Ko * a), c1, hKo, hKi, q1, q2, hc10, fun ε hε d1 hd1 => ?_⟩
  set R := C ^ 2 / c ^ 2 with hR
  have hR0 : 0 < R := by positivity
  set M := (Ko + R) * a with hMd
  have hM0 : 0 < M := by positivity
  obtain ⟨d, hd, hu⟩ := lam_unif M hε
  set k2 := min k1 (d / (2 * (Ko * Ko * R * a))) with hk2
  have hk20 : 0 < k2 := lt_min hk1 (by positivity)
  set d2 := min (min d1 1) (k2 / a) with hd2
  have hd20 : 0 < d2 := lt_min (lt_min hd1 one_pos) (by positivity)
  refine ⟨min 1 (c2 * c ^ 4 * d2 ^ 12), lt_min one_pos (by positivity), fun P1 P2 k η hbb hk hη hk4' hk4 hηk => ?_⟩
  have hb := P1.b_pos; have hbc := P1.b_ge; have hbC := P1.b_le
  set δ := dl P1.b k η with hδd
  have hδ : 0 < δ := dl_pos hb hk hη
  have hδ3 : δ ^ 3 = η / (k * P1.b) := dl_cube hb hk hη
  have hck : c1 * δ ≤ k := by
    apply le_of_cube hk.le
    rw [mul_pow, hc13, hδ3, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc c2 * c * η = c * (c2 * η) := by ring
      _ ≤ P1.b * k ^ 4 := by gcongr
      _ = _ := by ring
  have hδ2 : δ ≤ d2 := by
    by_contra hcon
    push Not at hcon
    have h1 := pow_lt_pow_left₀ hcon hd20.le (show 12 ≠ 0 by norm_num)
    have h2 : δ ^ 12 * (c2 * c ^ 4) ≤ η ^ 3 := by
      have e1 : δ ^ 12 * (k ^ 4 * P1.b ^ 4) = η ^ 4 := by
        calc _ = (δ ^ 3) ^ 4 * (k ^ 4 * P1.b ^ 4) := by ring
          _ = _ := by rw [hδ3]; field_simp
      have e2 : δ ^ 12 * (c2 * c ^ 4) * η ≤ η ^ 3 * η := by
        calc _ = δ ^ 12 * ((c2 * η) * c ^ 4) := by ring
          _ ≤ δ ^ 12 * (k ^ 4 * P1.b ^ 4) := by gcongr
          _ = _ := by rw [e1]; ring
      exact le_of_mul_le_mul_right e2 hη
    have h3 : η ^ 3 ≤ η := by
      have : η ≤ 1 := hηk.trans (min_le_left _ _)
      calc η ^ 3 ≤ η ^ 1 := pow_le_pow_of_le_one hη.le this (by norm_num)
        _ = η := pow_one _
    have h4 := hηk.trans (min_le_right _ _)
    have h5 : d2 ^ 12 * (c2 * c ^ 4) < δ ^ 12 * (c2 * c ^ 4) := by gcongr
    linarith
  have hka : k ≤ a * δ := by
    apply le_of_cube (by positivity)
    rw [mul_pow, ha3, hδ3, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc k ^ 3 * (k * P1.b) = k ^ 4 * P1.b := by ring
      _ ≤ (C1 * η) * C := by gcongr
      _ = _ := by ring
  have hkk2 : k ≤ k2 := by
    calc _ ≤ a * δ := hka
      _ ≤ a * (k2 / a) := by gcongr; exact hδ2.trans (min_le_right _ _)
      _ = k2 := by field_simp
  have hkk1 : k ≤ k1 := hkk2.trans (min_le_left _ _)
  have o1 := hO P1 k hk hkk1
  have o2 := hO P2 k hk hkk1
  have hD1 := o1.D_pos; have hD2 := o2.D_pos
  have hDm : 0 < Dm P1 P2 k := by unfold Dm; positivity
  have hDi : 1 / Dm P1 P2 k ≤ Ko * k := by
    have a1 := o1.D_inv; have a2 := o2.D_inv
    rw [div_le_iff₀ hD1] at a1; rw [div_le_iff₀ hD2] at a2
    rw [div_le_iff₀ hDm]; unfold Dm; linarith
  have hμ0 : 0 ≤ 1 / (Dm P1 P2 k * δ) := by positivity
  have hμ : 1 / (Dm P1 P2 k * δ) ≤ Ko * a := by
    calc _ = 1 / Dm P1 P2 k * (1 / δ) := by field_simp
      _ ≤ (Ko * (a * δ)) * (1 / δ) := by gcongr; exact hDi.trans (by gcongr)
      _ = _ := by field_simp
  obtain ⟨p1, p2, p3⟩ := lam_spec hμ0
  have hl : lam (Ko * a) ≤ lam (1 / (Dm P1 P2 k * δ)) := by
    by_contra hcon
    push Not at hcon
    have := @Hd_strictAnti (lam (1 / (Dm P1 P2 k * δ))) p1 (lam (Ko * a)) q1 hcon
    rw [p3, q3] at this; linarith
  have hδd1 : δ ≤ d1 := hδ2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ1 : δ ≤ 1 := hδ2.trans ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨hDm, ⟨hk, hkk1.trans hk11, hδ, hδ1, q1, hl, p2, hKo, hKi, o1, hI _ hl p2⟩, ⟨hk, hkk1.trans hk11, hδ, hδ1, q1, hl, p2, hKo, hKi, o2, hI _ hl p2⟩, p3, hδd1, hck, ?_⟩
  -- the parameter
  have hB1 := P1.B_pos; have hB2 := P2.B_pos; have hBC1 := P1.B_le; have hBC2 := P2.B_le
  have hBe : 0 < Be2 P1 P2 := by unfold Be2; positivity
  have hBeC : Be2 P1 P2 ≤ C ^ 2 := by
    unfold Be2
    rw [div_le_iff₀ (by positivity)]
    have t1 : P1.B ^ 2 ≤ C ^ 2 := by gcongr
    have t2 : P2.B ^ 2 ≤ C ^ 2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left t2 (sq_nonneg P1.B), mul_le_mul_of_nonneg_left t1 (sq_nonneg P2.B)]
  have hBb : Be2 P1 P2 / P1.b ^ 2 ≤ R := by rw [hR]; gcongr
  have hBb0 : 0 < Be2 P1 P2 / P1.b ^ 2 := by positivity
  have hAs : |Dm P1 P2 k - P1.b ^ 2 / (Be2 P1 P2 * k)| ≤ Ko := by
    have e : Dm P1 P2 k - P1.b ^ 2 / (Be2 P1 P2 * k) = ((P1.D k - P1.b ^ 2 / (P1.B ^ 2 * k)) + (P2.D k - P2.b ^ 2 / (P2.B ^ 2 * k))) / 2 := by
      unfold Dm Be2; rw [← hbb]; field_simp; ring
    rw [e, abs_div, abs_two, div_le_iff₀ two_pos]
    refine (abs_add_le _ _).trans ?_
    linarith [o1.D_asym, o2.D_asym]
  have e1 : 1 / (Dm P1 P2 k * δ) = 1 / Dm P1 P2 k / δ := by field_simp
  have e2 : Be2 P1 P2 * k / (P1.b ^ 2 * δ) = Be2 P1 P2 / P1.b ^ 2 * k / δ := by field_simp
  have m1 : 1 / (Dm P1 P2 k * δ) ≤ M := hμ.trans (by rw [hMd]; gcongr; linarith)
  have m2 : Be2 P1 P2 * k / (P1.b ^ 2 * δ) ≤ M := by
    rw [e2, div_le_iff₀ hδ]
    calc _ ≤ R * k := by gcongr
      _ ≤ (Ko + R) * (a * δ) := by gcongr; linarith
      _ = _ := by rw [hMd]; ring
  refine hu _ ⟨hμ0, m1⟩ _ ⟨by positivity, m2⟩ ?_
  rw [e1, e2, ← sub_div, abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
  have e3 : 1 / Dm P1 P2 k - Be2 P1 P2 / P1.b ^ 2 * k = -((Dm P1 P2 k - P1.b ^ 2 / (Be2 P1 P2 * k)) * (1 / Dm P1 P2 k) * (Be2 P1 P2 / P1.b ^ 2 * k)) := by
    field_simp; ring
  rw [e3, abs_neg, abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hDm), abs_of_pos (mul_pos hBb0 hk)]
  calc _ ≤ Ko * (Ko * k) * (R * k) := by gcongr
    _ ≤ Ko * (Ko * k) * (R * (a * δ)) := by gcongr
    _ = (Ko * Ko * R * a) * k * δ := by ring
    _ ≤ (Ko * Ko * R * a) * (d / (2 * (Ko * Ko * R * a))) * δ := by gcongr; exact hkk2.trans (min_le_right _ _)
    _ = d / 2 * δ := by field_simp
    _ < _ := by gcongr; linarith

variable {P1 P2 : Prof c C} {F V r : ℝ → ℝ}

/-- turning a two-sided localisation with small `t` into `|γ - λ g| ≤ ε g` -/
theorem loc_arith {γ l l' G t ε : ℝ} (hG : 0 ≤ G) (hl : 0 ≤ l) (hl1 : l ≤ 1) (h1 : (1 - t) * (l * G) ≤ γ) (h2 : γ ≤ (1 + t) * (l * G)) (ht : 0 ≤ t) (hte : t ≤ ε / 2)
    (hll : |l - l'| ≤ ε / 2) : |γ - l' * G| ≤ ε * G := by
  have a1 : l * G ≤ 1 * G := by gcongr
  have a2 : t * (l * G) ≤ ε / 2 * G := by
    calc _ ≤ t * (1 * G) := by gcongr
      _ ≤ _ := by rw [one_mul]; gcongr
  have a3 := mul_le_mul_of_nonneg_right (abs_le.1 hll).1 hG
  have a4 := mul_le_mul_of_nonneg_right (abs_le.1 hll).2 hG
  rw [abs_le]; constructor <;> linarith

/-- **Theorem 11.1**, growth rates for `c₂η ≤ k⁴ ≤ C₁η`, both models -/
theorem line_mid (hc : 0 < c) (hC : 1 ≤ C) {c2 C1 : ℝ} (hc2 : 0 < c2) (hC1 : 0 < C1) {ε : ℝ} (hε : 0 < ε) : ∃ η0 > 0,
    ∀ (P1 P2 : Prof c C) (F V r : ℝ → ℝ), LP F V r P1 P2 → ∀ k η : ℝ, 0 < k → 0 < η → c2 * η ≤ k ^ 4 → k ^ 4 ≤ C1 * η → η ≤ η0 →
      |growth (GcR F V k η) - lam (Be2 P1 P2 * k / (P1.b ^ 2 * dl P1.b k η)) * ((k * P1.b) ^ (2/3:ℝ) * η ^ (1/3:ℝ))| ≤ ε * ((k * P1.b) ^ (2/3:ℝ) * η ^ (1/3:ℝ)) ∧
      (P1.Mono → P2.Mono →
      |growth (GtR F V r k η) - lam (Be2 P1 P2 * k / (P1.b ^ 2 * dl P1.b k η)) * ((k * P1.b) ^ (2/3:ℝ) * η ^ (1/3:ℝ))| ≤ ε * ((k * P1.b) ^ (2/3:ℝ) * η ^ (1/3:ℝ))) := by
  obtain ⟨Ko, Ki, l0, c1, hKo, hKi, hl0, hl01, hc1, hg⟩ := glueD hc hC hc2 hC1
  obtain ⟨M0, hM0, hw⟩ := weight_t hc hC
  obtain ⟨K, hK, hT⟩ := trial1 hc hC hKo hKi hl0 hl01 hM0 hc1
  obtain ⟨K', hK', hT'⟩ := trial1C hc hC hKo hKi hl0 hl01 hc1
  have hK0 : 0 < K := by linarith
  have hK'0 : 0 < K' := by linarith
  set t := min (min (1/8) (ε / 2)) (1 / (100 * K' ^ 3)) with ht
  have ht0 : 0 < t := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have t1 : t ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : t ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : t ≤ 1 / (100 * K' ^ 3) := min_le_right _ _
  obtain ⟨d1, hd1, hT⟩ := hT (t / (16 * K)) (by positivity)
  set e' := min (t / (32 * K')) (t / (4 * K' ^ 2)) with he'
  obtain ⟨d2, hd2, hT'⟩ := hT' e' (lt_min (by positivity) (by positivity))
  obtain ⟨η0, hη0, hg⟩ := hg (ε / 2) (by positivity) (min d1 d2) (lt_min hd1 hd2)
  refine ⟨η0, hη0, fun P1 P2 F V r L k η hk hη hk1 hk2 hηk => ?_⟩
  obtain ⟨hDm, q1, q2, hH, hδ1, hck, hll⟩ := hg P1 P2 k η L.hb hk hη hk1 hk2 hηk
  have hb := P1.b_pos
  rw [← gC_eq hb hk hη]
  set δ := dl P1.b k η with hδd
  set l := lam (1 / (Dm P1 P2 k * δ)) with hld
  have hδ := q1.hδ; have hl := q1.l_pos
  have hD1 := q1.hO.D_pos; have hD2 := q2.hO.D_pos
  set s := l * (k * P1.b * δ) with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨e1, e2⟩ := s_scale (l := l) hb hk hη
  rw [← hδd, ← hs] at e1 e2
  have hα : P1.D k / Dm P1 P2 k + P2.D k / Dm P1 P2 k = 2 := by rw [← add_div]; unfold Dm; field_simp
  have hH1 : Hd l = P1.D k / Dm P1 P2 k / (P1.D k * δ) := by rw [hH]; field_simp
  have hH2 : Hd l = P2.D k / Dm P1 P2 k / (P2.D k * δ) := by rw [hH]; field_simp
  have hG : 0 ≤ k * P1.b * δ := by positivity
  have fin : ∀ γ : ℝ, (1 - t) * s ≤ γ → γ ≤ (1 + t) * s → |γ - lam (Be2 P1 P2 * k / (P1.b ^ 2 * δ)) * (k * P1.b * δ)| ≤ ε * (k * P1.b * δ) :=
    fun γ h1 h2 => loc_arith hG hl.le q1.hl1 h1 h2 ht0.le t2 hll
  have h1t : 0 < (1 - t) * s := mul_pos (by linarith) hs0
  constructor
  · obtain ⟨U, u1, u2, u3⟩ := hT' P1 P2 k δ l (s / η) (s ^ 2 / k ^ 2) _ _ q1 q2 L.hb hα (by positivity) (by positivity) hH1 hH2 e1 e2 hck (hδ1.trans (min_le_right _ _))
    have ex := u1.exclC L hη hs0 ht0 (by linarith) (min_le_left _ _)
    obtain ⟨γ, g1, g2⟩ := u1.existC L hη hs0 u2 u3 ht0 t3 (min_le_right _ _)
    have hγ0 := h1t.trans_le g1
    obtain ⟨b1, b2⟩ := growth_bounds (GcR F V k η) (B := (1 + t) * s) hγ0 g2 (fun z hz hz2 => by
      by_contra hcon; push Not at hcon; exact hz2 (ex z hcon.le))
    exact fin _ (g1.trans b1) b2
  · intro hP1 hP2
    have hσ : 0 ≤ s / η := by positivity
    obtain ⟨U, u1, u2, -⟩ := hT P1 P2 k δ l (s / η) (s ^ 2 / k ^ 2) _ _ _ _ _ _ q1 q2 L.hb hα (by positivity) (by positivity) hH1 hH2 e1 e2
      (WW_T P1 hP1 _) (WW_T P2 hP2 _) (hw P1 _ hσ) (hw P2 _ hσ) hck (hδ1.trans (min_le_left _ _))
    have ex := u1.exclT L hP1 hP2 hη hs0 ht0 t1 le_rfl
    obtain ⟨γ, g1, g2⟩ := u1.existT L hP1 hP2 hη hs0 ht0 t1 le_rfl (abs_le.1 u2).2
    have hγ0 := h1t.trans g1
    obtain ⟨b1, b2⟩ := growth_bounds (GtR F V r k η) (B := (1 + t) * s) hγ0 g2 (fun z hz hz2 => by
      by_contra hcon; push Not at hcon; exact hz2 (ex z hcon.le))
    exact fin _ (g1.le.trans b1) b2

end

end Tearing
