import Tearing.WL16
import Tearing.ThmB

/-! # Whole line: the constant-flux regime and large wavenumbers -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

variable {c C : ℝ}

/-- the rate `s` with `G(s) = x` -/
def sG (b k η x : ℝ) : ℝ := x ^ (4/5:ℝ) * (k * b) ^ (2/5:ℝ) * η ^ (3/5:ℝ)

theorem sG_pos {b k η x : ℝ} (hb : 0 < b) (hk : 0 < k) (hη : 0 < η) (hx : 0 < x) : 0 < sG b k η x := by unfold sG; positivity

theorem Gf_sG {b k η x : ℝ} (hb : 0 < b) (hk : 0 < k) (hη : 0 < η) (hx : 0 < x) : Gf b k η (sG b k η x) = x := by
  have hkb : 0 < k * b := by positivity
  rw [Gf_eq hb hk hη (sG_pos hb hk hη hx)]
  unfold sG
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hkb.le, ← Real.rpow_mul hη.le]
  have e1 : x ^ (4/5 * (5/4):ℝ) = x := by norm_num
  have e2 : (k * b) ^ (2/5 * (5/4):ℝ) * (k * b) ^ (-(1/2):ℝ) = 1 := by rw [← Real.rpow_add hkb]; norm_num
  have e3 : η ^ (3/5 * (5/4):ℝ) * η ^ (-(3/4):ℝ) = 1 := by rw [← Real.rpow_add hη]; norm_num
  rw [e1]
  calc _ = x * ((k * b) ^ (2/5 * (5/4):ℝ) * (k * b) ^ (-(1/2):ℝ)) * (η ^ (3/5 * (5/4):ℝ) * η ^ (-(3/4):ℝ)) := by ring
    _ = _ := by rw [e2, e3]; ring

/-- the constant-flux (FKR) rate with `Δ' = D₊ + D₋` -/
def gFL (P1 P2 : Prof c C) (k η : ℝ) : ℝ := sG P1.b k η (Dm P1 P2 k / C0)

theorem WW_T_le (P : Prof c C) (σ : ℝ) : ∀ x > 0, mT P σ x ≤ σ * P.r x + C := fun x hx => by
  unfold mT; linarith [(abs_le.1 (P.V_le (le_of_lt hx))).2]

set_option maxHeartbeats 1000000 in
/-- one scale `s` with `G(s) = x ≍ 1/k`: localisation of the spectrum -/
theorem cf_line (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {g1 g2 : ℝ} (hg1 : 0 < g1) (hg2 : 0 < g2) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 8) : ∃ ε > 0, ∃ M > 0,
    ∀ (P1 P2 : Prof c C) (F V r : ℝ → ℝ), LP F V r P1 P2 → ∀ k η x : ℝ, 0 < k → k ≤ kb → 0 < η → M * η ≤ k ^ 4 → g1 / k ≤ x → x ≤ g2 / k → Dm P1 P2 k ≤ C0 * x →
      (∀ z : ℂ, (1 + t) * sG P1.b k η x ≤ z.re → z ∈ (GcR F V k η).resolventSet) ∧
      (P1.Mono → P2.Mono → ∀ z : ℂ, (1 + t) * sG P1.b k η x ≤ z.re → z ∈ (GtR F V r k η).resolventSet) ∧
      (Dm P1 P2 k = C0 * x →
        (∃ γ : ℝ, (1 - t) * sG P1.b k η x ≤ γ ∧ (γ : ℂ) ∉ (GcR F V k η).resolventSet) ∧
        (P1.Mono → P2.Mono → ∃ γ : ℝ, (1 - t) * sG P1.b k η x ≤ γ ∧ (γ : ℂ) ∉ (GtR F V r k η).resolventSet)) := by
  have hC0 : 0 < C := by linarith
  have hC00 := C0_pos
  obtain ⟨M0, hM0, hw⟩ := weight_t hc hC
  obtain ⟨KE, hKE, -, h2⟩ := cf_apply hc hC kb hkb g1 g2 hg1 hg2
  have hKE0 : 0 < KE := by linarith
  obtain ⟨K, hK, hT⟩ := trial2 hc hC kb hkb hM0 hC0.le
  obtain ⟨K', hK', hT'⟩ := trial2C hc hC kb hkb (g := KE / g1) (g0 := g1 / kb) (by positivity) (by positivity)
  have hK0 : 0 < K := by linarith
  have hK'0 : 0 < K' := by linarith
  set t' := min t (1 / (100 * K' ^ 3)) with ht'
  have ht'0 : 0 < t' := lt_min ht (by positivity)
  obtain ⟨ω1, hω1, hT⟩ := hT (t / (16 * K)) (by positivity)
  set e' := min (t / (32 * K')) (t' / (4 * K' ^ 2)) with he'
  have he'0 : 0 < e' := lt_min (by positivity) (by positivity)
  have he'1 : e' ≤ 1 := (min_le_left _ _).trans (by rw [div_le_one (by positivity)]; linarith)
  obtain ⟨ω2, hω2, hT'⟩ := hT' e' he'0 he'1
  obtain ⟨M, hM, h3⟩ := h2 (min ω1 ω2) (lt_min hω1 hω2)
  refine ⟨1, one_pos, M, hM, fun P1 P2 F V r L k η x hk hkk hη hMk hx1 hx2 hDx => ?_⟩
  have hb := P1.b_pos
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
  set s := sG P1.b k η x with hs
  have hs0 : 0 < s := sG_pos hb hk hη hx0
  have hG : Gf P1.b k η s = x := Gf_sG hb hk hη hx0
  obtain ⟨a1, a2, a3⟩ := h3 P1 k η s hk hkk hη hMk hs0 (by rw [hG]; exact hx1) (by rw [hG]; exact hx2)
  obtain ⟨b1, -, -⟩ := h3 P2 k η s hk hkk hη hMk hs0 (by rw [← L.hb, hG]; exact hx1) (by rw [← L.hb, hG]; exact hx2)
  rw [← L.hb] at b1
  have hGe : s / η * (P1.b * k / √(s * η)) ^ (-(1/2):ℝ) = x := hG
  set a := P1.b * k / √(s * η) with had
  have hσ : 0 ≤ s / η := by positivity
  have hDsum : P1.D k + P2.D k = 2 * Dm P1 P2 k := by unfold Dm; ring
  -- constant resistivity
  obtain ⟨U', u1, u2, u3⟩ := hT' P1 P2 k (KE / k) (s / η) (s ^ 2 / k ^ 2) a a1 b1 L.hb (a2.trans (min_le_right _ _))
    (by rw [show 1 / (s / η * k) = η / (s * k) by field_simp]; exact a3.trans (min_le_right _ _))
    (by rw [hGe]
        calc KE / k = KE / g1 * (g1 / k) := by field_simp
          _ ≤ _ := by gcongr)
    (by rw [hGe]; refine le_trans ?_ hx1; gcongr)
  rw [hGe, hDsum] at u1; rw [hGe] at u2 u3
  have u4 := u3 (by have := (abs_le.1 u1).1; linarith)
  obtain ⟨U, -, -, w1, w2⟩ : ∃ U : HR, True ∧ True ∧ (P1.Mono → P2.Mono → |ELv P1 P2 k (mT P1 (s / η)) (mT P2 (s / η)) (s ^ 2 / k ^ 2) U + 2 * Dm P1 P2 k - 2 * C0 * x| ≤ t / (16 * K) * x) ∧
      (P1.Mono → P2.Mono → TrD P1 P2 k (s / η) (s ^ 2 / k ^ 2) (mT P1 (s / η)) (mT P2 (s / η)) P1.r P2.r (t / (16 * K)) K x U) := by
    by_cases hm : P1.Mono ∧ P2.Mono
    · obtain ⟨U, -, -, w1, w2⟩ := hT P1 P2 k (KE / k) (s / η) (s ^ 2 / k ^ 2) a _ _ _ _ a1 b1 L.hb (WW_T P1 hm.1 (s / η)) (WW_T P2 hm.2 (s / η))
        (hw P1 _ hσ) (hw P2 _ hσ) (WW_T_le P1 _) (WW_T_le P2 _) (a2.trans (min_le_left _ _))
      rw [hGe, hDsum] at w1; rw [hGe] at w2
      exact ⟨U, trivial, trivial, fun _ _ => w1, fun _ _ => w2 (by have := (abs_le.1 w1).1; linarith)⟩
    · exact ⟨0, trivial, trivial, fun h1 h2 => absurd ⟨h1, h2⟩ hm, fun h1 h2 => absurd ⟨h1, h2⟩ hm⟩
  refine ⟨u4.exclC L hη hs0 ht (by linarith) (min_le_left _ _), fun hP1 hP2 => (w2 hP1 hP2).exclT L hP1 hP2 hη hs0 ht ht1 le_rfl, fun hD => ⟨?_, fun hP1 hP2 => ?_⟩⟩
  · obtain ⟨γ, g1, g2⟩ := u4.existC L hη hs0 (by have := (abs_le.1 u1).2; rw [hD] at this; linarith) u2 ht'0 (min_le_right _ _) (min_le_right _ _)
    refine ⟨γ, le_trans ?_ g1, g2⟩
    gcongr; exact min_le_left _ _
  · obtain ⟨γ, g1, g2⟩ := (w2 hP1 hP2).existT L hP1 hP2 hη hs0 ht ht1 le_rfl (by have := (abs_le.1 (w1 hP1 hP2)).2; rw [hD] at this; linarith)
    exact ⟨γ, g1.le, g2⟩

/-- `γ ∼ γ_F` in both models, uniformly for `Mη ≤ k⁴`, `Δ'(k) ≥ 2d₀/k`, `k ≤ kb` -/
theorem FKR_line (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {d0 : ℝ} (hd0 : 0 < d0) {ε : ℝ} (hε : 0 < ε) : ∃ M > 0,
    ∀ (P1 P2 : Prof c C) (F V r : ℝ → ℝ), LP F V r P1 P2 → ∀ k η : ℝ, 0 < k → k ≤ kb → 0 < η → M * η ≤ k ^ 4 → d0 / k ≤ Dm P1 P2 k →
      |growth (GcR F V k η) - gFL P1 P2 k η| ≤ ε * gFL P1 P2 k η ∧
      (P1.Mono → P2.Mono → |growth (GtR F V r k η) - gFL P1 P2 k η| ≤ ε * gFL P1 P2 k η) := by
  have hC00 := C0_pos
  obtain ⟨KE, hKE, hEB⟩ := EB_of hc hC kb hkb
  have hKE0 : 0 < KE := by linarith
  set t := min ε (1 / 8) with ht
  have ht0 : 0 < t := lt_min hε (by norm_num)
  obtain ⟨-, -, M, hM, h⟩ := cf_line hc hC kb hkb (g1 := d0 / C0) (g2 := KE / C0) (by positivity) (by positivity) ht0 (min_le_right _ _)
  refine ⟨M, hM, fun P1 P2 F V r L k η hk hkk hη hMk hD => ?_⟩
  have hDp : 0 < Dm P1 P2 k := lt_of_lt_of_le (by positivity) hD
  have hDu : Dm P1 P2 k ≤ KE / k := by
    have a1 := (le_abs_self _).trans (hEB P1 k hk hkk).2.2
    have a2 := (le_abs_self _).trans (hEB P2 k hk hkk).2.2
    unfold Dm; linarith
  have hx : C0 * (Dm P1 P2 k / C0) = Dm P1 P2 k := by field_simp
  obtain ⟨p1, p2, p3⟩ := h P1 P2 F V r L k η (Dm P1 P2 k / C0) hk hkk hη hMk (by rw [div_right_comm]; gcongr) (by rw [div_right_comm]; gcongr) hx.ge
  obtain ⟨p4, p5⟩ := p3 hx.symm
  change ∀ z : ℂ, (1 + t) * gFL P1 P2 k η ≤ z.re → _ at p1
  have hg : 0 < gFL P1 P2 k η := sG_pos P1.b_pos hk hη (by positivity)
  have fin : ∀ y : ℝ, (1 - t) * gFL P1 P2 k η ≤ y → y ≤ (1 + t) * gFL P1 P2 k η → |y - gFL P1 P2 k η| ≤ ε * gFL P1 P2 k η := fun y h1 h2 => by
    have : t * gFL P1 P2 k η ≤ ε * gFL P1 P2 k η := by gcongr; exact min_le_left _ _
    rw [abs_le]; constructor <;> linarith
  have ht8 : t ≤ 1 / 8 := min_le_right _ _
  constructor
  · obtain ⟨γ, g1, g2⟩ := p4
    obtain ⟨b1, b2⟩ := growth_bounds (GcR F V k η) (B := (1 + t) * gFL P1 P2 k η) ((mul_pos (by linarith) hg).trans_le g1) g2 (fun z hz hz2 => by
      by_contra hcon; push Not at hcon; exact hz2 (p1 z hcon.le))
    exact fin _ (g1.trans b1) b2
  · intro hP1 hP2
    obtain ⟨γ, g1, g2⟩ := p5 hP1 hP2
    obtain ⟨b1, b2⟩ := growth_bounds (GtR F V r k η) (B := (1 + t) * gFL P1 P2 k η) ((mul_pos (by linarith) hg).trans_le g1) g2 (fun z hz hz2 => by
      by_contra hcon; push Not at hcon; exact hz2 (p2 hP1 hP2 z hcon.le))
    exact fin _ (g1.trans b1) b2

/-- `γ ≤ K (k^{-2/5}η^{3/5} + η^{3/5})` for `k⁴ ≥ Mη`, both models -/
theorem large_line (hc : 0 < c) (hC : 1 ≤ C) : ∃ K M : ℝ, 0 < K ∧ 0 < M ∧ ∀ (P1 P2 : Prof c C) (F V r : ℝ → ℝ), LP F V r P1 P2 → ∀ k η : ℝ, 0 < k → 0 < η → η ≤ 1 → M * η ≤ k ^ 4 →
      growth (GcR F V k η) ≤ K * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ) + η ^ (3/5:ℝ)) ∧
      (P1.Mono → P2.Mono → growth (GtR F V r k η) ≤ K * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ) + η ^ (3/5:ℝ))) := by
  have hC0 : 0 < C := by linarith
  have hC00 := C0_pos
  set kb := C + C ^ 2 with hkbd
  have hkb : 0 < kb := by positivity
  have hkb1 : 1 ≤ kb := by nlinarith
  obtain ⟨KE, hKE, hEB⟩ := EB_of hc hC kb hkb
  have hKE0 : 0 < KE := by linarith
  obtain ⟨-, -, M, hM, h⟩ := cf_line hc hC kb hkb (g1 := KE / C0) (g2 := KE / C0) (by positivity) (by positivity) (t := 1/8) (by norm_num) le_rfl
  set K3 := 2 * ((KE / C0) ^ (4/5:ℝ) * C ^ (2/5:ℝ)) with hK3
  have hK30 : 0 < K3 := by positivity
  refine ⟨K3 + 1, M, by positivity, hM, fun P1 P2 F V r L k η hk hη hη1 hMk => ?_⟩
  have p1 : 0 ≤ k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ) := by positivity
  have p2 : 0 ≤ η ^ (3/5:ℝ) := by positivity
  rcases le_or_gt k kb with hkk | hkk
  · have hDu : Dm P1 P2 k ≤ KE / k := by
      have a1 := (le_abs_self _).trans (hEB P1 k hk hkk).2.2
      have a2 := (le_abs_self _).trans (hEB P2 k hk hkk).2.2
      unfold Dm; linarith
    obtain ⟨q1, q2, -⟩ := h P1 P2 F V r L k η (KE / C0 / k) hk hkk hη hMk le_rfl le_rfl (hDu.trans (le_of_eq (by field_simp)))
    have hs : (1 + 1/8) * sG P1.b k η (KE / C0 / k) ≤ K3 * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ)) := by
      have : sG P1.b k η (KE / C0 / k) ≤ (KE / C0) ^ (4/5:ℝ) * C ^ (2/5:ℝ) * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ)) := by
        unfold sG
        calc _ ≤ (KE / C0 / k) ^ (4/5:ℝ) * (k * C) ^ (2/5:ℝ) * η ^ (3/5:ℝ) := by
              have := P1.b_pos; gcongr; exact P1.b_le
          _ = _ := by
            rw [Real.div_rpow (by positivity) hk.le, Real.mul_rpow hk.le hC0.le]
            have : k ^ (-(2/5):ℝ) = k ^ (2/5:ℝ) / k ^ (4/5:ℝ) := by rw [← Real.rpow_sub hk]; norm_num
            rw [this]; ring
      have h0 := sG_pos P1.b_pos hk hη (show 0 < KE / C0 / k by positivity)
      calc _ ≤ 2 * sG P1.b k η (KE / C0 / k) := by gcongr; norm_num
        _ ≤ 2 * ((KE / C0) ^ (4/5:ℝ) * C ^ (2/5:ℝ) * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ))) := by gcongr
        _ = _ := by rw [hK3]; ring
    have h0 := sG_pos P1.b_pos hk hη (show 0 < KE / C0 / k by positivity)
    have fin : K3 * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ)) ≤ (K3 + 1) * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ) + η ^ (3/5:ℝ)) := by
      nlinarith [mul_nonneg hK30.le p2]
    exact ⟨(growth_le (by positivity) fun z hz hz2 => by
        by_contra hcon; push Not at hcon; exact hz2 (q1 z hcon.le)).trans (hs.trans fin),
      fun hP1 hP2 => (growth_le (by positivity) fun z hz hz2 => by
        by_contra hcon; push Not at hcon; exact hz2 (q2 hP1 hP2 z hcon.le)).trans (hs.trans fin)⟩
  · have hk1 : C + C ^ 2 ≤ k ^ 2 := by nlinarith
    have hηη : η ≤ η ^ (3/5:ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge hη hη1 (show (3/5:ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
    have fin : η ≤ (K3 + 1) * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ) + η ^ (3/5:ℝ)) := by
      nlinarith [mul_nonneg hK30.le p2, mul_nonneg hK30.le p1]
    exact ⟨(growth_le hη.le fun z hz hz2 => by
        by_contra hcon; push Not at hcon; exact hz2 (largeC L hk hη hk1 z hcon.le)).trans fin,
      fun hP1 hP2 => (growth_le hη.le fun z hz hz2 => absurd (stableT L hP1 hP2 hk hη (by nlinarith) hz) hz2).trans fin⟩

end

end Tearing
