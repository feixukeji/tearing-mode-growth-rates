import Tearing.LW3

/-! # Theorem D (c), transported resistivity: conclusion -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

variable {c C : ℝ}

/-- `ω_* = (b B⁻¹ ∫F'²)^{1/3}` -/
def Prof.om (P : Prof c C) : ℝ := (P.b / P.B * P.I2) ^ (1/3:ℝ)

theorem Prof.om_nonneg (P : Prof c C) : 0 ≤ P.om := by
  have := P.b_pos; have := P.B_pos; have := P.I2_nonneg
  unfold om; positivity

theorem Prof.om_cube (P : Prof c C) : P.om ^ 3 * (P.B / P.b) = P.I2 := by
  have h1 := P.b_pos; have h2 := P.B_pos; have h3 := P.I2_nonneg
  unfold om; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num; field_simp

theorem lw_up {β I K ρ ε W om : ℝ} (hβ : 0 < β) (hK : 0 < K) (hρ : 0 < ρ) (hε : 0 < ε) (hom : 0 ≤ om) (hI : om ^ 3 * β = I)
    (hW : om + ε < W) (hρ1 : ρ * (K * (1 + om ^ 3 + ε ^ 3)) < β * ε ^ 4)
    (h : W * ρ ^ 2 * (β - K * (ρ / W)) ≤ (ρ / W) ^ 2 * (I + K * (ρ / W))) : False := by
  have hWε : ε ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = ρ / ε := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have h1 : ρ / W ≤ u := by rw [hu]; gcongr
  have h2 : W ^ 3 * (β - K * u) ≤ I + K * u := by
    have h3 := mul_le_mul_of_nonneg_left h (show 0 ≤ W ^ 2 / ρ ^ 2 by positivity)
    have e1 : W ^ 2 / ρ ^ 2 * (W * ρ ^ 2 * (β - K * (ρ / W))) = W ^ 3 * (β - K * (ρ / W)) := by field_simp
    have e2 : W ^ 2 / ρ ^ 2 * ((ρ / W) ^ 2 * (I + K * (ρ / W))) = I + K * (ρ / W) := by field_simp
    rw [e1, e2] at h3
    have h4 : W ^ 3 * (β - K * u) ≤ W ^ 3 * (β - K * (ρ / W)) := by gcongr
    have h5 : K * (ρ / W) ≤ K * u := by gcongr
    linarith
  have h6 : K * u * (1 + om ^ 3 + ε ^ 3) < β * ε ^ 3 := by
    rw [hu, show K * (ρ / ε) * (1 + om ^ 3 + ε ^ 3) = ρ * (K * (1 + om ^ 3 + ε ^ 3)) / ε by ring, div_lt_iff₀ hε]
    linarith
  have h7 : om ^ 3 + ε ^ 3 ≤ W ^ 3 := by
    have : (om + ε) ^ 3 ≤ W ^ 3 := by gcongr
    have : 0 ≤ 3 * om ^ 2 * ε + 3 * om * ε ^ 2 := by positivity
    nlinarith
  have h8 : 0 ≤ β - K * u := by
    by_contra hcon
    push Not at hcon
    have : β * ε ^ 3 < K * u * ε ^ 3 := by have := pow_pos hε 3; nlinarith
    have : 0 ≤ K * u * (1 + om ^ 3) := by positivity
    nlinarith
  have h9 := mul_le_mul_of_nonneg_right h7 h8
  nlinarith

theorem lw_dn {β I K ρ ε W om k : ℝ} (hβ : 0 < β) (hK : 0 < K) (hρ : 0 < ρ) (hρ2 : ρ ≤ 1) (hε : 0 < ε) (hom : 0 ≤ om) (hI : om ^ 3 * β = I)
    (hW : W ≤ om - ε) (hWε : ε ≤ W) (hk0 : 0 < k) (hk : k ≤ ρ ^ 3) (hρ1 : ρ * (om ^ 2 + K * (1 + 1 / ε ^ 2)) < β * ε ^ 3) :
    k + W * ρ ^ 2 * β - (ρ / W) ^ 2 * I + K * (ρ / W) ^ 2 * (k + (ρ / W) ^ 2) < 0 := by
  have hW0 : 0 < W := by linarith
  have e : k + W * ρ ^ 2 * β - (ρ / W) ^ 2 * I + K * (ρ / W) ^ 2 * (k + (ρ / W) ^ 2) =
      (ρ / W) ^ 2 * (k / ρ ^ 2 * W ^ 2 + W ^ 3 * β - I + K * (k + (ρ / W) ^ 2)) := by field_simp
  rw [e]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  have h1 : k / ρ ^ 2 ≤ ρ := by rw [div_le_iff₀ (by positivity)]; linarith [show ρ * ρ ^ 2 = ρ ^ 3 by ring]
  have h2 : W ^ 2 ≤ om ^ 2 := by gcongr; linarith
  have h3 : k / ρ ^ 2 * W ^ 2 ≤ ρ * om ^ 2 := by gcongr
  have h4 : W ^ 3 + ε ^ 3 ≤ om ^ 3 := by
    have : (W + ε) ^ 3 ≤ om ^ 3 := by gcongr; linarith
    have : 0 ≤ 3 * W ^ 2 * ε + 3 * W * ε ^ 2 := by positivity
    nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 hβ.le
  have h6 : k + (ρ / W) ^ 2 ≤ ρ * (1 + 1 / ε ^ 2) := by
    have a1 : k ≤ ρ := hk.trans (by calc ρ ^ 3 ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ.le hρ2 (by norm_num)
                                      _ = ρ := pow_one ρ)
    have a2 : (ρ / W) ^ 2 ≤ ρ * (1 / ε ^ 2) := by
      calc _ ≤ (ρ / ε) ^ 2 := by gcongr
        _ = ρ ^ 2 * (1 / ε ^ 2) := by ring
        _ ≤ ρ ^ 1 * (1 / ε ^ 2) := by gcongr ?_ * _; exact pow_le_pow_of_le_one hρ.le hρ2 (by norm_num)
        _ = _ := by rw [pow_one]
    linarith
  have h7 : K * (k + (ρ / W) ^ 2) ≤ K * (ρ * (1 + 1 / ε ^ 2)) := by gcongr
  nlinarith

/-- **Theorem D (c)**, transported resistivity: `γ ~ ω_* (k²η)^{1/3}` as `k/η → 0`, uniformly for `η ≤ 1` -/
theorem Dc_transp (hc : 0 < c) (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) : ∃ d0 > 0, ∀ (P : Prof c C), P.Mono → ∀ k η : ℝ,
    0 < k → 0 < η → η ≤ 1 → k ≤ d0 * η →
      |growth (Gt P.F P.V P.r k η) - P.om * (k ^ 2 * η) ^ (1/3:ℝ)| ≤ ε * (k ^ 2 * η) ^ (1/3:ℝ) := by
  obtain ⟨K1, q0, hK1, hq0, h1⟩ := lw_low hc hC
  obtain ⟨K2, hK2, h2⟩ := trial_lw hc hC
  obtain ⟨Ko, k1, hKo, hk1, hk11, hO⟩ := outer_small hc hC
  have hC0 : 0 < C := by linarith
  set K := K1 + K2 with hK
  have hK0 : 0 < K := by linarith
  set Om := max 1 (C / c * (C ^ 2 / c)) with hOm
  have hOm1 : 1 ≤ Om := le_max_left _ _
  set e := ε / 2 with he
  have he0 : 0 < e := by positivity
  set β0 := c / C with hβ0
  have hβ00 : 0 < β0 := by positivity
  set A1 := K * (1 + Om ^ 3 + e ^ 3) with hA1
  set A2 := Om ^ 2 + K * (1 + 1 / e ^ 2) with hA2
  have hA10 : 0 < A1 := by positivity
  have hA20 : 0 < A2 := by positivity
  set ρ0 := min (min 1 k1) (min (min (e * q0) (e / (2 * K))) (min (β0 * e ^ 4 / (2 * A1)) (β0 * e ^ 3 / (2 * A2)))) with hρ0
  have hρ00 : 0 < ρ0 := lt_min (lt_min one_pos hk1) (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  refine ⟨ρ0 ^ 3, by positivity, fun P hP k η hk hη hη1 hkη => ?_⟩
  -- the small parameter
  set ρ := (k / η) ^ (1/3:ℝ) with hρd
  have hρ : 0 < ρ := by positivity
  have hρ3 : ρ ^ 3 = k / η := by rw [hρd, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hkr : k = ρ ^ 3 * η := by rw [hρ3]; field_simp
  have hg : (k ^ 2 * η) ^ (1/3:ℝ) = ρ ^ 2 * η := by
    have : k ^ 2 * η = (ρ ^ 2 * η) ^ 3 := by rw [hkr]; ring
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hρl : ρ ≤ ρ0 := by
    apply le_of_cube hρ00.le; rw [hρ3, div_le_iff₀ hη]; exact hkη
  have r1 : ρ ≤ 1 := hρl.trans ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : ρ ≤ k1 := hρl.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : ρ ≤ e * q0 := hρl.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have r4 : ρ ≤ e / (2 * K) := hρl.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have r5 : ρ ≤ β0 * e ^ 4 / (2 * A1) := hρl.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have r6 : ρ ≤ β0 * e ^ 3 / (2 * A2) := hρl.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hb := P.b_pos; have hB := P.B_pos
  set β := P.B / P.b with hβ
  have hβ1 : 0 < β := by positivity
  have hβ2 : β0 ≤ β := by rw [hβ0, hβ]; gcongr; exacts [P.B_ge, P.b_le]
  have hom := P.om_nonneg
  have hom3 := P.om_cube
  have hom1 : P.om ≤ Om := by
    by_contra hcon
    push Not at hcon
    have a1 : Om < P.om ^ 3 := by
      have : P.om ≤ P.om ^ 3 := le_self_pow₀ (hOm1.trans hcon.le) (by norm_num)
      linarith
    have a2 : P.om ^ 3 = P.b / P.B * P.I2 := by rw [← hom3]; field_simp
    have a3 : P.b / P.B * P.I2 ≤ C / c * (C ^ 2 / c) := by
      have := P.I2_nonneg
      gcongr; exacts [P.b_le, P.B_ge, P.I2_le]
    have := le_max_right 1 (C / c * (C ^ 2 / c))
    linarith
  have s1 : ρ * (K * (1 + P.om ^ 3 + e ^ 3)) < β * e ^ 4 := by
    calc _ ≤ ρ * A1 := by rw [hA1]; gcongr
      _ ≤ β0 * e ^ 4 / (2 * A1) * A1 := by gcongr
      _ = β0 * e ^ 4 / 2 := by field_simp
      _ ≤ β * e ^ 4 / 2 := by gcongr
      _ < _ := by have : 0 < β * e ^ 4 := by positivity
                  linarith
  have s2 : ρ * (P.om ^ 2 + K * (1 + 1 / e ^ 2)) < β * e ^ 3 := by
    calc _ ≤ ρ * A2 := by rw [hA2]; gcongr
      _ ≤ β0 * e ^ 3 / (2 * A2) * A2 := by gcongr
      _ = β0 * e ^ 3 / 2 := by field_simp
      _ ≤ β * e ^ 3 / 2 := by gcongr
      _ < _ := by have : 0 < β * e ^ 3 := by positivity
                  linarith
  have hkρ : k ≤ ρ ^ 3 := by
    rw [hkr]; exact mul_le_of_le_one_right (by positivity) hη1
  have hkk1 : k ≤ k1 := by
    refine hkρ.trans (le_trans ?_ r2)
    calc ρ ^ 3 ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ.le r1 (by norm_num)
      _ = ρ := pow_one ρ
  have hD := (hO P k hk hkk1).D_pos
  rw [hg]
  have hgp : 0 < ρ ^ 2 * η := by positivity
  have hq : ∀ W, 0 < W → k / (W * (ρ ^ 2 * η)) = ρ / W := fun W hW => by rw [hkr]; field_simp
  have hn : ∀ W, W * (ρ ^ 2 * η) / η = W * ρ ^ 2 := fun W => by field_simp
  -- upper bound
  have U1 : growth (Gt P.F P.V P.r k η) ≤ (P.om + e) * (ρ ^ 2 * η) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨U, hU, hE⟩ := growth_t_state P hP hk hη hD
    obtain ⟨γ, hγd⟩ : ∃ γ, γ = growth (Gt P.F P.V P.r k η) := ⟨_, rfl⟩
    rw [← hγd] at hcon hE
    obtain ⟨W, hWd⟩ : ∃ W, W = γ / (ρ ^ 2 * η) := ⟨_, rfl⟩
    have hWγ : γ = W * (ρ ^ 2 * η) := by rw [hWd]; field_simp
    have hW : P.om + e < W := by rw [hWd, lt_div_iff₀ hgp]; exact hcon
    have hW0 : 0 < W := by linarith
    have hγ0 : 0 < γ := by rw [hWγ]; positivity
    have hq1 : ρ / W ≤ q0 := by
      rw [div_le_iff₀ hW0]
      calc ρ ≤ e * q0 := r3
        _ ≤ W * q0 := by gcongr; linarith
        _ = _ := by ring
    have := h1 P hP k η γ hk hη hγ0 (by rw [hWγ, hq W hW0]; exact hq1) U hU hE.le
    rw [hWγ, hq W hW0, hn] at this
    refine lw_up hβ1 hK0 hρ he0 hom hom3 hW s1 ?_
    have hρW : 0 < ρ / W := by positivity
    have k1 : K1 ≤ K := by linarith
    calc _ ≤ W * ρ ^ 2 * (P.B / P.b - K1 * (ρ / W)) := by gcongr
      _ ≤ _ := this
      _ ≤ _ := by gcongr
  -- lower bound
  have U2 : (P.om - ε) * (ρ ^ 2 * η) ≤ growth (Gt P.F P.V P.r k η) := by
    rcases le_or_gt P.om ε with hs | hs
    · refine le_trans ?_ (growth_t_nonneg P hP hk hη)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hgp.le
    obtain ⟨W, hWd⟩ : ∃ W, W = P.om - e := ⟨_, rfl⟩
    have hWε : e ≤ W := by rw [hWd]; linarith
    have hW0 : 0 < W := by linarith
    have hs0 : 0 < W * (ρ ^ 2 * η) := by positivity
    have hqW := hq W hW0
    have hm1 : (k / (W * (ρ ^ 2 * η))) ^ 2 ≤ 1 / K2 := by
      rw [hqW]
      have a1 : ρ / W ≤ 1 / (2 * K) := by
        rw [div_le_iff₀ hW0]
        calc ρ ≤ e / (2 * K) := r4
          _ ≤ W / (2 * K) := by gcongr
          _ = _ := by ring
      calc _ ≤ (1 / (2 * K)) ^ 2 := by gcongr
        _ ≤ 1 / K2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by linarith)]
          nlinarith
    have hE := h2 P hP k η (W * (ρ ^ 2 * η)) hk hη hs0 (sq_nonneg _) hm1
    have hneg : EE P k η (W * (ρ ^ 2 * η)) (Ulw P hk (sq_nonneg (k / (W * (ρ ^ 2 * η))))) < 0 := by
      refine lt_of_le_of_lt hE ?_
      rw [hqW, hn]
      refine lt_of_le_of_lt ?_ (lw_dn (k := k) hβ1 hK0 hρ r1 he0 hom hom3 hWd.le hWε hk hkρ s2)
      have k2 : K2 ≤ K := by linarith
      gcongr
    have := growth_t_gt P hP hk hη hs0 hD (show HH.p0 (Ulw P hk _) = 1 by
      change H1.f (ekH hk) 0 = 1
      unfold ekH; rw [H1.ofR_f le_rfl]; simp) hneg
    refine le_trans ?_ this.le
    gcongr; rw [hWd]; linarith
  rw [abs_le]
  constructor
  · linarith
  · have : e * (ρ ^ 2 * η) ≤ ε * (ρ ^ 2 * η) := by gcongr; linarith
    linarith

end

end Tearing
