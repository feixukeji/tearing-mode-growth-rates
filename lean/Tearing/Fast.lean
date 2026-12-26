import Tearing.Max
import Tearing.Att

/-! # Theorem B from the regime bounds -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

theorem scale_mu {b B κ e : ℝ} (hb : 0 < b) (hκ : 0 < κ) (he : 0 < e) :
    B ^ 2 * (κ * e) / (b ^ 2 * dl b (κ * e) (e ^ 4)) = B ^ 2 * b ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ) := by
  have h1 : dl b (κ * e) (e ^ 4) = e * (κ * b) ^ (-(1/3):ℝ) := by
    unfold dl
    rw [show e ^ 4 / (κ * e * b) = e ^ 3 * (κ * b)⁻¹ by field_simp, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul he.le]; norm_num
  rw [h1, Real.mul_rpow hκ.le hb.le]
  have e1 : κ = κ ^ (4/3:ℝ) * κ ^ (-(1/3):ℝ) := by rw [← Real.rpow_add hκ]; norm_num
  have e2 : b ^ (-(5/3):ℝ) * (b ^ 2 * b ^ (-(1/3):ℝ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hb, ← Real.rpow_add hb]; norm_num
  rw [div_eq_iff (by positivity)]
  calc B ^ 2 * (κ * e) = B ^ 2 * (κ ^ (4/3:ℝ) * κ ^ (-(1/3):ℝ) * e) * 1 := by rw [← e1, mul_one]
    _ = B ^ 2 * (κ ^ (4/3:ℝ) * κ ^ (-(1/3):ℝ) * e) * (b ^ (-(5/3):ℝ) * (b ^ 2 * b ^ (-(1/3):ℝ))) := by rw [e2]
    _ = _ := by ring

theorem scale_g {b κ e : ℝ} (hb : 0 < b) (hκ : 0 < κ) (he : 0 < e) :
    (κ * e * b) ^ (2/3:ℝ) * (e ^ 4) ^ (1/3:ℝ) = (b * κ) ^ (2/3:ℝ) * e ^ 2 := by
  rw [show κ * e * b = (b * κ) * e by ring, Real.mul_rpow (by positivity) he.le, ← Real.rpow_natCast e 4, ← Real.rpow_mul he.le, mul_assoc,
    ← Real.rpow_add he, ← Real.rpow_natCast e 2]; norm_num

theorem Gam_sep {b B : ℝ} (hb : 0 < b) (hB : 0 < B) {κ1 κ2 ε : ℝ} (h1 : 0 < κ1) (hε : 0 < ε) :
    ∃ d > 0, ∀ κ ∈ Icc κ1 κ2, ε ≤ |κ - kapS b B| → Gam b B κ ≤ cS b B - d := by
  set A := Icc κ1 κ2 ∩ {κ | ε ≤ |κ - kapS b B|} with hA
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  rcases A.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun κ hκ h' => absurd (show κ ∈ A from ⟨hκ, h'⟩) (by rw [h]; exact notMem_empty _)⟩
  · obtain ⟨κm, hm, hmax⟩ := hAc.exists_isMaxOn h ((Gam_cont (B := B) hb).mono fun x hx => h1.trans_le hx.1.1)
    refine ⟨cS b B - Gam b B κm, ?_, fun κ hκ h' => ?_⟩
    · have := Gam_lt hb hB (h1.trans_le hm.1.1) (fun h0 => by have := hm.2; rw [mem_setOf_eq, h0, sub_self, abs_zero] at this; linarith)
      linarith
    · have : Gam b B κ ≤ Gam b B κm := hmax ⟨hκ, h'⟩
      linarith

theorem small_pow {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : ∃ x > 0, ∀ y, 0 < y → y ≤ x → y ^ a ≤ c :=
  ⟨c ^ (1 / a), by positivity, fun y hy h => by
    calc y ^ a ≤ (c ^ (1 / a)) ^ a := Real.rpow_le_rpow hy.le h ha.le
      _ = c := by rw [← Real.rpow_mul hc.le, one_div_mul_cancel ha.ne', Real.rpow_one]⟩

/-- the fastest mode, from the regime bounds -/
theorem fastest {g : ℝ → ℝ → ℝ} {b B : ℝ} (hb : 0 < b) (hB : 0 < B)
    (Ha : ∀ C1 > 0, ∀ ε > 0, ∃ d0 > 0, ∀ k η : ℝ, 0 < k → 0 < η → k ^ 4 ≤ C1 * η → η ≤ d0 * k →
      |g k η - lam (B ^ 2 * k / (b ^ 2 * dl b k η)) * ((k * b) ^ (2/3:ℝ) * η ^ (1/3:ℝ))| ≤ ε * ((k * b) ^ (2/3:ℝ) * η ^ (1/3:ℝ)))
    (Hs : ∀ M > 0, ∃ K, 0 < K ∧ ∀ k η : ℝ, 0 < k → 0 < η → k ≤ M * η → g k η ≤ K * η)
    (Hl : ∃ K M η0, 0 < K ∧ 0 < M ∧ 0 < η0 ∧ ∀ k η : ℝ, 0 < k → 0 < η → η ≤ η0 → M * η ≤ k ^ 4 →
      g k η ≤ K * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ) + η ^ (3/5:ℝ)))
    (Hatt : ∀ η > 0, ∀ k1 k2 : ℝ, 0 < k1 → (∃ k ∈ Icc k1 k2, 0 < g k η) → ∃ k0 ∈ Icc k1 k2, 0 < g k0 η ∧ ∀ k ∈ Icc k1 k2, g k η ≤ g k0 η)
    {ε : ℝ} (hε : 0 < ε) : ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 →
      (∃ k0 > 0, ∀ k > 0, g k η ≤ g k0 η) ∧
      ∀ k0 > 0, (∀ k > 0, g k η ≤ g k0 η) → |g k0 η - cS b B * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ) ∧
        |k0 - kapS b B * η ^ (1/4:ℝ)| ≤ ε * η ^ (1/4:ℝ) := by
  have hc := cS_pos hb hB
  have hkS := kapS_pos hb hB
  set c := cS b B with hcd
  set κS := kapS b B with hκS
  obtain ⟨K, M, η3, hK, hM, hη3, hl⟩ := Hl
  -- cut-offs
  obtain ⟨x1, hx1, hx1'⟩ := small_pow (a := 2/3) (by norm_num) (show 0 < c / 8 by positivity)
  obtain ⟨x2, hx2, hx2'⟩ := small_pow (a := 2/5) (by norm_num) (show 0 < c / (8 * K) by positivity)
  set κ1 := min (κS / 2) (x1 / b) with hκ1
  have hκ10 : 0 < κ1 := lt_min (by positivity) (by positivity)
  set κ2 := max (max (2 * κS) (1 / x2)) (max 1 M) with hκ2
  have k21 : 2 * κS ≤ κ2 := (le_max_left _ _).trans (le_max_left _ _)
  have k22 : 1 / x2 ≤ κ2 := (le_max_right _ _).trans (le_max_left _ _)
  have k23 : 1 ≤ κ2 := (le_max_left _ _).trans (le_max_right _ _)
  have k24 : M ≤ κ2 := (le_max_right _ _).trans (le_max_right _ _)
  have hκ20 : 0 < κ2 := by linarith
  obtain ⟨d, hd, hsep⟩ := Gam_sep (κ1 := κ1) (κ2 := κ2) hb hB hκ10 hε
  set d' := min d (min ε c) with hd'
  have hd'0 : 0 < d' := lt_min hd (lt_min hε hc)
  have d1 : d' ≤ d := min_le_left _ _
  have d2 : d' ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : d' ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  set L := (b * κ2) ^ (2/3:ℝ) with hL
  have hL0 : 0 < L := by positivity
  set ε1 := min 1 (d' / (4 * L)) with hε1
  have hε10 : 0 < ε1 := lt_min one_pos (by positivity)
  obtain ⟨d0, hd0, ha⟩ := Ha (κ2 ^ 4) (by positivity) ε1 hε10
  obtain ⟨K1, hK1, hs⟩ := Hs (1 / d0) (by positivity)
  obtain ⟨x3, hx3, hx3'⟩ := small_pow (a := 3) (by norm_num) (show 0 < d0 * κ1 by positivity)
  obtain ⟨x4, hx4, hx4'⟩ := small_pow (a := 2) (by norm_num) (show 0 < c / (4 * K1) by positivity)
  obtain ⟨x5, hx5, hx5'⟩ := small_pow (a := 2/5) (by norm_num) (show 0 < c / (8 * K) by positivity)
  obtain ⟨x6, hx6, hx6'⟩ := small_pow (a := 4) (by norm_num) hη3
  set e0 := min (min x3 x4) (min x5 x6) with he0
  have he00 : 0 < e0 := lt_min (lt_min hx3 hx4) (lt_min hx5 hx6)
  refine ⟨e0 ^ 4, by positivity, fun η hη hηe => ?_⟩
  obtain ⟨e, hed⟩ : ∃ e, e = η ^ (1/4:ℝ) := ⟨_, rfl⟩
  have he : 0 < e := by rw [hed]; positivity
  have hη4 : η = e ^ 4 := by rw [hed, ← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num
  have hη2 : η ^ (1/2:ℝ) = e ^ 2 := by rw [hed, ← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num
  have hle : e ≤ e0 := by
    by_contra h; push Not at h
    have := pow_lt_pow_left₀ h he00.le (show 4 ≠ 0 by norm_num)
    rw [← hη4] at this; linarith
  have b3 : e ^ 3 ≤ d0 * κ1 := by have := hx3' e he (hle.trans ((min_le_left _ _).trans (min_le_left _ _))); exact_mod_cast this
  have b4 : e ^ 2 ≤ c / (4 * K1) := by have := hx4' e he (hle.trans ((min_le_left _ _).trans (min_le_right _ _))); exact_mod_cast this
  have b5 : e ^ (2/5:ℝ) ≤ c / (8 * K) := hx5' e he (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have b6 : e ^ 4 ≤ η3 := by have := hx6' e he (hle.trans ((min_le_right _ _).trans (min_le_right _ _))); exact_mod_cast this
  rw [hη2, ← hed, hη4]
  have he2 : 0 < e ^ 2 := by positivity
  -- middle range
  have mid : ∀ κ, κ1 ≤ κ → κ ≤ κ2 → |g (κ * e) (e ^ 4) - Gam b B κ * e ^ 2| ≤ d' / 4 * e ^ 2 := by
    intro κ h1 h2
    have hκ : 0 < κ := hκ10.trans_le h1
    have := ha (κ * e) (e ^ 4) (by positivity) (by positivity) (by rw [mul_pow]; gcongr) (by
      calc e ^ 4 = e ^ 3 * e := by ring
        _ ≤ d0 * κ1 * e := by gcongr
        _ ≤ d0 * κ * e := by gcongr
        _ = _ := by ring)
    rw [scale_mu hb hκ he, scale_g hb hκ he] at this
    have e1 : lam (B ^ 2 * b ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ)) * ((b * κ) ^ (2/3:ℝ) * e ^ 2) = Gam b B κ * e ^ 2 := by unfold Gam; ring
    rw [e1] at this
    refine this.trans ?_
    calc _ ≤ d' / (4 * L) * (L * e ^ 2) := by
          gcongr
          · exact min_le_right _ _
          · rw [hL]; gcongr
      _ = _ := by field_simp
  -- small wavenumbers
  have low : ∀ κ, 0 < κ → κ ≤ κ1 → g (κ * e) (e ^ 4) ≤ c / 4 * e ^ 2 := by
    intro κ hκ h1
    rcases le_or_gt (e ^ 4) (d0 * (κ * e)) with h | h
    · have hκ2' : κ ≤ κ2 := h1.trans ((min_le_left _ _).trans (by linarith))
      have := (abs_le.1 (ha (κ * e) (e ^ 4) (by positivity) (by positivity) (by rw [mul_pow]; gcongr) h)).2
      rw [scale_g hb hκ he] at this
      have l1 := (lam_spec (show 0 ≤ B ^ 2 * (κ * e) / (b ^ 2 * dl b (κ * e) (e ^ 4)) by
        have := dl_pos hb (show 0 < κ * e by positivity) (show 0 < e ^ 4 by positivity); positivity)).2.1
      have l2 : (b * κ) ^ (2/3:ℝ) ≤ c / 8 := hx1' _ (by positivity) (by
        calc b * κ ≤ b * (x1 / b) := by gcongr; exact h1.trans (min_le_right _ _)
          _ = x1 := by field_simp)
      set l := lam (B ^ 2 * (κ * e) / (b ^ 2 * dl b (κ * e) (e ^ 4)))
      have q : 0 ≤ (b * κ) ^ (2/3:ℝ) * e ^ 2 := by positivity
      calc _ ≤ l * ((b * κ) ^ (2/3:ℝ) * e ^ 2) + ε1 * ((b * κ) ^ (2/3:ℝ) * e ^ 2) := by linarith
        _ ≤ 1 * ((b * κ) ^ (2/3:ℝ) * e ^ 2) + 1 * ((b * κ) ^ (2/3:ℝ) * e ^ 2) := by gcongr; exact min_le_left _ _
        _ = 2 * (b * κ) ^ (2/3:ℝ) * e ^ 2 := by ring
        _ ≤ 2 * (c / 8) * e ^ 2 := by gcongr
        _ = _ := by ring
    · refine (hs (κ * e) (e ^ 4) (by positivity) (by positivity) ?_).trans ?_
      · rw [one_div, inv_mul_eq_div, le_div_iff₀ hd0]; linarith
      · calc K1 * e ^ 4 = K1 * e ^ 2 * e ^ 2 := by ring
          _ ≤ K1 * (c / (4 * K1)) * e ^ 2 := by gcongr
          _ = _ := by field_simp
  -- large wavenumbers
  have high : ∀ κ, κ2 ≤ κ → g (κ * e) (e ^ 4) ≤ c / 4 * e ^ 2 := by
    intro κ h1
    have hκ : 0 < κ := hκ20.trans_le h1
    have hκ1 : 1 ≤ κ := k23.trans h1
    refine (hl (κ * e) (e ^ 4) (by positivity) (by positivity) b6 ?_).trans ?_
    · rw [mul_pow]
      gcongr
      calc M ≤ κ := k24.trans h1
        _ ≤ κ ^ 4 := le_self_pow₀ hκ1 (by norm_num)
    · have e1 : (κ * e) ^ (-(2/5):ℝ) * (e ^ 4) ^ (3/5:ℝ) = κ ^ (-(2/5):ℝ) * e ^ 2 := by
        rw [Real.mul_rpow hκ.le he.le, ← Real.rpow_natCast e 4, ← Real.rpow_mul he.le, mul_assoc, ← Real.rpow_add he, ← Real.rpow_natCast e 2]; norm_num
      have e2 : (e ^ 4) ^ (3/5:ℝ) = e ^ (2/5:ℝ) * e ^ 2 := by
        rw [← Real.rpow_natCast e 4, ← Real.rpow_mul he.le, ← Real.rpow_natCast e 2, ← Real.rpow_add he]; norm_num
      have e3 : κ ^ (-(2/5):ℝ) ≤ c / (8 * K) := by
        have := hx2' κ⁻¹ (by positivity) (by
          rw [inv_le_comm₀ hκ hx2, ← one_div]; exact k22.trans h1)
        rwa [Real.inv_rpow hκ.le, ← Real.rpow_neg hκ.le] at this
      rw [e1, e2]
      calc _ ≤ K * (c / (8 * K) * e ^ 2 + c / (8 * K) * e ^ 2) := by gcongr
        _ = _ := by field_simp; norm_num
  have hin : κ1 ≤ κS ∧ κS ≤ κ2 := ⟨(min_le_left _ _).trans (by linarith), by linarith⟩
  have top : (c - d' / 4) * e ^ 2 ≤ g (κS * e) (e ^ 4) := by
    have := (abs_le.1 (mid κS hin.1 hin.2)).1
    rw [Gam_kapS hb hB] at this; linarith
  have hgt : c / 4 * e ^ 2 < (c - d' / 4) * e ^ 2 := by gcongr; linarith
  have hκ : ∀ k, k = k / e * e := fun k => by field_simp
  refine ⟨?_, fun k0 hk0 hmax => ?_⟩
  · obtain ⟨k0, hk0, -, hmax⟩ := Hatt (e ^ 4) (by positivity) (κ1 * e) (κ2 * e) (by positivity)
      ⟨κS * e, ⟨by gcongr; exact hin.1, by gcongr; exact hin.2⟩, lt_of_lt_of_le (lt_trans (by positivity) hgt) top⟩
    refine ⟨k0, lt_of_lt_of_le (by positivity) hk0.1, fun k hk => ?_⟩
    have hS := hmax (κS * e) ⟨by gcongr; exact hin.1, by gcongr; exact hin.2⟩
    rcases le_or_gt (κ1 * e) k with h1 | h1
    · rcases le_or_gt k (κ2 * e) with h2 | h2
      · exact hmax k ⟨h1, h2⟩
      · have := high (k / e) (by rw [le_div_iff₀ he]; exact h2.le)
        rw [← hκ k] at this; linarith
    · have := low (k / e) (by positivity) (by rw [div_le_iff₀ he]; exact h1.le)
      rw [← hκ k] at this; linarith
  · obtain ⟨κ, hκd⟩ : ∃ κ, κ = k0 / e := ⟨_, rfl⟩
    have hk0e : k0 = κ * e := by rw [hκd]; exact hκ k0
    have hκ0 : 0 < κ := by rw [hκd]; positivity
    have hS := hmax (κS * e) (by positivity)
    rw [hk0e] at hS ⊢
    have h1 : κ1 ≤ κ := by
      by_contra hcon; push Not at hcon
      have := low κ hκ0 hcon.le; linarith
    have h2 : κ ≤ κ2 := by
      by_contra hcon; push Not at hcon
      have := high κ hcon.le; linarith
    have hm := abs_le.1 (mid κ h1 h2)
    have hGc : Gam b B κ ≤ c := by
      rcases eq_or_ne κ κS with h | h
      · rw [h, Gam_kapS hb hB]
      · exact (Gam_lt hb hB hκ0 h).le
    have hGc2 : Gam b B κ * e ^ 2 ≤ c * e ^ 2 := by gcongr
    have hdε : d' / 4 * e ^ 2 ≤ ε * e ^ 2 := by gcongr; linarith
    have hp : 0 < d' * e ^ 2 := by positivity
    refine ⟨by rw [abs_le]; constructor <;> linarith, ?_⟩
    rw [← sub_mul, abs_mul, abs_of_pos he]
    gcongr
    by_contra hcon; push Not at hcon
    have h3 := mul_le_mul_of_nonneg_right (hsep κ ⟨h1, h2⟩ hcon.le) he2.le
    have h4 := mul_le_mul_of_nonneg_right d1 he2.le
    linarith

end

end Tearing
