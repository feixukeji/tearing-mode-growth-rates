import Tearing.Fast
import Tearing.Loc2

/-! # Theorem B for both models, and Theorem D (d) -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem growth_le {E : Type*} [AddCommGroup E] [Module ℂ E] {G : E →ₗ.[ℂ] E} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ z : ℂ, 0 < z.re → z ∉ G.resolventSet → z.re ≤ R) : growth G ≤ R := by
  refine Real.sSup_le ?_ hR
  rintro x ⟨z, hz, hz1, rfl⟩; exact h z hz1 hz

theorem D_neg_large (P : Prof c C) {k : ℝ} (hk : C + 1 ≤ k) : P.D k < 0 := by
  have hC := P.C_pos
  exact P.D_neg (M := C) (by linarith) (fun x hx => (le_abs_self _).trans (P.V_le hx)) (by nlinarith)

/-- `γ ≤ K k^{-2/5} η^{3/5}` for `k⁴ ≥ Mη`, transported resistivity -/
theorem large_t (hc : 0 < c) (hC : 1 ≤ C) : ∃ K M, 0 < K ∧ 0 < M ∧ ∀ (P : Prof c C), P.Mono → ∀ k η : ℝ, 0 < k → 0 < η →
    M * η ≤ k ^ 4 → growth (Gt P.F P.V P.r k η) ≤ K * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ)) := by
  have hC0 : 0 < C := by linarith
  have hC00 := C0_pos
  obtain ⟨K1, hK1, h1⟩ := mt_cf hc hC (C + 1) (by linarith)
  obtain ⟨KE, hKE, hEB⟩ := EB_of hc hC (C + 1) (by linarith)
  set g := 2 * KE / C0 with hg
  have hg0 : 0 < g := by positivity
  obtain ⟨K2, hK2, hE2, h2⟩ := cf_apply hc hC (C + 1) (by linarith) g g hg0 hg0
  obtain ⟨M, hM, h3⟩ := h2 (C0 / (4 * K1)) (by positivity)
  refine ⟨g ^ (4/5:ℝ) * C ^ (2/5:ℝ), M, by positivity, hM, fun P hP k η hk hη hMk => ?_⟩
  rcases le_or_gt (C + 1) k with hkb | hkb
  · rw [(growth_t P hP hk hη).1 (D_neg_large P hkb).le]; positivity
  rcases le_or_gt (P.D k) 0 with hD | hD
  · rw [(growth_t P hP hk hη).1 hD]; positivity
  have hb := P.b_pos
  set s := (g / k) ^ (4/5:ℝ) * (k * P.b) ^ (2/5:ℝ) * η ^ (3/5:ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hG : Gf P.b k η s = g / k := by
    rw [Gf_eq hb hk hη hs0, hs, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have e1 : (k * P.b) ^ (2/5 * (5/4):ℝ) * (k * P.b) ^ (-(1/2):ℝ) = 1 := by rw [← Real.rpow_add (by positivity)]; norm_num
    have e2 : η ^ (3/5 * (5/4):ℝ) * η ^ (-(3/4):ℝ) = 1 := by rw [← Real.rpow_add hη]; norm_num
    have e3 : (g / k) ^ (4/5 * (5/4):ℝ) = g / k := by norm_num
    rw [e3]
    calc _ = g / k * ((k * P.b) ^ (2/5 * (5/4):ℝ) * (k * P.b) ^ (-(1/2):ℝ)) * (η ^ (3/5 * (5/4):ℝ) * η ^ (-(3/4):ℝ)) := by ring
      _ = _ := by rw [e1, e2]; ring
  obtain ⟨a1, a2, -⟩ := h3 P k η s hk hkb.le hη hMk hs0 hG.ge hG.le
  have h4 := (abs_le.1 (h1 P hP k _ η s hη hs0 a1)).1
  rw [hG] at h4
  have h5 : K1 * (g / k) * omR (K2 / k) (s / η) (P.b * k / √(s * η)) ≤ K1 * (g / k) * (C0 / (4 * K1)) := by gcongr
  have h6 : K1 * (g / k) * (C0 / (4 * K1)) = KE / k / 2 := by rw [hg]; field_simp; norm_num
  have h7 : g / k * C0 = 2 * (KE / k) := by rw [hg]; field_simp
  have h8 := (le_abs_self _).trans (hEB P k hk hkb.le).2.2
  have h9 : 0 < KE / k := by positivity
  have hm : 0 < mt P k η s := by linarith
  obtain ⟨b1, b2, -⟩ := (growth_t P hP hk hη).2 hD
  have hle : growth (Gt P.F P.V P.r k η) ≤ s := by
    by_contra hcon
    push Not at hcon
    have : mt P k η s < mt P k η (growth (Gt P.F P.V P.r k η)) := mt_strictMono P hP hk hη hs0 b1 hcon
    rw [b2] at this; linarith
  refine hle.trans ?_
  have e1 : s = g ^ (4/5:ℝ) * P.b ^ (2/5:ℝ) * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ)) := by
    rw [hs, Real.div_rpow hg0.le hk.le, Real.mul_rpow hk.le hb.le]
    have : k ^ (-(2/5):ℝ) = k ^ (2/5:ℝ) / k ^ (4/5:ℝ) := by rw [← Real.rpow_sub hk]; norm_num
    rw [this]; ring
  rw [e1]; gcongr; exact P.b_le

/-- `kD(k)` is bounded below on `(0,k₀]`, `k₀ < k_c` -/
theorem kD_low (P : Prof c C) {k0 : ℝ} (hk0 : 0 < k0) (hD : 0 < P.D k0) : ∃ d0 > 0, ∀ k, 0 < k → k ≤ k0 → d0 / k ≤ P.D k := by
  obtain ⟨Ko, k1, hKo, hk1, hk11, hO⟩ := outer_small P.c_pos P.C_ge
  have hb := P.b_pos; have hB := P.B_pos
  have hKo0 : 0 < Ko := by linarith
  set k2 := min k1 (P.b ^ 2 / (P.B ^ 2 * (2 * Ko))) with hk2
  have hk20 : 0 < k2 := lt_min hk1 (by positivity)
  refine ⟨min (P.b ^ 2 / P.B ^ 2 / 2) (k2 * P.D k0), lt_min (by positivity) (by positivity), fun k hk hkk => ?_⟩
  rcases le_or_gt k k2 with h | h
  · have h1 := (abs_le.1 (hO P k hk (h.trans (min_le_left _ _))).D_asym).1
    have h2 : Ko ≤ P.b ^ 2 / P.B ^ 2 / 2 / k := by
      rw [le_div_iff₀ hk]
      calc Ko * k ≤ Ko * (P.b ^ 2 / (P.B ^ 2 * (2 * Ko))) := by gcongr; exact h.trans (min_le_right _ _)
        _ = _ := by field_simp
    have h3 : P.b ^ 2 / (P.B ^ 2 * k) = P.b ^ 2 / P.B ^ 2 / 2 / k + P.b ^ 2 / P.B ^ 2 / 2 / k := by field_simp; norm_num
    calc _ ≤ P.b ^ 2 / P.B ^ 2 / 2 / k := by gcongr; exact min_le_left _ _
      _ ≤ _ := by linarith
  · have h1 : P.D k0 ≤ P.D k := P.D_strictAnti.antitoneOn (show k ∈ Ioi (0:ℝ) from hk) (show k0 ∈ Ioi (0:ℝ) from hk0) hkk
    calc _ ≤ k2 * P.D k0 / k := by gcongr; exact min_le_right _ _
      _ ≤ k * P.D k0 / k := by gcongr
      _ = P.D k0 := by field_simp
      _ ≤ _ := h1

/-- **Theorem D (d)**, constant resistivity: `γ = O(η^{3/5})` for `k` in a compact set -/
theorem Dd_const (hc : 0 < c) (hC : 1 ≤ C) (P : Prof c C) {ka : ℝ} (hka : 0 < ka) : ∃ K η0, 0 < K ∧ 0 < η0 ∧
    ∀ k η : ℝ, ka ≤ k → 0 < η → η ≤ η0 → growth (Gc P.F P.V k η) ≤ K * η ^ (3/5:ℝ) := by
  have hC0 : 0 < C := by linarith
  have hkab : ka ≤ ka + C + 1 := by linarith
  obtain ⟨B, A0, hB, hA0, h1⟩ := eig_bounds_gt hc hC P hka hkab one_pos
  obtain ⟨B', η2, hB', hη2, h2⟩ := z_bound hc hC hka hkab hB
  refine ⟨B' + A0, min 1 η2, by linarith, lt_min one_pos hη2, fun k η hk hη hη0 => ?_⟩
  have hk0 := hka.trans_le hk
  have hη1 : η ≤ 1 := hη0.trans (min_le_left _ _)
  have hηp : 0 < η ^ (3/5:ℝ) := by positivity
  have hηη : η ≤ η ^ (3/5:ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hη hη1 (show (3/5:ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
  refine growth_le (by positivity) fun z hz hz2 => ?_
  rcases le_or_gt z.re (A0 * η) with hzA | hzA
  · calc z.re ≤ A0 * η := hzA
      _ ≤ A0 * η ^ (3/5:ℝ) := by gcongr
      _ ≤ _ := by gcongr; linarith
  rcases le_or_gt k (ka + C + 1) with h | h
  · rw [Gc_resolvent_iff P hk0 hη hz] at hz2
    push Not at hz2
    obtain ⟨U, hU, hU0⟩ := hz2
    have := (h1 k η z U hk h hη hη1 hzA hU hU0).2
    exact (Complex.re_le_norm z).trans ((h2 P k η z U hk h hη (hη0.trans (min_le_right _ _)) hz this).trans (by gcongr; linarith))
  · exact absurd (stable_large_k P hk0 hη hz ⟨C, by nlinarith, fun x hx => P.V_le hx⟩) hz2

/-- `γ ≤ K (k^{-2/5}η^{3/5} + η^{3/5})` for `k⁴ ≥ Mη`, constant resistivity -/
theorem large_c (hc : 0 < c) (hC : 1 ≤ C) (P : Prof c C) : ∃ K M η0, 0 < K ∧ 0 < M ∧ 0 < η0 ∧ ∀ k η : ℝ, 0 < k → 0 < η →
    η ≤ η0 → M * η ≤ k ^ 4 → growth (Gc P.F P.V k η) ≤ K * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ) + η ^ (3/5:ℝ)) := by
  have hC0 : 0 < C := by linarith
  have hC00 := C0_pos
  obtain ⟨kc, hkc, -, hD, -⟩ := P.exists_kc
  have hk0 : 0 < kc / 2 := by positivity
  obtain ⟨d0, hd0, hDl⟩ := kD_low P hk0 (hD _ hk0 (by linarith))
  obtain ⟨M, hM, h1⟩ := FKR_c hc hC (kc / 2) hk0 hd0 (ε := 1/2) (by norm_num) (by norm_num)
  obtain ⟨KE, hKE, hEB⟩ := EB_of hc hC (kc / 2) hk0
  obtain ⟨K2, η0, hK2, hη0, h2⟩ := Dd_const hc hC P hk0
  have hb := P.b_pos
  set K3 := 3 / 2 * ((KE / C0) ^ (4/5:ℝ) * C ^ (2/5:ℝ)) with hK3
  have hK30 : 0 < K3 := by positivity
  refine ⟨K3 + K2, M, η0, by positivity, hM, hη0, fun k η hk hη hηη hMk => ?_⟩
  have p1 : 0 ≤ k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ) := by positivity
  have p2 : 0 ≤ η ^ (3/5:ℝ) := by positivity
  rcases le_or_gt k (kc / 2) with h | h
  · have hDk := hDl k hk h
    have hDp : 0 < P.D k := lt_of_lt_of_le (by positivity) hDk
    obtain ⟨-, -, -, -, h4⟩ := h1 P k η hk h hη hMk hDk
    have hgF : gF P k η ≤ (KE / C0) ^ (4/5:ℝ) * C ^ (2/5:ℝ) * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ)) := by
      unfold gF
      have h8 := (le_abs_self _).trans (hEB P k hk h).2.2
      calc _ ≤ (KE / k / C0) ^ (4/5:ℝ) * (k * C) ^ (2/5:ℝ) * η ^ (3/5:ℝ) := by gcongr; exact P.b_le
        _ = _ := by
          rw [show KE / k / C0 = KE / C0 / k by field_simp, Real.div_rpow (by positivity) hk.le, Real.mul_rpow hk.le hC0.le]
          have : k ^ (-(2/5):ℝ) = k ^ (2/5:ℝ) / k ^ (4/5:ℝ) := by rw [← Real.rpow_sub hk]; norm_num
          rw [this]; ring
    have hg0 := gF_pos P hk hη hDp
    have : growth (Gc P.F P.V k η) ≤ (1 + 1/2) * gF P k η := growth_le (by positivity) fun z hz hz2 => by
      by_contra hcon; push Not at hcon
      exact hz2 (h4 z hcon.le)
    refine this.trans ?_
    calc _ ≤ (1 + 1/2) * ((KE / C0) ^ (4/5:ℝ) * C ^ (2/5:ℝ) * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ))) := by gcongr
      _ = K3 * (k ^ (-(2/5):ℝ) * η ^ (3/5:ℝ)) := by rw [hK3]; ring
      _ ≤ _ := by nlinarith [mul_nonneg hK30.le p2, mul_nonneg hK2.le p1, mul_nonneg hK2.le p2]
  · refine (h2 k η h.le hη hηη).trans ?_
    nlinarith [mul_nonneg hK30.le p2, mul_nonneg hK2.le p1, mul_nonneg hK30.le p1]

/-- **Theorem B**, constant resistivity -/
theorem ThmB_const (P : Prof c C) {ε : ℝ} (hε : 0 < ε) : ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 →
    (∃ k0 > 0, ∀ k > 0, growth (Gc P.F P.V k η) ≤ growth (Gc P.F P.V k0 η)) ∧
    ∀ k0 > 0, (∀ k > 0, growth (Gc P.F P.V k η) ≤ growth (Gc P.F P.V k0 η)) →
      |growth (Gc P.F P.V k0 η) - cS P.b P.B * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ) ∧
        |k0 - kapS P.b P.B * η ^ (1/4:ℝ)| ≤ ε * η ^ (1/4:ℝ) := by
  have hc := P.c_pos; have hC := P.C_ge; have hC0 := P.C_pos
  refine fastest (g := fun k η => growth (Gc P.F P.V k η)) P.b_pos P.B_pos ?_ ?_ (large_c hc hC P) (fun η hη k1 k2 hk1 h => attain_c P hη hk1 h) hε
  · intro C1 hC1 ε hε
    obtain ⟨d0, hd0, h⟩ := Da_const hc hC hC1 hε
    exact ⟨d0, hd0, fun k η hk hη h1 h2 => h P k η hk hη h1 h2⟩
  · intro M hM
    refine ⟨4 * C ^ 2 / c * M, by positivity, fun k η hk hη h => (growth_c_le P hk hη).trans ?_⟩
    calc _ ≤ 4 * C ^ 2 / c * (M * η) := by gcongr
      _ = _ := by ring

/-- **Theorem B**, transported resistivity -/
theorem ThmB_transp (P : Prof c C) (hP : P.Mono) {ε : ℝ} (hε : 0 < ε) : ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 →
    (∃ k0 > 0, ∀ k > 0, growth (Gt P.F P.V P.r k η) ≤ growth (Gt P.F P.V P.r k0 η)) ∧
    ∀ k0 > 0, (∀ k > 0, growth (Gt P.F P.V P.r k η) ≤ growth (Gt P.F P.V P.r k0 η)) →
      |growth (Gt P.F P.V P.r k0 η) - cS P.b P.B * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ) ∧
        |k0 - kapS P.b P.B * η ^ (1/4:ℝ)| ≤ ε * η ^ (1/4:ℝ) := by
  have hc := P.c_pos; have hC := P.C_ge; have hC0 := P.C_pos
  refine fastest (g := fun k η => growth (Gt P.F P.V P.r k η)) P.b_pos P.B_pos ?_ ?_ ?_ (fun η hη k1 k2 hk1 h => attain_t hc hC P hP hη hk1 h) hε
  · intro C1 hC1 ε hε
    obtain ⟨d0, hd0, h⟩ := Da_transp hc hC hC1 hε
    exact ⟨d0, hd0, fun k η hk hη h1 h2 => h P hP k η hk hη h1 h2⟩
  · intro M hM
    obtain ⟨K, hK, h⟩ := lw_O hc hC hM
    exact ⟨K, hK, fun k η hk hη h1 => h P hP k η hk hη h1⟩
  · obtain ⟨K, M, hK, hM, h⟩ := large_t hc hC
    refine ⟨K, M, 1, hK, hM, one_pos, fun k η hk hη _ hMk => (h P hP k η hk hη hMk).trans ?_⟩
    gcongr; linarith [show 0 ≤ η ^ (3/5:ℝ) by positivity]

/-- **Corollary 1.1**: the static sheet of half-width `d = L₀S^{-1/2}`, `η = S^{-1/2}` in units `(d, v_A)`;
`τ_A = L₀/v_A`, so that `γ τ_A = S^{1/2} γ̂` and `k L₀ = S^{1/2} k̂` with hats in sheet units. -/
theorem Cor11 {g : ℝ → ℝ → ℝ} {cs ks : ℝ}
    (h : ∀ ε > 0, ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 → (∃ k0 > 0, ∀ k > 0, g k η ≤ g k0 η) ∧
      ∀ k0 > 0, (∀ k > 0, g k η ≤ g k0 η) → |g k0 η - cs * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ) ∧ |k0 - ks * η ^ (1/4:ℝ)| ≤ ε * η ^ (1/4:ℝ))
    {ε : ℝ} (hε : 0 < ε) : ∃ S0 > 0, ∀ S ≥ S0, ∀ L0 > 0, ∀ vA > 0,
      let d := L0 * S ^ (-(1/2):ℝ)
      let τA := L0 / vA
      let η := (L0 * vA / S) / (d * vA)
      let γ : ℝ → ℝ := fun k => vA / d * g (k * d) η
      (∃ k0 > 0, ∀ k > 0, γ k ≤ γ k0) ∧ ∀ k0 > 0, (∀ k > 0, γ k ≤ γ k0) →
        |γ k0 * τA - cs * S ^ (1/4:ℝ)| ≤ ε * S ^ (1/4:ℝ) ∧ |k0 * L0 - ks * S ^ (3/8:ℝ)| ≤ ε * S ^ (3/8:ℝ) := by
  obtain ⟨η0, hη0, h⟩ := h ε hε
  refine ⟨η0 ^ (-2:ℝ), by positivity, fun S hS L0 hL vA hv => ?_⟩
  intro d τA η γ
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hsd : S ^ (-(1/2):ℝ) * S ^ (-(1/2):ℝ) = S⁻¹ := by rw [← Real.rpow_add hS0, ← Real.rpow_neg_one]; norm_num
  have hd : 0 < d := by positivity
  have hη : η = S ^ (-(1/2):ℝ) := by
    have hp : 0 < S ^ (-(1/2):ℝ) := by positivity
    change L0 * vA / S / (L0 * S ^ (-(1/2):ℝ) * vA) = _
    rw [div_eq_iff (by positivity), div_eq_mul_inv, ← hsd]; ring
  have hη1 : 0 < η := by rw [hη]; positivity
  have hη2 : η ≤ η0 := by
    rw [hη]
    calc _ ≤ (η0 ^ (-2:ℝ)) ^ (-(1/2):ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hS (by norm_num)
      _ = η0 := by rw [← Real.rpow_mul hη0.le]; norm_num
  obtain ⟨⟨q, hq, hmax⟩, h2⟩ := h η hη1 hη2
  have hvd : 0 < vA / d := by positivity
  have hd2 : d⁻¹ * L0 = S ^ (1/2:ℝ) := by
    change (L0 * S ^ (-(1/2):ℝ))⁻¹ * L0 = _
    rw [mul_inv, Real.rpow_neg hS0.le, inv_inv]; field_simp
  refine ⟨⟨q / d, by positivity, fun k hk => ?_⟩, fun k0 hk0 hm => ?_⟩
  · change vA / d * g (k * d) η ≤ vA / d * g (q / d * d) η
    rw [div_mul_cancel₀ _ hd.ne']
    gcongr; exact hmax _ (by positivity)
  · obtain ⟨r1, r2⟩ := h2 (k0 * d) (by positivity) fun k hk => by
      have := hm (k / d) (by positivity)
      change vA / d * g (k / d * d) η ≤ vA / d * g (k0 * d) η at this
      rw [div_mul_cancel₀ _ hd.ne'] at this
      exact le_of_mul_le_mul_left this hvd
    have hS2 : 0 < S ^ (1/2:ℝ) := by positivity
    constructor
    · have e1 : γ k0 * τA = S ^ (1/2:ℝ) * g (k0 * d) η := by
        change vA / d * g (k0 * d) η * (L0 / vA) = _
        rw [← hd2]; field_simp
      have e2 : S ^ (1/2:ℝ) * η ^ (1/2:ℝ) = S ^ (1/4:ℝ) := by
        rw [hη, ← Real.rpow_mul hS0.le, ← Real.rpow_add hS0]; norm_num
      rw [e1, ← e2, show S ^ (1/2:ℝ) * g (k0 * d) η - cs * (S ^ (1/2:ℝ) * η ^ (1/2:ℝ)) = S ^ (1/2:ℝ) * (g (k0 * d) η - cs * η ^ (1/2:ℝ)) by ring,
        abs_mul, abs_of_pos hS2]
      calc _ ≤ S ^ (1/2:ℝ) * (ε * η ^ (1/2:ℝ)) := by gcongr
        _ = _ := by ring
    · have e1 : k0 * L0 = S ^ (1/2:ℝ) * (k0 * d) := by rw [← hd2]; field_simp
      have e2 : S ^ (1/2:ℝ) * η ^ (1/4:ℝ) = S ^ (3/8:ℝ) := by
        rw [hη, ← Real.rpow_mul hS0.le, ← Real.rpow_add hS0]; norm_num
      rw [e1, ← e2, show S ^ (1/2:ℝ) * (k0 * d) - ks * (S ^ (1/2:ℝ) * η ^ (1/4:ℝ)) = S ^ (1/2:ℝ) * (k0 * d - ks * η ^ (1/4:ℝ)) by ring,
        abs_mul, abs_of_pos hS2]
      calc _ ≤ S ^ (1/2:ℝ) * (ε * η ^ (1/4:ℝ)) := by gcongr
        _ = _ := by ring

end

end Tearing
