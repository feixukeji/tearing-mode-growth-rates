import Tearing.ThmDbc

/-! # Theorem D (b) for constant resistivity: existence and exclusion -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- the scalar is real for real `s` -/
theorem scalar_real (P : Prof c C) {k η s : ℝ} (hd : ∃ d > 0, ∀ U, HH.p0 U = 0 → d * ‖U‖ ^ 2 ≤ ‖⟪U, PcOp P k η s U⟫‖)
    {U : HH} (hU : HH.p0 U = 1) (h : ∀ W, HH.p0 W = 0 → ⟪W, PcOp P k η s U⟫ = 0) :
    (⟪U, PcOp P k η s U⟫).im = 0 := by
  obtain ⟨d, hd0, hd⟩ := hd
  have hJ : ∀ U W : HH, ⟪HH.J W, PcOp P k η s (HH.J U)⟫ = conj ⟪W, PcOp P k η s U⟫ := by
    intro U W; have := PcOp_J P k η (s:ℂ) U W; rwa [Complex.conj_ofReal] at this
  have e : HH.J U = U := by
    refine constrained_unique (PcOp P k η s) HH.p0 hd0 hd (by rw [HH.p0_J, hU, map_one]) (fun W hW => ?_) h
    have := hJ U (HH.J W)
    rw [HH.J_J, h _ (by rw [HH.p0_J, hW, map_zero]), map_zero] at this
    exact this
  have := hJ U U
  rw [e] at this
  exact Complex.conj_eq_iff_im.1 this.symm

/-- existence of a real eigenvalue by the intermediate value theorem -/
theorem exists_real_eig (P : Prof c C) {k η s1 s2 : ℝ} (hk : 0 < k) (hη : 0 < η) (hs1 : 0 < s1) (h12 : s1 ≤ s2)
    (hd : ∀ s ∈ Icc s1 s2, ∃ d > 0, ∀ U, HH.p0 U = 0 → d * ‖U‖ ^ 2 ≤ ‖⟪U, PcOp P k η s U⟫‖)
    (h1 : ∀ U, HH.p0 U = 1 → (∀ W, HH.p0 W = 0 → ⟪W, PcOp P k η s1 U⟫ = 0) → (⟪U, PcOp P k η s1 U⟫).re ≤ 0)
    (h2 : ∀ U, HH.p0 U = 1 → (∀ W, HH.p0 W = 0 → ⟪W, PcOp P k η s2 U⟫ = 0) → 0 ≤ (⟪U, PcOp P k η s2 U⟫).re) :
    ∃ s ∈ Icc s1 s2, (s : ℂ) ∉ (Gc P.F P.V k η).resolventSet := by
  obtain ⟨U, hU, hcont⟩ := solution_curve (fun s : ℝ => PcOp P k η s) (Icc s1 s2)
    (PcOp_continuous P k η).continuousOn HH.p0 (Ua := HH.mk (P.e k) 0) ((P.outer hk).e0) hd
  have m1 : s1 ∈ Icc s1 s2 := ⟨le_rfl, h12⟩
  have m2 : s2 ∈ Icc s1 s2 := ⟨h12, le_rfl⟩
  obtain ⟨s, hs, h0⟩ := intermediate_value_Icc h12 (Complex.continuous_re.comp_continuousOn hcont)
    (show (0:ℝ) ∈ Icc _ _ from ⟨h1 _ (hU s1 m1).1 (hU s1 m1).2, h2 _ (hU s2 m2).1 (hU s2 m2).2⟩)
  have hs0 : 0 < s := hs1.trans_le hs.1
  refine ⟨s, hs, ?_⟩
  have h3 : ⟪U s, PcOp P k η s (U s)⟫ = 0 :=
    Complex.ext h0 (scalar_real P (hd s hs) (hU s hs).1 (hU s hs).2)
  obtain ⟨d, hd0, hd1⟩ := hd s hs
  obtain ⟨V, hV, hk1⟩ := (kernel_iff (PcOp P k η s) HH.p0 hd0 hd1 (hU s hs).1 (hU s hs).2).2 h3
  rw [Gc_resolvent_iff P hk hη (by simpa using hs0)]
  push Not
  exact ⟨V, hk1, hV⟩

set_option maxHeartbeats 2000000 in
/-- no eigenvalue with `Re z ≥ s` when `G(s)C₀ ≥ (1+ε) D` -/
theorem pc_excl (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {g1 g2 d0 : ℝ} (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hd0 : 0 < d0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ M, 0 < M ∧ ∀ (P : Prof c C) (k η s : ℝ), 0 < k → k ≤ kb →
      0 < η → M * η ≤ k ^ 4 → 0 < s → g1 / k ≤ Gf P.b k η s → Gf P.b k η s ≤ g2 / k → d0 / k ≤ P.D k →
      (1 + ε) * P.D k ≤ Gf P.b k η s * C0 → ∀ z : ℂ, s ≤ z.re → z ∈ (Gc P.F P.V k η).resolventSet := by
  obtain ⟨K, hK, hE, hap⟩ := cf_apply hc hC kb hkb g1 g2 hg1 hg2
  obtain ⟨Kv, hKv, hV⟩ := V_bounds hc hC kb hkb
  obtain ⟨K1, hK1, h1⟩ := cf_main hc hC kb hkb (M0 := 0) le_rfl
  have hC0 := C0_pos
  have hK0 : 0 < K := by linarith
  set θ := ε / 16 with hθ
  have hθ0 : 0 < θ := by positivity
  set X := Kv ^ 2 * (K ^ 2 + 1) / (2 * θ) with hX
  have hX0 : 0 < X := by positivity
  set ν := min (ε * C0 / (16 * K1)) (min (ε / 16 / X) (ε / 16 * d0 / X)) with hν
  have hν0 : 0 < ν := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have v1 : ν ≤ ε * C0 / (16 * K1) := min_le_left _ _
  have v2 : ν ≤ ε / 16 / X := (min_le_right _ _).trans (min_le_left _ _)
  have v3 : ν ≤ ε / 16 * d0 / X := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M, hM, h3⟩ := hap ν hν0
  refine ⟨M, hM, fun P k η s hk hkb' hη hMk hs hG1 hG2 hD hGD z hz => ?_⟩
  obtain ⟨hcf, hω, hηk⟩ := h3 P k η s hk hkb' hη hMk hs hG1 hG2
  obtain ⟨hVe, hVχ⟩ := hV P k hk hkb'
  have hVe := hVe _ hcf.hE
  have hz0 : 0 < z.re := hs.trans_le hz
  set G := Gf P.b k η s with hGd
  have hσ : 0 < s / η := by positivity
  have hκ : 0 < s ^ 2 / k ^ 2 := by positivity
  have hDp : 0 < P.D k := lt_of_lt_of_le (by positivity) hD
  have hGp : 0 < G := lt_of_lt_of_le (by positivity) hG1
  rw [Gc_resolvent_iff P hk hη hz0]
  intro U hU
  set R := RR P k (s / η) (s ^ 2 / k ^ 2) U with hR
  obtain ⟨hR0, hRQ, hRw, hRN⟩ := RR_parts P hk hσ.le hκ.le U
  have hEm := Em_RR (σ := s / η) (κ := s ^ 2 / k ^ 2) P hk U
  rw [← hR] at hEm
  set p := ‖HH.p0 U‖ with hp
  -- energy inequality
  have hen := energy2 P hη hz0 hU hθ0
  have hzn : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hKin : s ^ 2 / k ^ 2 * nk2 k (HH.x U) ≤ Kin k z U := by
    unfold Kin; have := nk2_nonneg k (HH.x U); have : s ≤ ‖z‖ := hz.trans hzn; gcongr
  have hsz : s / η ≤ ‖z‖ ^ 2 / (z.re * η) := by
    rw [div_le_div_iff₀ hη (by positivity)]
    have : s * z.re ≤ ‖z‖ ^ 2 := by
      calc _ ≤ ‖z‖ * ‖z‖ := by gcongr; exact hz.trans hzn
        _ = _ := by ring
    nlinarith
  have hθ1 : θ ≤ 1 / 16 := by rw [hθ]; linarith
  have hw : (1 - θ) * (s / η * ‖wL P U‖ ^ 2) ≤ (1 - θ) * (‖z‖ ^ 2 / (z.re * η)) * ‖wL P U‖ ^ 2 := by
    rw [mul_assoc]; gcongr; linarith
  have hsum : (1 - θ) * R - P.D k * p ^ 2 ≤ η / (4 * θ * z.re) * ‖Vψ P U‖ ^ 2 := by
    rw [wq_const] at hEm
    have a1 : Qr P k (HH.p1 U) = Qr P k (HH.p1 U - HH.p0 U • P.e k) - P.D k * p ^ 2 := by
      have := Q_split P hk (HH.p1 U); rw [this, hp, HH.p0_apply]; ring
    have a2 := (N0_rad (P := P) hk hκ.le U)
    have a3 : R = Qr P k (HH.p1 U - HH.p0 U • P.e k) + s / η * ‖wL P U‖ ^ 2 + s ^ 2 / k ^ 2 * nk2 k (HH.x U) := rfl
    have a4 := mul_nonneg hθ0.le (add_nonneg a2.1 a2.2)
    rw [a1] at hen
    set A := Qr P k (HH.p1 U - HH.p0 U • P.e k)
    set Bw := s / η * ‖wL P U‖ ^ 2
    set Bx := s ^ 2 / k ^ 2 * nk2 k (HH.x U)
    have a5 : (1 - θ) * R = A + Bx + (1 - θ) * Bw - θ * (A + Bx) := by rw [a3]; ring
    rw [a5]
    linarith only [hen, hKin, hw, a4]
  have hVb : ‖Vψ P U‖ ^ 2 ≤ 2 * Kv ^ 2 * (K ^ 2 + 1) * (p ^ 2 / k ^ 2 + R / k) := by
    have b1 := Vψ_le P hk hVe hVχ hKv.le hσ.le hκ.le U
    rw [← hR, ← hp] at b1
    have b2 : (√k)⁻¹ ^ 2 = 1 / k := by rw [inv_pow, Real.sq_sqrt hk.le, one_div]
    calc _ ≤ (p * (Kv * (K / k)) + Kv * (√k)⁻¹ * √R) ^ 2 := by gcongr
      _ ≤ 2 * ((p * (Kv * (K / k))) ^ 2 + (Kv * (√k)⁻¹ * √R) ^ 2) := by
          nlinarith [sq_nonneg (p * (Kv * (K / k)) - Kv * (√k)⁻¹ * √R)]
      _ = 2 * Kv ^ 2 * (K ^ 2 * (p ^ 2 / k ^ 2) + R / k) := by
          rw [mul_pow (Kv * (√k)⁻¹), mul_pow Kv (√k)⁻¹, b2, Real.sq_sqrt hR0]; ring
      _ ≤ _ := by
          have c1 : 0 ≤ p ^ 2 / k ^ 2 := by positivity
          have c2 : 0 ≤ R / k := by positivity
          rw [mul_assoc (2 * Kv ^ 2)]
          gcongr
          nlinarith [mul_nonneg (sq_nonneg K) c2]
  have hrhs : η / (4 * θ * z.re) * ‖Vψ P U‖ ^ 2 ≤ X * ν * (p ^ 2 / k + R) := by
    calc _ ≤ η / (4 * θ * s) * (2 * Kv ^ 2 * (K ^ 2 + 1) * (p ^ 2 / k ^ 2 + R / k)) := by gcongr
      _ = X * (η / (s * k)) * (p ^ 2 / k + R) := by rw [hX]; field_simp; ring
      _ ≤ _ := by gcongr
  have hXν : X * ν ≤ ε / 16 := by
    calc _ ≤ X * (ε / 16 / X) := by gcongr
      _ = _ := by field_simp
  have hXν2 : X * ν * (1 / k) ≤ ε / 16 * P.D k := by
    calc _ ≤ X * (ε / 16 * d0 / X) * (1 / k) := by gcongr
      _ = ε / 16 * (d0 / k) := by field_simp
      _ ≤ _ := by gcongr
  -- lower bound of `R`
  have hlow : p ^ 2 * (G * (C0 - K1 * ν)) ≤ R := by
    have a1 := (h1 P k (K / k) (s / η) (s ^ 2 / k ^ 2) _ hcf (fun _ => s / η) (bdd_const _) (fun _ _ => hσ.le)
      (weight_c hσ.le)).1 U
    have hGe : (s / η * (P.b * k / √(s * η)) ^ (-(1/2):ℝ)) = G := rfl
    rw [hEm, hGe, ← hp] at a1
    have a2 : 0 ≤ 1 / 2 * N0 P k (s ^ 2 / k ^ 2) (U - HH.p0 U • Ua P hcf) ^ 2 := by positivity
    have a3 : p ^ 2 * (G * (C0 - K1 * ν)) ≤ p ^ 2 * (G * (C0 - K1 * omR (K / k) (s / η) (P.b * k / √(s * η)))) := by
      gcongr
    linarith
  have hKν : K1 * ν ≤ ε / 16 * C0 := by
    calc _ ≤ K1 * (ε * C0 / (16 * K1)) := by gcongr
      _ = _ := by field_simp
  have hlow2 : p ^ 2 * ((1 + ε) * (1 - ε / 16) * P.D k) ≤ R := by
    refine le_trans ?_ hlow
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg p)
    calc (1 + ε) * (1 - ε / 16) * P.D k = (1 - ε / 16) * ((1 + ε) * P.D k) := by ring
      _ ≤ (1 - ε / 16) * (G * C0) := by gcongr; linarith
      _ = G * (C0 - ε / 16 * C0) := by ring
      _ ≤ G * (C0 - K1 * ν) := by gcongr
  have hmain : (1 - ε / 8) * R ≤ p ^ 2 * ((1 + ε / 16) * P.D k) := by
    have a1 := hsum.trans hrhs
    have a2 : X * ν * (p ^ 2 / k + R) ≤ p ^ 2 * (ε / 16 * P.D k) + ε / 16 * R := by
      calc _ = p ^ 2 * (X * ν * (1 / k)) + X * ν * R := by ring
        _ ≤ _ := by gcongr
    rw [hθ] at a1; linarith
  have hp0 : p = 0 := by
    by_contra hne
    have hpp : 0 < p ^ 2 := by positivity
    have a1 : (1 - ε / 8) * (p ^ 2 * ((1 + ε) * (1 - ε / 16) * P.D k)) ≤ p ^ 2 * ((1 + ε / 16) * P.D k) :=
      le_trans (by gcongr; linarith) hmain
    have a2 : 0 < p ^ 2 * P.D k := by positivity
    have a3 : ((1 - ε / 8) * ((1 + ε) * (1 - ε / 16))) * (p ^ 2 * P.D k) ≤ (1 + ε / 16) * (p ^ 2 * P.D k) := by
      linarith
    have a4 := le_of_mul_le_mul_right a3 a2
    nlinarith [mul_pos hε hε, mul_pos (mul_pos hε hε) hε]
  have hR00 : R = 0 := by
    rw [hp0] at hmain
    have : (1 - ε / 8) * R ≤ 0 := by simpa using hmain
    by_contra hne
    have : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hne)
    nlinarith
  obtain ⟨d, hd, hdn⟩ := RR_norm P hk hσ.le hκ
  have h9 := hdn U (norm_eq_zero.1 hp0)
  rw [← hR, hR00] at h9
  have h10 : ‖U‖ ^ 2 ≤ 0 := by
    by_contra h8; push Not at h8; have := mul_pos hd h8; linarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h10 (sq_nonneg _)))

/-- **Theorem D (b)**, constant resistivity, uniformly in the profile class. -/
theorem FKR_c (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {d0 : ℝ} (hd0 : 0 < d0) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) : ∃ M, 0 < M ∧ ∀ (P : Prof c C) (k η : ℝ), 0 < k → k ≤ kb → 0 < η → M * η ≤ k ^ 4 →
      d0 / k ≤ P.D k → ∃ γ : ℝ, (1 - ε) * gF P k η ≤ γ ∧ γ ≤ (1 + ε) * gF P k η ∧
        (γ : ℂ) ∉ (Gc P.F P.V k η).resolventSet ∧
        ∀ z : ℂ, (1 + ε) * gF P k η ≤ z.re → z ∈ (Gc P.F P.V k η).resolventSet := by
  have hC00 := C0_pos
  obtain ⟨KE, hKE, hEB⟩ := EB_of hc hC kb hkb
  have e1p : 0 < (1 - ε) ^ (5/4:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have e2p : 0 < (1 + ε) ^ (5/4:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have g1p : 0 < (1 - ε) ^ (5/4:ℝ) * d0 / C0 := by positivity
  have g2p : 0 < (1 + ε) ^ (5/4:ℝ) * KE / C0 := by positivity
  obtain ⟨M1, hM1, h1⟩ := pc_scalar hc hC kb hkb g1p g2p (ε := ε * d0) (by positivity)
  obtain ⟨M2, hM2, h2⟩ := pc_excl hc hC kb hkb g1p g2p hd0 hε hε1
  refine ⟨max M1 M2, lt_max_of_lt_left hM1, fun P k η hk hkb' hη hMk hD => ?_⟩
  have hMk1 : M1 * η ≤ k ^ 4 := le_trans (by gcongr; exact le_max_left _ _) hMk
  have hMk2 : M2 * η ≤ k ^ 4 := le_trans (by gcongr; exact le_max_right _ _) hMk
  have hDp : 0 < P.D k := lt_of_lt_of_le (by positivity) hD
  have hDle : P.D k ≤ KE / k := (le_abs_self _).trans (hEB P k hk hkb').2.2
  have hg := gF_pos P hk hη hDp
  have hrange : ∀ Λ : ℝ, 1 - ε ≤ Λ → Λ ≤ 1 + ε → (1 - ε) ^ (5/4:ℝ) * d0 / C0 / k ≤ Gf P.b k η (Λ * gF P k η) ∧
      Gf P.b k η (Λ * gF P k η) ≤ (1 + ε) ^ (5/4:ℝ) * KE / C0 / k := by
    intro Λ hl hu
    have hΛ : 0 < Λ := by linarith
    rw [Gf_gF P hk hη hDp hΛ]
    have l1 : (1 - ε) ^ (5/4:ℝ) ≤ Λ ^ (5/4:ℝ) := Real.rpow_le_rpow (by linarith) hl (by norm_num)
    have l2 : Λ ^ (5/4:ℝ) ≤ (1 + ε) ^ (5/4:ℝ) := Real.rpow_le_rpow hΛ.le hu (by norm_num)
    constructor
    · calc _ = (1 - ε) ^ (5/4:ℝ) * ((d0 / k) / C0) := by ring
        _ ≤ _ := by gcongr
    · calc _ ≤ (1 + ε) ^ (5/4:ℝ) * ((KE / k) / C0) := by gcongr
        _ = _ := by ring
  have hεD : ε * d0 / k ≤ ε * P.D k := by rw [mul_div_assoc]; gcongr
  have s1p : 0 < (1 - ε) * gF P k η := mul_pos (by linarith) hg
  have s2p : 0 < (1 + ε) * gF P k η := mul_pos (by linarith) hg
  have hs12 : (1 - ε) * gF P k η ≤ (1 + ε) * gF P k η := by gcongr; linarith
  obtain ⟨γ, hγ, hγ'⟩ := exists_real_eig P hk hη s1p hs12
    (fun s hs => by
      have hsΛ : s = s / gF P k η * gF P k η := by field_simp
      have := hrange (s / gF P k η) (by rw [le_div_iff₀ hg]; exact hs.1) (by rw [div_le_iff₀ hg]; exact hs.2)
      rw [← hsΛ] at this
      exact (h1 P k η s hk hkb' hη hMk1 (s1p.trans_le hs.1) this.1 this.2).1)
    (fun U hU hW => by
      have := hrange (1 - ε) le_rfl (by linarith)
      have h5 := (h1 P k η _ hk hkb' hη hMk1 s1p this.1 this.2).2 U hU hW
      have h6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h5)).2
      rw [Complex.sub_re, Complex.ofReal_re, Gf_gF P hk hη hDp (by linarith)] at h6
      have h7 := rpow_lt hε hε1
      have h8 : (1 - ε) ^ (5/4:ℝ) * (P.D k / C0) * C0 = (1 - ε) ^ (5/4:ℝ) * P.D k := by field_simp
      rw [h8] at h6
      have := mul_le_mul_of_nonneg_right h7 hDp.le
      linarith)
    (fun U hU hW => by
      have := hrange (1 + ε) (by linarith) le_rfl
      have h5 := (h1 P k η _ hk hkb' hη hMk1 s2p this.1 this.2).2 U hU hW
      have h6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h5)).1
      rw [Complex.sub_re, Complex.ofReal_re, Gf_gF P hk hη hDp (by linarith)] at h6
      have h7 := rpow_gt hε
      have h8 : (1 + ε) ^ (5/4:ℝ) * (P.D k / C0) * C0 = (1 + ε) ^ (5/4:ℝ) * P.D k := by field_simp
      rw [h8] at h6
      have := mul_le_mul_of_nonneg_right h7 hDp.le
      linarith)
  refine ⟨γ, hγ.1, hγ.2, hγ', fun z hz => ?_⟩
  have := hrange (1 + ε) (by linarith) le_rfl
  refine h2 P k η _ hk hkb' hη hMk2 s2p this.1 this.2 hD ?_ z hz
  rw [Gf_gF P hk hη hDp (by linarith)]
  have h8 : (1 + ε) ^ (5/4:ℝ) * (P.D k / C0) * C0 = (1 + ε) ^ (5/4:ℝ) * P.D k := by field_simp
  rw [h8]; gcongr; exact rpow_gt hε

end

end Tearing
