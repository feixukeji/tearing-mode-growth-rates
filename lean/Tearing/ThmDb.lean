import Tearing.Energy

/-! # Theorem D (b): `γ ~ γ_F` for `η^{1/4} ≪ k ≤ k₀ < k_c` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem growth_eq {E : Type*} [AddCommGroup E] [Module ℂ E] (G : E →ₗ.[ℂ] E) {γ : ℝ} (h0 : 0 < γ)
    (h : (γ : ℂ) ∉ G.resolventSet) (h1 : ∀ z : ℂ, 0 < z.re → z ∉ G.resolventSet → z.re ≤ γ) :
    growth G = γ := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨γ, h, by simpa using h0, by simp⟩, by rintro a ⟨z, hz, hz1, rfl⟩; exact h1 z hz1 hz⟩

theorem growth_bounds {E : Type*} [AddCommGroup E] [Module ℂ E] (G : E →ₗ.[ℂ] E) {γ B : ℝ} (h0 : 0 < γ)
    (h : (γ : ℂ) ∉ G.resolventSet) (h1 : ∀ z : ℂ, 0 < z.re → z ∉ G.resolventSet → z.re ≤ B) :
    γ ≤ growth G ∧ growth G ≤ B := by
  have hne : (γ:ℝ) ∈ {a | ∃ z : ℂ, z ∉ G.resolventSet ∧ 0 < z.re ∧ z.re = a} := ⟨γ, h, by simpa using h0, by simp⟩
  have hb : ∀ a ∈ {a | ∃ z : ℂ, z ∉ G.resolventSet ∧ 0 < z.re ∧ z.re = a}, a ≤ B := by
    rintro a ⟨z, hz, hz1, rfl⟩; exact h1 z hz1 hz
  exact ⟨le_csSup ⟨B, hb⟩ hne, csSup_le ⟨_, hne⟩ hb⟩

/-- weight of the transported model near the neutral line -/
theorem weight_t (hc : 0 < c) (hC : 1 ≤ C) : ∃ M0, 0 ≤ M0 ∧ ∀ (P : Prof c C) (σ : ℝ), 0 ≤ σ → ∀ x > 0,
    |σ * P.r x + P.V x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ)) := by
  have hC0 : 0 < C := by linarith
  refine ⟨C + C ^ 2 / c + (C / c + 1), by positivity, fun P σ hσ x hx => ?_⟩
  have hb := P.b_pos
  have h1 : |P.r x - 1| ≤ (C ^ 2 / c + (C / c + 1)) * x ^ (3/4:ℝ) := by
    have hp : 0 ≤ x ^ (3/4:ℝ) := by positivity
    rcases le_total x 1 with h | h
    · have h2 := P.F1_sub_le hx.le
      have h3 : P.r x - 1 = (P.F1 x - P.b) / P.b := by unfold Prof.r; field_simp
      have h4 : x ^ 2 ≤ x ^ (3/4:ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_ge hx h (show (3/4:ℝ) ≤ 2 by norm_num)
        rwa [Real.rpow_two] at this
      rw [h3, abs_div, abs_of_pos hb]
      calc _ ≤ C ^ 2 * x ^ 2 / c := by gcongr; exact P.b_ge
        _ ≤ C ^ 2 * x ^ (3/4:ℝ) / c := by gcongr
        _ = C ^ 2 / c * x ^ (3/4:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by have : 0 ≤ C / c + 1 := by positivity
                                                linarith) hp
    · have h2 := P.r_le hx.le
      have h3 : 1 ≤ x ^ (3/4:ℝ) := Real.one_le_rpow h (by norm_num)
      calc _ ≤ C / c + 1 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
        _ ≤ (C / c + 1) * x ^ (3/4:ℝ) := le_mul_of_one_le_right (by positivity) h3
        _ ≤ _ := mul_le_mul_of_nonneg_right (by have : 0 ≤ C ^ 2 / c := by positivity
                                                linarith) hp
  have h2 := P.V_le hx.le
  have e : σ * P.r x + P.V x - σ = σ * (P.r x - 1) + P.V x := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hσ]
  have hp : 0 ≤ x ^ (3/4:ℝ) := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 hσ
  have q1 : 0 ≤ C * (σ * x ^ (3/4:ℝ)) := by positivity
  have q2 : 0 ≤ C ^ 2 / c + (C / c + 1) := by positivity
  linarith

/-- `𝔪(s)` in the constant-flux regime -/
theorem mt_cf (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) : ∃ K, 0 < K ∧
    ∀ (P : Prof c C), P.Mono → ∀ (k E η s : ℝ), 0 < η → 0 < s →
      CFP P kb k E (s / η) (s ^ 2 / k ^ 2) (P.b * k / √(s * η)) →
      |mt P k η s - (-P.D k + Gf P.b k η s * C0)| ≤ K * Gf P.b k η s * omR E (s / η) (P.b * k / √(s * η)) := by
  obtain ⟨M0, hM0, hw⟩ := weight_t hc hC
  obtain ⟨K, hK, h⟩ := cf_main hc hC kb hkb hM0
  refine ⟨K, hK, fun P hP k E η s hη hs hcf => ?_⟩
  have hk := hcf.hk
  have hσ : 0 ≤ s / η := by positivity
  have hm : BddM (fun x => s / η * P.r x + P.V x) :=
    ⟨(P.bddr.meas.const_mul _).add P.bddV.meas, by
      obtain ⟨M1, h1⟩ := P.bddr.bdd
      obtain ⟨M2, h2⟩ := P.bddV.bdd
      refine ⟨s / η * M1 + M2, fun x hx => (abs_add_le _ _).trans ?_⟩
      rw [abs_mul, abs_of_nonneg hσ]
      have := h1 x hx; have := h2 x hx; gcongr⟩
  obtain ⟨h1, h2⟩ := h P k E _ _ _ hcf _ hm (fun x hx => add_nonneg (mul_nonneg hσ
    (div_pos (hP.F1_pos x (le_of_lt hx)) P.b_pos).le) (hP.V_nonneg x (le_of_lt hx))) (hw P _ hσ)
  have hE : ∀ U : HH, Qr P k (HH.p1 U) + wq (fun x => s / η * P.r x + P.V x) (wL P U) +
      s ^ 2 / k ^ 2 * nk2 k (HH.x U) = EE P k η s U := by
    intro U
    have : wq (fun x => s / η * P.r x + P.V x) (wL P U) = s / η * wq P.r (wL P U) + wq P.V (wL P U) := by
      unfold wq
      rw [← integral_const_mul]
      refine Eq.trans ?_ (integral_add ((wq_int P.bddr _).const_mul _) (wq_int P.bddV _))
      apply integral_congr_ae; filter_upwards with x; ring
    rw [this, EE]; ring
  obtain ⟨⟨U, hU, e⟩, hmin⟩ := mt_isLeast P hP hk hη hs
  have l1 := h1 U
  rw [hE, e, show HH.p0 U = 1 from hU] at l1
  have l2 := hmin ⟨Ua P hcf, Ua_p0 hcf, rfl⟩
  rw [hE] at h2
  have l3 : 0 ≤ 1 / 2 * N0 P k (s ^ 2 / k ^ 2) (U - (1:ℂ) • Ua P hcf) ^ 2 := by positivity
  have hG : s / η * (P.b * k / √(s * η)) ^ (-(1/2):ℝ) = Gf P.b k η s := rfl
  rw [hG] at l1 h2
  simp only [norm_one, one_pow, one_mul] at l1
  rw [abs_le]; constructor <;> nlinarith

theorem rpow_gt {ε : ℝ} (hε : 0 < ε) : 1 + ε ≤ (1 + ε) ^ (5/4:ℝ) := by
  have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 1 + ε by linarith) (show (1:ℝ) ≤ 5/4 by norm_num)
  rwa [Real.rpow_one] at this
theorem rpow_lt {ε : ℝ} (hε : 0 < ε) (h1 : ε < 1) : (1 - ε) ^ (5/4:ℝ) ≤ 1 - ε := by
  have := Real.rpow_le_rpow_of_exponent_ge (show (0:ℝ) < 1 - ε by linarith) (by linarith) (show (1:ℝ) ≤ 5/4 by norm_num)
  rwa [Real.rpow_one] at this

/-- **Theorem D (b)**, transported resistivity, uniformly in the profile class: if `D(k) ≥ d₀/k` and
`k ≥ M η^{1/4}`, then `|γ/γ_F - 1| ≤ ε`. -/
theorem FKR_t (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {d0 : ℝ} (hd0 : 0 < d0) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) : ∃ M, 0 < M ∧ ∀ (P : Prof c C), P.Mono → ∀ k η : ℝ, 0 < k → k ≤ kb → 0 < η → M * η ≤ k ^ 4 →
      d0 / k ≤ P.D k → (1 - ε) * gF P k η ≤ growth (Gt P.F P.V P.r k η) ∧
        growth (Gt P.F P.V P.r k η) ≤ (1 + ε) * gF P k η := by
  have hC00 := C0_pos
  obtain ⟨K1, hK1, h1⟩ := mt_cf hc hC kb hkb
  obtain ⟨KE, hKE, hEB⟩ := EB_of hc hC kb hkb
  have e1p : 0 < (1 - ε) ^ (5/4:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have e2p : 0 < (1 + ε) ^ (5/4:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨K2, hK2, hE2, h2⟩ := cf_apply hc hC kb hkb ((1 - ε) ^ (5/4:ℝ) * d0 / C0) ((1 + ε) ^ (5/4:ℝ) * KE / C0)
    (by positivity) (by positivity)
  set ω := ε * C0 / (4 * K1) with hω
  have hω0 : 0 < ω := by positivity
  obtain ⟨M, hM, h3⟩ := h2 ω hω0
  refine ⟨M, hM, fun P hP k η hk hkb' hη hMk hD => ?_⟩
  have hDp : 0 < P.D k := lt_of_lt_of_le (by positivity) hD
  have hDle : P.D k ≤ KE / k := (le_abs_self _).trans (hEB P k hk hkb').2.2
  have hg := gF_pos P hk hη hDp
  have hmono : (1 - ε) ^ (5/4:ℝ) ≤ (1 + ε) ^ (5/4:ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have key : ∀ Λ : ℝ, 0 < Λ → (1 - ε) ^ (5/4:ℝ) ≤ Λ ^ (5/4:ℝ) → Λ ^ (5/4:ℝ) ≤ (1 + ε) ^ (5/4:ℝ) →
      |mt P k η (Λ * gF P k η) - P.D k * (Λ ^ (5/4:ℝ) - 1)| ≤ Λ ^ (5/4:ℝ) * (ε / 4) * P.D k := by
    intro Λ hΛ hl hu
    have hG := Gf_gF P hk hη hDp hΛ
    have hΛp : 0 < Λ ^ (5/4:ℝ) := by positivity
    obtain ⟨a1, a2, -⟩ := h3 P k η (Λ * gF P k η) hk hkb' hη hMk (by positivity)
      (by rw [hG]
          calc _ = (1 - ε) ^ (5/4:ℝ) * ((d0 / k) / C0) := by ring
            _ ≤ _ := by gcongr)
      (by rw [hG]
          calc _ ≤ (1 + ε) ^ (5/4:ℝ) * ((KE / k) / C0) := by gcongr
            _ = _ := by ring)
    have := h1 P hP k _ η _ hη (by positivity) a1
    rw [hG] at this
    have e3 : -P.D k + Λ ^ (5/4:ℝ) * (P.D k / C0) * C0 = P.D k * (Λ ^ (5/4:ℝ) - 1) := by field_simp; ring
    rw [e3] at this
    refine this.trans ?_
    calc _ ≤ K1 * (Λ ^ (5/4:ℝ) * (P.D k / C0)) * ω := by gcongr
      _ = _ := by rw [hω]; field_simp
  obtain ⟨γ, hγ, h0, -, hspec⟩ := (barston P hP hk hη).2 hDp
  have hgr : growth (Gt P.F P.V P.r k η) = γ :=
    growth_eq _ hγ ((hspec γ (by simpa using hγ)).2 rfl) (fun z hz hz2 => by rw [(hspec z hz).1 hz2]; simp)
  rw [hgr]
  have hmon := mt_strictMono P hP hk hη
  constructor
  · by_contra hcon
    push Not at hcon
    have h5 := hmon hγ (show (1 - ε) * gF P k η ∈ Ioi 0 from mul_pos (by linarith : (0:ℝ) < 1 - ε) hg) hcon
    rw [h0] at h5
    have h6 := (abs_le.1 (key (1 - ε) (by linarith) le_rfl hmono)).2
    have h7 := rpow_lt hε hε1
    have h8 : P.D k * ((1 - ε) ^ (5/4:ℝ) - 1) ≤ P.D k * (-ε) := by gcongr; linarith
    have h9 : (1 - ε) ^ (5/4:ℝ) * (ε / 4) * P.D k ≤ 1 * (ε / 4) * P.D k := by gcongr; linarith
    nlinarith [mul_pos hDp hε]
  · by_contra hcon
    push Not at hcon
    have h5 := hmon (show (1 + ε) * gF P k η ∈ Ioi 0 from mul_pos (by linarith : (0:ℝ) < 1 + ε) hg) hγ hcon
    rw [h0] at h5
    have h6 := (abs_le.1 (key (1 + ε) (by linarith) hmono le_rfl)).1
    have h7 := rpow_gt hε
    set L := (1 + ε) ^ (5/4:ℝ)
    have h8 : 0 < L * (1 - ε / 4) - 1 := by
      have : (1 + ε) * (1 - ε / 4) ≤ L * (1 - ε / 4) := by gcongr; linarith
      nlinarith
    nlinarith [mul_pos hDp h8]

end

end Tearing
