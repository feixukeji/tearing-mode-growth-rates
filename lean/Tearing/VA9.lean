import Tearing.VA8
import Tearing.ThmDb

/-! # Theorem D (a), transported resistivity -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- the layer width `δ = (η/(kb))^{1/3}` -/
def dl (b k η : ℝ) : ℝ := (η / (k * b)) ^ (1/3:ℝ)

theorem dl_pos {b k η : ℝ} (hb : 0 < b) (hk : 0 < k) (hη : 0 < η) : 0 < dl b k η := by unfold dl; positivity
theorem dl_cube {b k η : ℝ} (hb : 0 < b) (hk : 0 < k) (hη : 0 < η) : dl b k η ^ 3 = η / (k * b) := by
  unfold dl; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem le_of_cube {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra hc; push Not at hc
  exact absurd (pow_lt_pow_left₀ hc hb three_ne_zero) (not_lt.2 h)

/-- parameters of Theorem D(a) -/
theorem glue (hc : 0 < c) (hC : 1 ≤ C) {C1 : ℝ} (hC1 : 0 < C1) : ∃ Ko Ki l0, 1 ≤ Ko ∧ 1 ≤ Ki ∧ 0 < l0 ∧ l0 ≤ 1 ∧
    ∀ d1 > 0, ∃ d0 > 0, ∀ (P : Prof c C) (k η : ℝ), 0 < k → 0 < η → k ^ 4 ≤ C1 * η → η ≤ d0 * k →
      TP P Ko Ki l0 1 k (dl P.b k η) (lam (1 / (P.D k * dl P.b k η))) ∧ dl P.b k η ≤ d1 ∧ k ≤ d1 := by
  have hC0 : 0 < C := by linarith
  obtain ⟨Ko, k1, hKo, hk1, hk11, hO⟩ := outer_small hc hC
  set a := (C1 * C) ^ (1/3:ℝ) with ha
  have ha0 : 0 < a := by positivity
  have ha3 : a ^ 3 = C1 * C := by rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hM : 0 ≤ Ko * a := by positivity
  obtain ⟨q1, q2, q3⟩ := lam_spec hM
  obtain ⟨Ki, hKi, hI⟩ := inner_bounds q1 q2
  refine ⟨Ko, Ki, lam (Ko * a), hKo, hKi, q1, q2, fun d1 hd1 => ?_⟩
  set d2 := min (min d1 1) (min (k1 / a) (d1 / a)) with hd2
  have hd20 : 0 < d2 := lt_min (lt_min hd1 one_pos) (lt_min (by positivity) (by positivity))
  refine ⟨c * d2 ^ 3, by positivity, fun P k η hk hη hk4 hηk => ?_⟩
  have hb := P.b_pos; have hbc := P.b_ge; have hbC := P.b_le
  set δ := dl P.b k η with hδd
  have hδ : 0 < δ := dl_pos hb hk hη
  have hδ3 : δ ^ 3 = η / (k * P.b) := dl_cube hb hk hη
  have hδ2 : δ ≤ d2 := by
    apply le_of_cube hd20.le
    rw [hδ3, div_le_iff₀ (by positivity)]
    calc η ≤ c * d2 ^ 3 * k := hηk
      _ ≤ P.b * d2 ^ 3 * k := by gcongr
      _ = _ := by ring
  have hka : k ≤ a * δ := by
    apply le_of_cube (by positivity)
    rw [mul_pow, ha3, hδ3, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc k ^ 3 * (k * P.b) = k ^ 4 * P.b := by ring
      _ ≤ (C1 * η) * C := by gcongr
      _ = _ := by ring
  have hkk1 : k ≤ k1 := by
    calc _ ≤ a * δ := hka
      _ ≤ a * (k1 / a) := by gcongr; exact hδ2.trans ((min_le_right _ _).trans (min_le_left _ _))
      _ = k1 := by field_simp
  have hkd1 : k ≤ d1 := by
    calc _ ≤ a * δ := hka
      _ ≤ a * (d1 / a) := by gcongr; exact hδ2.trans ((min_le_right _ _).trans (min_le_right _ _))
      _ = d1 := by field_simp
  have ho := hO P k hk hkk1
  have hD := ho.D_pos
  have hμ0 : 0 ≤ 1 / (P.D k * δ) := by positivity
  have hμ : 1 / (P.D k * δ) ≤ Ko * a := by
    calc _ = 1 / P.D k * (1 / δ) := by field_simp
      _ ≤ (Ko * (a * δ)) * (1 / δ) := by gcongr; exact ho.D_inv.trans (by gcongr)
      _ = _ := by field_simp
  obtain ⟨p1, p2, p3⟩ := lam_spec hμ0
  have hl : lam (Ko * a) ≤ lam (1 / (P.D k * δ)) := by
    by_contra hcon
    push Not at hcon
    have := @Hd_strictAnti (lam (1 / (P.D k * δ))) p1 (lam (Ko * a)) q1 hcon
    rw [p3, q3] at this; linarith
  exact ⟨⟨⟨hk, hkk1.trans hk11, hδ, hδ2.trans ((min_le_left _ _).trans (min_le_right _ _)), q1, hl, p2, hKo, hKi, ho,
    hI _ hl p2⟩, p3⟩, hδ2.trans ((min_le_left _ _).trans (min_le_left _ _)), hkd1⟩

/-- the frequency scale: `s = λ k b δ` gives `s/η = λ/δ²` and `s²/k² = (λ b δ)²` -/
theorem s_scale {b k η l : ℝ} (hb : 0 < b) (hk : 0 < k) (hη : 0 < η) :
    l * (k * b * dl b k η) / η = l / dl b k η ^ 2 ∧ (l * (k * b * dl b k η)) ^ 2 / k ^ 2 = (l * b * dl b k η) ^ 2 := by
  have hδ := dl_pos hb hk hη
  have h3 := dl_cube hb hk hη
  constructor
  · rw [div_eq_div_iff hη.ne' (by positivity)]
    have : dl b k η ^ 3 * (k * b) = η := by rw [h3]; field_simp
    calc _ = l * (dl b k η ^ 3 * (k * b)) := by ring
      _ = _ := by rw [this]
  · field_simp

theorem gC_eq {b k η : ℝ} (hb : 0 < b) (hk : 0 < k) (hη : 0 < η) : k * b * dl b k η = (k * b) ^ (2/3:ℝ) * η ^ (1/3:ℝ) := by
  unfold dl
  have h : 0 < k * b := by positivity
  rw [Real.div_rpow hη.le h.le]
  have : k * b = (k * b) ^ (2/3:ℝ) * (k * b) ^ (1/3:ℝ) := by
    rw [← Real.rpow_add h]; norm_num
  nth_rewrite 1 [this]; field_simp

/-- the energy (2.6) as `EV` with weight `σ r + V` -/
theorem EE_EV (P : Prof c C) (k η s : ℝ) (U : HH) :
    EE P k η s U = EV P k (fun x => s / η * P.r x + P.V x) (s ^ 2 / k ^ 2) U := by
  have : wq (fun x => s / η * P.r x + P.V x) (wL P U) = s / η * wq P.r (wL P U) + wq P.V (wL P U) := by
    unfold wq
    rw [← integral_const_mul]
    refine Eq.trans ?_ (integral_add ((wq_int P.bddr _).const_mul _) (wq_int P.bddV _))
    apply integral_congr_ae; filter_upwards with x; ring
  rw [EV, this, EE]; ring

theorem bdd_rV (P : Prof c C) (σ : ℝ) : BddM (fun x => σ * P.r x + P.V x) :=
  ⟨(P.bddr.meas.const_mul _).add P.bddV.meas, by
    obtain ⟨M1, h1⟩ := P.bddr.bdd
    obtain ⟨M2, h2⟩ := P.bddV.bdd
    refine ⟨|σ| * M1 + M2, fun x hx => (abs_add_le _ _).trans ?_⟩
    rw [abs_mul]
    have := h1 x hx; have := h2 x hx; gcongr⟩

theorem HH_smul_x (a : ℂ) (U : HH) : HH.x (a • U) = a • HH.x U := map_smul _ _ _

/-- **Theorem D (a)**, transported resistivity, uniformly in the profile class; `λ` solves `H(λ) = 1/(Dδ)` -/
theorem Da_t (hc : 0 < c) (hC : 1 ≤ C) {C1 : ℝ} (hC1 : 0 < C1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    ∃ d0 > 0, ∀ (P : Prof c C), P.Mono → ∀ k η : ℝ, 0 < k → 0 < η → k ^ 4 ≤ C1 * η → η ≤ d0 * k →
      (1 - ε) * (lam (1 / (P.D k * dl P.b k η)) * (k * P.b * dl P.b k η)) ≤ growth (Gt P.F P.V P.r k η) ∧
      growth (Gt P.F P.V P.r k η) ≤ (1 + ε) * (lam (1 / (P.D k * dl P.b k η)) * (k * P.b * dl P.b k η)) := by
  obtain ⟨Ko, Ki, l0, hKo, hKi, hl0, hl01, hg⟩ := glue hc hC hC1
  obtain ⟨M0, hM0, hw⟩ := weight_t hc hC
  obtain ⟨K, d1, hK, hd1, hd11, hE⟩ := E_pos hc hC hKo hKi hl0 hl01 hM0 hε hε1
  obtain ⟨d0, hd0, hg⟩ := hg d1 hd1
  refine ⟨d0, hd0, fun P hP k η hk hη hk4 hηk => ?_⟩
  obtain ⟨hT, hδ1, -⟩ := hg P k η hk hη hk4 hηk
  set δ := dl P.b k η with hδd
  set l := lam (1 / (P.D k * δ)) with hld
  have hδ := hT.hδ; have hl := hT.l_pos; have hb := P.b_pos
  set s := l * (k * P.b * δ) with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨e1, e2⟩ := s_scale (l := l) hb hk hη
  rw [← hδd, ← hs] at e1 e2
  have hσ : 0 ≤ s / η := by positivity
  have hr0 : ∀ x > 0, 0 ≤ P.r x := fun x hx => (div_pos (hP.F1_pos x (le_of_lt hx)) hb).le
  have hv : VP P l0 1 M0 d1 k δ l (s / η) (s ^ 2 / k ^ 2) (fun x => s / η * P.r x + P.V x) :=
    ⟨hk, hT.hk1, hδ, hδ1, hT.hl, hT.hl1, e1, e2, bdd_rV P _,
      fun x hx => add_nonneg (mul_nonneg hσ (hr0 x hx)) (hP.V_nonneg x (le_of_lt hx)), hw P _ hσ⟩
  obtain ⟨g1, g2⟩ := hE P k δ l _ _ _ hT hv
  rw [← EE_EV] at g1
  have hUA0 : UA hT ≠ 0 := by
    intro h0
    rw [h0] at g1
    simp only [EE, map_zero] at g1
    have : wq P.r (0:L2) = 0 := by
      unfold wq
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℂ 2 μp] with x hx; rw [hx]; simp
    have h2 : wq P.V (0:L2) = 0 := by
      unfold wq
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℂ 2 μp] with x hx; rw [hx]; simp
    have h3 : nk2 k (0:H1) = 0 := by unfold nk2; simp
    have h4 : Qr P k (0:H1) = 0 := by
      have := Qs_self P k 0; rw [show Qs P k 0 0 = 0 from by simpa using Qs_smul_left P k 0 0 0] at this
      exact_mod_cast this.symm
    rw [this, h2, h3, h4] at g1; simp at g1
  obtain ⟨γ, hγ, h0, -, hspec⟩ := (barston P hP hk hη).2 hT.hO.D_pos
  have hgr : growth (Gt P.F P.V P.r k η) = γ :=
    growth_eq _ hγ ((hspec γ (by simpa using hγ)).2 rfl) (fun z hz hz2 => by rw [(hspec z hz).1 hz2]; simp)
  rw [hgr]
  have hmon := mt_strictMono P hP hk hη
  have hwr : ∀ U : HH, 0 ≤ wq P.r (wL P U) := fun U => wq_nonneg hr0 _
  constructor
  · by_contra hcon
    push Not at hcon
    have hs' : 0 < (1 - ε) * s := mul_pos (by linarith) hs0
    have h5 := hmon hγ (show (1 - ε) * s ∈ Ioi 0 from hs') hcon
    rw [h0] at h5
    -- the trial pair has negative energy at `(1-ε)s`
    have h6 : EE P k η ((1 - ε) * s) (UA hT) < 0 := by
      have a1 : EE P k η ((1 - ε) * s) (UA hT) = EE P k η s (UA hT) - ε * s / η * wq P.r (wL P (UA hT)) -
          (2 * ε - ε ^ 2) * (s ^ 2 / k ^ 2 * nk2 k (HH.x (UA hT))) := by unfold EE; ring
      have a2 : 0 ≤ ε * s / η * wq P.r (wL P (UA hT)) := mul_nonneg (by positivity) (hwr _)
      have a3 : 0 ≤ s ^ 2 / k ^ 2 * nk2 k (HH.x (UA hT)) := mul_nonneg (by positivity) (nk2_nonneg _ _)
      have a4 : ε * (s ^ 2 / k ^ 2 * nk2 k (HH.x (UA hT))) ≤ (2 * ε - ε ^ 2) * (s ^ 2 / k ^ 2 * nk2 k (HH.x (UA hT))) := by
        gcongr; nlinarith
      rw [a1]; linarith
    have hp : HH.p0 (UA hT) ≠ 0 := by
      intro hp
      have := EE_coercive P hP hk hη hs' (UA hT) hp
      have h7 : 0 ≤ min (k ^ 2 / (k ^ 2 + C)) (((1 - ε) * s) ^ 2 / k ^ 2) * min 1 (k ^ 2) * ‖UA hT‖ ^ 2 := by
        have := P.C_pos; positivity
      linarith
    obtain ⟨-, hmin⟩ := mt_isLeast P hP hk hη hs'
    have h7 := hmin ⟨(HH.p0 (UA hT))⁻¹ • UA hT, by
      change HH.p0 _ = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hp], rfl⟩
    have h8 : EE P k η ((1 - ε) * s) ((HH.p0 (UA hT))⁻¹ • UA hT) = ‖(HH.p0 (UA hT))⁻¹‖ ^ 2 * EE P k η ((1 - ε) * s) (UA hT) := by
      rw [EE_EV, EE_EV]
      have q : ((EV P k (fun x => (1 - ε) * s / η * P.r x + P.V x) (((1 - ε) * s) ^ 2 / k ^ 2) ((HH.p0 (UA hT))⁻¹ • UA hT) : ℝ) : ℂ) =
          ((‖(HH.p0 (UA hT))⁻¹‖ ^ 2 * EV P k (fun x => (1 - ε) * s / η * P.r x + P.V x) (((1 - ε) * s) ^ 2 / k ^ 2) (UA hT) : ℝ) : ℂ) := by
        rw [← EV_eq P k (bdd_rV P _), map_smul, inner_smul_left, inner_smul_right, EV_eq P k (bdd_rV P _), ← mul_assoc,
          ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        push_cast; ring
      exact_mod_cast q
    rw [h8] at h7
    have : ‖(HH.p0 (UA hT))⁻¹‖ ^ 2 * EE P k η ((1 - ε) * s) (UA hT) < 0 :=
      mul_neg_of_pos_of_neg (by have := norm_pos_iff.2 (inv_ne_zero hp); positivity) h6
    linarith
  · by_contra hcon
    push Not at hcon
    have hs' : 0 < (1 + ε) * s := by positivity
    have h5 := hmon (show (1 + ε) * s ∈ Ioi 0 from hs') hγ hcon
    rw [h0] at h5
    obtain ⟨⟨U, hU, e⟩, -⟩ := mt_isLeast P hP hk hη hs'
    obtain ⟨α, Y, -, -, h6⟩ := g2 U
    rw [← EE_EV] at h6
    have a1 : EE P k η ((1 + ε) * s) U = EE P k η s U + ε * s / η * wq P.r (wL P U) +
        (2 * ε + ε ^ 2) * (s ^ 2 / k ^ 2 * nk2 k (HH.x U)) := by unfold EE; ring
    have a2 : 0 ≤ ε * s / η * wq P.r (wL P U) := mul_nonneg (by positivity) (hwr _)
    have a3 : 0 ≤ s ^ 2 / k ^ 2 * nk2 k (HH.x U) := mul_nonneg (by positivity) (nk2_nonneg _ _)
    have a4 : ε * (s ^ 2 / k ^ 2 * nk2 k (HH.x U)) ≤ (2 * ε + ε ^ 2) * (s ^ 2 / k ^ 2 * nk2 k (HH.x U)) := by
      gcongr; nlinarith
    have a5 : 0 ≤ NV2 P k (fun x => s / η * P.r x + P.V x) (s ^ 2 / k ^ 2) Y := by
      obtain ⟨-, n1, -⟩ := NV_parts (P := P) hk hv.hm0 (by positivity : 0 ≤ s ^ 2 / k ^ 2) Y
      rw [← n1]; positivity
    have a6 : 0 ≤ 1 / K * (δ * ‖α‖ ^ 2 + NV2 P k (fun x => s / η * P.r x + P.V x) (s ^ 2 / k ^ 2) Y) := by positivity
    rw [e] at a1
    linarith

end

end Tearing
