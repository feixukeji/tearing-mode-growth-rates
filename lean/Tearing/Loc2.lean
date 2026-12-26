import Tearing.Loc
import Tearing.Dual

/-! # Localisation of the eigenvalues near `γ_F` (constant resistivity), and Theorem A(ii), `Δ' < 0` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem power_cont {ε : ℝ} (hε : 0 < ε) : ∃ ε', 0 < ε' ∧ ∀ (ρ θ : ℝ), 0 < ρ → |θ| < Real.pi / 2 →
    ‖((ρ ^ (5/4:ℝ) : ℝ) : ℂ) * Complex.exp ((5 / 4 * θ : ℝ) * Complex.I) - 1‖ ≤ ε' →
    ‖(ρ : ℂ) * Complex.exp ((θ : ℝ) * Complex.I) - 1‖ ≤ ε := by
  have h : ContinuousAt (fun w : ℂ => w ^ (4/5 : ℂ)) 1 :=
    continuousAt_cpow_const (Or.inl (by simp))
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 h ε hε
  refine ⟨δ / 2, by positivity, fun ρ θ hρ hθ h2 => ?_⟩
  have h3 := h1 (x := ((ρ ^ (5/4:ℝ) : ℝ) : ℂ) * Complex.exp ((5 / 4 * θ : ℝ) * Complex.I))
    (by rw [dist_eq_norm]; linarith)
  rw [dist_eq_norm, Complex.one_cpow] at h3
  have hπ := Real.pi_pos
  have hr : 0 < ρ ^ (5/4:ℝ) := by positivity
  have harg : (((ρ ^ (5/4:ℝ) : ℝ) : ℂ) * Complex.exp ((5 / 4 * θ : ℝ) * Complex.I)).arg = 5 / 4 * θ := by
    rw [Complex.arg_real_mul _ hr, Complex.exp_mul_I]
    refine Complex.arg_cos_add_sin_mul_I ⟨?_, ?_⟩ <;> [skip; skip] <;> nlinarith [abs_lt.1 hθ]
  have hn : ‖((ρ ^ (5/4:ℝ) : ℝ) : ℂ) * Complex.exp ((5 / 4 * θ : ℝ) * Complex.I)‖ = ρ ^ (5/4:ℝ) := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have e : (((ρ ^ (5/4:ℝ) : ℝ) : ℂ) * Complex.exp ((5 / 4 * θ : ℝ) * Complex.I)) ^ (4/5 : ℂ) =
      (ρ : ℂ) * Complex.exp ((θ : ℝ) * Complex.I) := by
    have hw : ((ρ ^ (5/4:ℝ) : ℝ) : ℂ) * Complex.exp ((5 / 4 * θ : ℝ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
    have h45 : (4/5 : ℂ) = ((4/5 : ℝ) : ℂ) := by push_cast; norm_num
    rw [polar ((((ρ ^ (5/4:ℝ) : ℝ) : ℂ) * Complex.exp ((5 / 4 * θ : ℝ) * Complex.I)) ^ (4/5 : ℂ)), h45,
      Complex.norm_cpow_real, hn, ← Real.rpow_mul hρ.le]
    have : ((((ρ ^ (5/4:ℝ) : ℝ) : ℂ) * Complex.exp ((5 / 4 * θ : ℝ) * Complex.I)) ^ (((4/5 : ℝ)) : ℂ)).arg = θ := by
      rw [Complex.cpow_def_of_ne_zero hw, Complex.log, hn, harg]
      have : ((Real.log (ρ ^ (5/4:ℝ)) : ℂ) + ((5 / 4 * θ : ℝ) : ℂ) * Complex.I) * ((4/5 : ℝ) : ℂ) =
          ((4/5 * Real.log (ρ ^ (5/4:ℝ)) : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, ← Complex.ofReal_exp, Complex.arg_real_mul _ (Real.exp_pos _), Complex.exp_mul_I]
      refine Complex.arg_cos_add_sin_mul_I ⟨?_, ?_⟩ <;> nlinarith [abs_lt.1 hθ]
    rw [this]; norm_num
  rw [e] at h3
  exact h3.le

theorem ar_loc {err D T a1 a2 a3 e : ℝ} (h : err ≤ a1 + a2 + a3 * T) (hT : T ≤ err + D) (h1 : a1 ≤ e) (h2 : a2 ≤ e)
    (h3 : a3 ≤ e) (h30 : 0 ≤ a3) (he : e ≤ 1 / 2) (he0 : 0 ≤ e) (hT0 : 0 ≤ T) : err ≤ 2 * e * (2 + D) := by
  have b1 : a3 * T ≤ e * (err + D) := mul_le_mul h3 hT hT0 he0
  by_cases h0 : err ≤ 0
  · nlinarith
  · push Not at h0
    have : e * err ≤ 1 / 2 * err := by gcongr
    linarith

theorem localise (hc : 0 < c) (hC : 1 ≤ C) (P : Prof c C) (hP : P.Lev) {L : ℝ} (hL : 0 ≤ L)
    (hV : ∀ x, 0 < x → |P.V x - P.V 0| ≤ L * x) {ka kb d0 : ℝ} (hka : 0 < ka)
    (hkab : ka ≤ kb) (hd0 : 0 < d0) {ε : ℝ} (hε : 0 < ε) : ∃ η0, 0 < η0 ∧ ∀ (k η : ℝ) (z : ℂ), ka ≤ k → k ≤ kb →
      0 < η → η ≤ η0 → 0 < z.re → d0 ≤ P.D k → z ∉ (Gc P.F P.V k η).resolventSet →
      ‖z - gF P k η‖ ≤ ε * gF P k η := by
  have hC0 := C0_pos
  have hCp : 0 < C := by linarith
  have hkb : 0 < kb := hka.trans_le hkab
  have hb := P.b_pos
  obtain ⟨B, η1, hB, hη1, h1⟩ := eig_bounds hc hC P hP hka hkab hd0
  obtain ⟨B', η2, hB', hη2, h2⟩ := z_bound hc hC hka hkab hB
  obtain ⟨K, hK, h3⟩ := dual hc hC hka hkab hB hL
  obtain ⟨ε', hε', h4⟩ := power_cont hε
  -- small parameter
  set e := min (1 / 2) (min (ε' / 4) (ε' * d0 / 8)) with he
  have he0 : 0 < e := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have t1 : ∀ p : ℝ, 0 < p → ∀ Q : ℝ, ∀ᶠ A : ℝ in atTop, Q * A ^ (-p) ≤ e := by
    intro p hp Q
    have := (tendsto_rpow_neg_atTop hp).const_mul Q
    rw [mul_zero] at this
    exact this.eventually (eventually_le_nhds he0)
  obtain ⟨A0, hA0⟩ := eventually_atTop.1 (((t1 (1/2) (by norm_num) (C0 * C)).and (t1 (3/4) (by norm_num) K)).and
    ((t1 (1/4) (by norm_num) (K / C0)).and (eventually_ge_atTop (max 1 K))))
  set A1 := max 1 A0 with hA1
  have hA10 : 0 < A1 := one_pos.trans_le (le_max_left _ _)
  refine ⟨min (min η1 η2) (min 1 ((P.b * ka / A1) ^ 2 / B')), lt_min (lt_min hη1 hη2) (lt_min one_pos (by positivity)),
    fun k η z hka' hkb' hη hη0 hz hD hzr => ?_⟩
  have hk : 0 < k := hka.trans_le hka'
  have e1 : η ≤ η1 := hη0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : η ≤ η2 := hη0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : η ≤ 1 := hη0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : η ≤ (P.b * ka / A1) ^ 2 / B' := hη0.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [Gc_resolvent_iff P hk hη hz] at hzr
  push Not at hzr
  obtain ⟨U, hU, hU0⟩ := hzr
  obtain ⟨-, hEB⟩ := h1 k η z U hka' hkb' hη e1 hz hU hU0
  have hzb := h2 P k η z U hka' hkb' hη e2 hz hEB
  have hz0 : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hDp : 0 < P.D k := hd0.trans_le hD
  have hzB : ‖z‖ ≤ B' := hzb.trans (mul_le_of_le_one_right (by linarith) (Real.rpow_le_one hη.le e3 (by norm_num)))
  have hA : A1 ≤ ‖βz P.b k η z‖ := by
    rw [βz_norm hb hk, le_div_iff₀ (Real.sqrt_pos.2 (by positivity)), ← le_div_iff₀' hA10]
    rw [Real.sqrt_le_left (by positivity)]
    calc ‖z‖ * η ≤ B' * ((P.b * ka / A1) ^ 2 / B') := by gcongr
      _ = (P.b * ka / A1) ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ := hA0 _ ((le_max_right _ _).trans hA)
  have hdual := h3 P k η z U hka' hkb' hη hz hV ((le_max_right _ _).trans s4) hU hEB
  set A := ‖βz P.b k η z‖ with hAd
  have hApos : 0 < A := hA10.trans_le hA
  have hG : Gf P.b k η ‖z‖ = ‖z‖ / η * A ^ (-(1/2):ℝ) := by rw [hAd, βz_norm hb hk]; rfl
  set g := gF P k η with hg
  have hg0 : 0 < g := gF_pos P hk hη hDp
  set ρ := ‖z‖ / g with hρ
  have hρ0 : 0 < ρ := by positivity
  have hG2 : Gf P.b k η ‖z‖ = ρ ^ (5/4:ℝ) * (P.D k / C0) := by
    rw [← Gf_gF P hk hη hDp hρ0, ← hg]; congr 1; rw [hρ]; field_simp
  set X := (Gf P.b k η ‖z‖ : ℂ) * Complex.exp ((5 / 4 * z.arg : ℝ) * Complex.I) with hX
  have hGp : 0 ≤ Gf P.b k η ‖z‖ := by rw [hG]; positivity
  have hXn : ‖C0 * X‖ = C0 * Gf P.b k η ‖z‖ := by
    rw [hX, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hC0.le, Real.norm_of_nonneg hGp]
  have hβn : ‖βz P.b k η z ^ (-(1/2) : ℂ)‖ = A ^ (-(1/2):ℝ) := by
    have : (-(1/2) : ℂ) = ((-(1/2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_cpow_real]
  have hVb : |P.V 0| ≤ C := P.V_le le_rfl
  have herr : ‖C0 * X - P.D k‖ ≤ C0 * C * A ^ (-(1/2):ℝ) + K * A ^ (-(3/4):ℝ) +
      K / C0 * A ^ (-(1/4):ℝ) * ‖C0 * X‖ := by
    have f1 : C0 * X - P.D k = (-(P.D k : ℂ) + C0 * βz P.b k η z ^ (-(1/2) : ℂ) * (z / η + P.V 0)) -
        C0 * βz P.b k η z ^ (-(1/2) : ℂ) * P.V 0 := by
      rw [hX, ← βz_half_mul hb hk hη hz]; ring
    rw [f1]
    refine (norm_sub_le _ _).trans ?_
    have f2 : ‖C0 * βz P.b k η z ^ (-(1/2) : ℂ) * P.V 0‖ ≤ C0 * C * A ^ (-(1/2):ℝ) := by
      rw [norm_mul, norm_mul, hβn, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hC0.le, Real.norm_eq_abs]
      calc _ ≤ C0 * A ^ (-(1/2):ℝ) * C := by gcongr
        _ = _ := by ring
    have f3 : K * A ^ (-(3/4) : ℝ) * (1 + ‖z‖ / η) = K * A ^ (-(3/4):ℝ) + K / C0 * A ^ (-(1/4):ℝ) * ‖C0 * X‖ := by
      have : A ^ (-(3/4) : ℝ) = A ^ (-(1/4) : ℝ) * A ^ (-(1/2) : ℝ) := by
        rw [← Real.rpow_add hApos]; norm_num
      rw [hXn, hG, mul_add, mul_one]
      nth_rewrite 2 [this]
      field_simp
    linarith
  have hT : ‖C0 * X‖ ≤ ‖C0 * X - P.D k‖ + P.D k := by
    have := norm_add_le (C0 * X - P.D k) (P.D k : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hDp.le] at this; exact this
  have hfin := ar_loc herr hT s1 s2 s3 (by positivity) (min_le_left _ _) he0.le (norm_nonneg _)
  have hz3 : ‖((ρ ^ (5/4:ℝ) : ℝ) : ℂ) * Complex.exp ((5 / 4 * z.arg : ℝ) * Complex.I) - 1‖ ≤ ε' := by
    have g1 : C0 * X - P.D k = P.D k * (((ρ ^ (5/4:ℝ) : ℝ) : ℂ) * Complex.exp ((5 / 4 * z.arg : ℝ) * Complex.I) - 1) := by
      rw [hX, hG2]
      have : (C0:ℂ) ≠ 0 := by exact_mod_cast hC0.ne'
      push_cast; field_simp
    rw [g1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDp.le] at hfin
    refine le_of_mul_le_mul_left (hfin.trans ?_) hDp
    have g2 : e ≤ ε' / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have g3 : e ≤ ε' * d0 / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have g4 : ε' * d0 ≤ ε' * P.D k := by gcongr
    have g5 : e * P.D k ≤ ε' / 4 * P.D k := by gcongr
    linarith
  have hz4 := h4 ρ z.arg hρ0 (arg_lt hz) hz3
  have hgc : (g:ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
  have g6 : z - g = g * ((ρ : ℂ) * Complex.exp ((z.arg : ℝ) * Complex.I) - 1) := by
    rw [hρ]
    nth_rewrite 1 [polar z]
    push_cast; field_simp
  rw [g6, norm_mul, Complex.norm_real, Real.norm_of_nonneg hg0.le, mul_comm]
  gcongr

/-- Theorem A (ii), stable side: `D ≤ -d0 < 0` on a compact range of wavenumbers -/
theorem stable_c (hc : 0 < c) (hC : 1 ≤ C) (P : Prof c C) (hP : P.Lev) {ka kb d0 : ℝ} (hka : 0 < ka)
    (hkab : ka ≤ kb) (hd0 : 0 < d0) : ∃ η0, 0 < η0 ∧ ∀ (k η : ℝ) (z : ℂ), ka ≤ k → k ≤ kb →
      0 < η → η ≤ η0 → 0 < z.re → P.D k ≤ -d0 → z ∈ (Gc P.F P.V k η).resolventSet := by
  obtain ⟨B, η1, hB, hη1, h1⟩ := eig_bounds hc hC P hP hka hkab hd0
  refine ⟨η1, hη1, fun k η z hka' hkb' hη hη0 hz hD => ?_⟩
  rw [Gc_resolvent_iff P (hka.trans_le hka') hη hz]
  intro U hU
  by_contra h
  exact absurd (h1 k η z U hka' hkb' hη hη0 hz hU h).1 (not_lt.2 hD)

end

end Tearing
