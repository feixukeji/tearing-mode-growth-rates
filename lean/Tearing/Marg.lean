import Tearing.Loc2

/-! # Proposition 3.6: stability at and above the marginal wavenumber when `V(0) > 0` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem cos_516 : 1 / 2 ≤ Real.cos (5 * Real.pi / 16) := by
  rw [← Real.cos_pi_div_three]
  have := Real.pi_pos
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

/-- three numbers with arguments `0, 5θ/4, θ/4` cannot cancel -/
theorem no_cancel {x y v θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) (hθ : |θ| < Real.pi / 2) :
    (y + v) / 2 ≤ ‖(x : ℂ) + y * Complex.exp ((5 / 4 * θ : ℝ) * Complex.I) + v * Complex.exp ((1 / 4 * θ : ℝ) * Complex.I)‖ := by
  have hπ := Real.pi_pos
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, |0 - φ| ≤ 5 * Real.pi / 16 ∧ |5 / 4 * θ - φ| ≤ 5 * Real.pi / 16 ∧
      |1 / 4 * θ - φ| ≤ 5 * Real.pi / 16 := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hθ
    rcases le_total 0 θ with h | h
    · refine ⟨5 * Real.pi / 16, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
    · refine ⟨-(5 * Real.pi / 16), ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨p1, p2, p3⟩ := hφ
  have key : ∀ (r a : ℝ), 0 ≤ r → |a - φ| ≤ 5 * Real.pi / 16 →
      r / 2 ≤ ((r : ℂ) * Complex.exp ((a : ℝ) * Complex.I) * Complex.exp ((-φ : ℝ) * Complex.I)).re := by
    intro r a hr ha
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, ← sub_eq_add_neg]
    have : 1 / 2 ≤ Real.cos (a - φ) := cos_516.trans (by
      rw [← Real.cos_abs (a - φ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ha)
    nlinarith
  have k1 := key x 0 hx p1
  have k2 := key y _ hy p2
  have k3 := key v _ hv p3
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at k1
  set S := (x : ℂ) + y * Complex.exp ((5 / 4 * θ : ℝ) * Complex.I) + v * Complex.exp ((1 / 4 * θ : ℝ) * Complex.I) with hS
  have h1 : ‖S * Complex.exp ((-φ : ℝ) * Complex.I)‖ = ‖S‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 := Complex.re_le_norm (S * Complex.exp ((-φ : ℝ) * Complex.I))
  rw [h1, hS, add_mul, add_mul, Complex.add_re, Complex.add_re] at h2
  linarith

/-- **Proposition 3.6** -/
theorem stable_marginal (hc : 0 < c) (hC : 1 ≤ C) (P : Prof c C) (hP : P.Lev) {L : ℝ} (hL : 0 ≤ L)
    (hV : ∀ x, 0 < x → |P.V x - P.V 0| ≤ L * x) (hV0 : 0 < P.V 0) {ka : ℝ} (hka : 0 < ka)
    (hD : ∀ k, ka ≤ k → P.D k ≤ 0) : ∃ η0, 0 < η0 ∧ ∀ (k η : ℝ) (z : ℂ), ka ≤ k → 0 < η → η ≤ η0 → 0 < z.re →
      z ∈ (Gc P.F P.V k η).resolventSet := by
  have hC0 := C0_pos
  have hCp : 0 < C := by linarith
  set kb := ka + √C + 1 with hkbd
  have hsC := Real.sqrt_nonneg C
  have hkab : ka ≤ kb := by linarith
  have hkb : 0 < kb := hka.trans_le hkab
  have hb := P.b_pos
  obtain ⟨B, η1, hB, hη1, h1⟩ := eig_bounds hc hC P hP hka hkab one_pos
  obtain ⟨B', η2, hB', hη2, h2⟩ := z_bound hc hC hka hkab hB
  obtain ⟨K, hK, h3⟩ := dual hc hC hka hkab hB hL
  set v := min 1 (P.V 0) with hv
  have hv0 : 0 < v := lt_min one_pos hV0
  have t1 : Tendsto (fun A : ℝ => K * A ^ (-(1/4):ℝ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).const_mul K
    rwa [mul_zero] at this
  obtain ⟨A0, hA0⟩ := eventually_atTop.1 ((t1.eventually (eventually_lt_nhds (show 0 < C0 * v / 2 by positivity))).and
    (eventually_ge_atTop (max 1 K)))
  set A1 := max 1 A0 with hA1
  have hA10 : 0 < A1 := one_pos.trans_le (le_max_left _ _)
  refine ⟨min (min η1 η2) (min 1 ((P.b * ka / A1) ^ 2 / B')), lt_min (lt_min hη1 hη2) (lt_min one_pos (by positivity)),
    fun k η z hka' hη hη0 hz => ?_⟩
  have hk : 0 < k := hka.trans_le hka'
  rcases lt_or_ge kb k with hkb' | hkb'
  · refine stable_large_k P hk hη hz ⟨C, ?_, fun x hx => P.V_le hx⟩
    calc C = √C ^ 2 := (Real.sq_sqrt hCp.le).symm
      _ < k ^ 2 := by gcongr; linarith
  have e1 : η ≤ η1 := hη0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : η ≤ η2 := hη0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : η ≤ 1 := hη0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : η ≤ (P.b * ka / A1) ^ 2 / B' := hη0.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [Gc_resolvent_iff P hk hη hz]
  by_contra hzr
  push Not at hzr
  obtain ⟨U, hU, hU0⟩ := hzr
  obtain ⟨-, hEB⟩ := h1 k η z U hka' hkb' hη e1 hz hU hU0
  have hzb := h2 P k η z U hka' hkb' hη e2 hz hEB
  have hz0 : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hzB : ‖z‖ ≤ B' := hzb.trans (mul_le_of_le_one_right (by linarith) (Real.rpow_le_one hη.le e3 (by norm_num)))
  have hA : A1 ≤ ‖βz P.b k η z‖ := by
    rw [βz_norm hb hk, le_div_iff₀ (Real.sqrt_pos.2 (by positivity)), ← le_div_iff₀' hA10]
    rw [Real.sqrt_le_left (by positivity)]
    calc ‖z‖ * η ≤ B' * ((P.b * ka / A1) ^ 2 / B') := by gcongr
      _ = (P.b * ka / A1) ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨s1, s4⟩ := hA0 _ ((le_max_right _ _).trans hA)
  have hdual := h3 P k η z U hka' hkb' hη hz hV ((le_max_right _ _).trans s4) hU hEB
  set A := ‖βz P.b k η z‖ with hAd
  have hApos : 0 < A := hA10.trans_le hA
  have hG : Gf P.b k η ‖z‖ = ‖z‖ / η * A ^ (-(1/2):ℝ) := by rw [hAd, βz_norm hb hk]; rfl
  have f1 : -(P.D k : ℂ) + C0 * βz P.b k η z ^ (-(1/2) : ℂ) * (z / η + P.V 0) =
      ((-P.D k : ℝ) : ℂ) + ((C0 * (‖z‖ / η * A ^ (-(1/2):ℝ)) : ℝ) : ℂ) * Complex.exp ((5 / 4 * z.arg : ℝ) * Complex.I) +
      ((C0 * (A ^ (-(1/2):ℝ) * P.V 0) : ℝ) : ℂ) * Complex.exp ((1 / 4 * z.arg : ℝ) * Complex.I) := by
    have g1 := βz_half_mul (b := P.b) (k := k) hb hk hη hz
    have g2 := βz_half (b := P.b) (k := k) hb hk hη hz
    rw [mul_add, mul_assoc, g1, hG, g2, hAd, βz_norm hb hk]
    push_cast; ring_nf
  rw [f1] at hdual
  have h5 := (no_cancel (by linarith [hD k hka']) (by positivity) (by positivity) (arg_lt hz)).trans hdual
  have h6 : A ^ (-(3/4) : ℝ) = A ^ (-(1/4) : ℝ) * A ^ (-(1/2) : ℝ) := by
    rw [← Real.rpow_add hApos]; norm_num
  have h7 : C0 * v / 2 * A ^ (-(1/2):ℝ) * (1 + ‖z‖ / η) ≤ (C0 * (‖z‖ / η * A ^ (-(1/2):ℝ)) + C0 * (A ^ (-(1/2):ℝ) * P.V 0)) / 2 := by
    have g1 : v * (1 + ‖z‖ / η) ≤ P.V 0 + ‖z‖ / η := by
      have : v * (‖z‖ / η) ≤ 1 * (‖z‖ / η) := by gcongr; exact min_le_left _ _
      have : v ≤ P.V 0 := min_le_right _ _
      linarith
    calc _ = C0 * A ^ (-(1/2):ℝ) / 2 * (v * (1 + ‖z‖ / η)) := by ring
      _ ≤ C0 * A ^ (-(1/2):ℝ) / 2 * (P.V 0 + ‖z‖ / η) := by gcongr
      _ = _ := by ring
  have h8 : K * A ^ (-(3/4) : ℝ) * (1 + ‖z‖ / η) < C0 * v / 2 * A ^ (-(1/2):ℝ) * (1 + ‖z‖ / η) := by
    rw [h6, ← mul_assoc]
    have : 0 < 1 + ‖z‖ / η := by positivity
    gcongr
  linarith

end

end Tearing
