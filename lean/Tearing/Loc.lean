import Tearing.EigC

/-! # Lemmas 3.2, 3.3: `|z| ≤ B η^{3/5}` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem psi_bound (P : Prof c C) {k η B Kd cd : ℝ} {z : ℂ} {U : HH} (hk : 0 < k) (hB : 0 ≤ B) (hcd : 0 < cd)
    (hen : ‖P.e k‖ ≤ Kd) (hcoer : ∀ χ : H1, χ ∈ H10 → cd * ‖χ‖ ^ 2 ≤ Qr P k χ) (h : EB3 P k η B z U) :
    ‖HH.p1 U‖ ≤ (Kd + √(B / cd)) * ‖HH.p0 U‖ ∧ ‖H1.d (HH.p1 U)‖ ≤ (Kd + √(B / cd)) * ‖HH.p0 U‖ := by
  set p := ‖HH.p0 U‖ with hp
  have hp0 := h.p_pos
  have hχm : HH.p1 U - HH.p0 U • P.e k ∈ H10 := sub_mem hk (HH.p1 U)
  have hχn : ‖HH.p1 U - HH.p0 U • P.e k‖ ≤ √(B / cd) * p := by
    have h5 := (hcoer _ hχm).trans h.Q_le
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hcd]; linarith
  have hψn : ‖HH.p1 U‖ ≤ (Kd + √(B / cd)) * p := by
    have e : HH.p1 U = HH.p0 U • P.e k + (HH.p1 U - HH.p0 U • P.e k) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    calc _ ≤ p * Kd + √(B / cd) * p := by gcongr
      _ = _ := by ring
  refine ⟨hψn, le_trans ?_ hψn⟩
  have := H1.norm_sq (HH.p1 U)
  apply le_of_sq_le_sq _ (norm_nonneg _); nlinarith [sq_nonneg ‖H1.toL2 (HH.p1 U)‖]

/-- lower bound of the slip gives the bound of the eigenvalue -/
theorem z_bound (hc : 0 < c) (hC : 1 ≤ C) {ka kb B : ℝ} (hka : 0 < ka) (hkab : ka ≤ kb) (hB : 1 ≤ B) :
    ∃ B' η0, 1 ≤ B' ∧ 0 < η0 ∧ ∀ (P : Prof c C) (k η : ℝ) (z : ℂ) (U : HH), ka ≤ k → k ≤ kb → 0 < η → η ≤ η0 →
      0 < z.re → EB3 P k η B z U → ‖z‖ ≤ B' * η ^ (3/5:ℝ) := by
  have hkb : 0 < kb := hka.trans_le hkab
  have hC0 : 0 < C := by linarith
  obtain ⟨Kd, cd, hKd, hcd, hKk⟩ := compact_k (C := C) hc hC hka hkab
  set Kψ := Kd + √(B / cd) with hKψ
  have hKψ0 : 0 < Kψ := by have := Real.sqrt_nonneg (B / cd); linarith
  set X2 := C * (kb * √(2 * B)) with hX2
  have hX20 : 0 < X2 := by positivity
  set t0 := min 1 (1 / (4 * (Kψ + X2 + 1))) with ht0
  have ht00 : 0 < t0 := lt_min one_pos (by positivity)
  have ht1 : t0 ≤ 1 := min_le_left _ _
  have ht2 : (Kψ + X2 + 1) * t0 ≤ 1 / 4 := by
    calc _ ≤ (Kψ + X2 + 1) * (1 / (4 * (Kψ + X2 + 1))) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  set M := 8 * B / t0 ^ 2 with hM
  have hM0 : 0 < M := by positivity
  have hM1 : 1 ≤ M := by
    rw [hM, le_div_iff₀ (by positivity)]; nlinarith [pow_le_one₀ (n := 2) ht00.le ht1]
  refine ⟨M, min 1 (1 / (2 * M)), hM1, lt_min one_pos (by positivity), fun P k η z U hka' hkb' hη hη0 hz h => ?_⟩
  have hη1 : η ≤ 1 := hη0.trans (min_le_left _ _)
  have hη2 : η ≤ 1 / (2 * M) := hη0.trans (min_le_right _ _)
  have hk : 0 < k := hka.trans_le hka'
  have hz0 : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hzre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  obtain ⟨-, hen, -, hcoer⟩ := hKk P k hka' hkb'
  obtain ⟨-, hdψ⟩ := psi_bound P hk (by linarith) hcd hen hcoer h
  rw [← hKψ] at hdψ
  have hηp : η ≤ η ^ (3/5:ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hη hη1 (show (3/5:ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
  rcases le_or_gt ‖z‖ η with hzη | hzη
  · calc ‖z‖ ≤ 1 * η ^ (3/5:ℝ) := by rw [one_mul]; exact hzη.trans hηp
      _ ≤ _ := by gcongr
  set p := ‖HH.p0 U‖ with hp
  have hp0 := h.p_pos
  have hdξ : ‖H1.d (HH.x U)‖ ≤ kb / ‖z‖ * √(2 * B) * p := by
    refine (d_le_nk k _).trans ?_
    have h5 := h.K_le
    rw [← nk_sq] at h5
    have h6 : (‖z‖ / k * nk k (HH.x U)) ^ 2 ≤ (√(2 * B) * p) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have : η / ‖z‖ ≤ 1 := (div_le_one hz0).2 hzη.le
      calc _ = ‖z‖ ^ 2 / k ^ 2 * nk k (HH.x U) ^ 2 := by ring
        _ ≤ B * (1 + η / ‖z‖) * p ^ 2 := h5
        _ ≤ B * (1 + 1) * p ^ 2 := by gcongr
        _ = _ := by ring
    have h7 := le_of_sq_le_sq h6 (by positivity)
    have h8 := nk_nonneg k (HH.x U)
    calc nk k (HH.x U) = k / ‖z‖ * (‖z‖ / k * nk k (HH.x U)) := by field_simp
      _ ≤ kb / ‖z‖ * (√(2 * B) * p) := by gcongr
      _ = _ := by ring
  set m := min 1 ‖z‖ with hm
  have hm0 : 0 < m := lt_min one_pos hz0
  -- `X = (t0 m^{1/3})²`
  set r := t0 * m ^ (1/3:ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hm3 : (m ^ (1/3:ℝ)) ^ 3 = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
  have hm31 : m ^ (1/3:ℝ) ≤ 1 := Real.rpow_le_one hm0.le (min_le_left _ _) (by norm_num)
  have hrt : r ≤ t0 := mul_le_of_le_one_right ht00.le hm31
  have hr1 : r ≤ 1 := hrt.trans ht1
  have h1 := wq_lower P (bdd_const 1) (fun _ _ => zero_le_one) (m0 := 1) (X := r ^ 2) (by positivity)
    (pow_le_one₀ hr0.le hr1) (fun _ _ => le_rfl) zero_le_one U hdψ hdξ
    (by
      rw [Real.sqrt_sq hr0.le, ← hp]
      have : Kψ * r ≤ 1 / 4 := by
        calc _ ≤ (Kψ + X2 + 1) * t0 := by gcongr; linarith
          _ ≤ _ := ht2
      calc _ = (Kψ * r) * p := by ring
        _ ≤ 1 / 4 * p := by gcongr
        _ = _ := by ring)
    (by
      rw [Real.sqrt_sq hr0.le, ← hp]
      have e1 : r ^ 2 * r ≤ t0 * ‖z‖ := by
        calc r ^ 2 * r = t0 ^ 3 * (m ^ (1/3:ℝ)) ^ 3 := by rw [hr]; ring
          _ = t0 ^ 3 * m := by rw [hm3]
          _ ≤ t0 * ‖z‖ := by
              have : t0 ^ 3 ≤ t0 := by nlinarith [pow_le_one₀ (n := 2) ht00.le ht1, sq_nonneg t0]
              gcongr; exact min_le_right _ _
      calc C * (kb / ‖z‖ * √(2 * B) * p) * (r ^ 2 * r) ≤ C * (kb / ‖z‖ * √(2 * B) * p) * (t0 * ‖z‖) := by gcongr
        _ = (X2 * t0) * p := by rw [hX2]; field_simp
        _ ≤ 1 / 4 * p := by
            gcongr
            refine le_trans ?_ ht2
            gcongr; linarith
        _ = _ := by ring)
  rw [wq_const, one_mul, one_mul, ← hp] at h1
  have h2 : ‖z‖ ^ 2 * r ^ 2 ≤ 8 * B * (‖z‖ * η) := by
    have h3 : ‖z‖ ^ 2 * ((p / 2) ^ 2 * r ^ 2) ≤ B * (z.re * η + η ^ 2) * p ^ 2 := by
      calc _ ≤ ‖z‖ ^ 2 * ‖wL P U‖ ^ 2 := by gcongr
        _ = (‖z‖ * ‖wL P U‖) ^ 2 := by ring
        _ ≤ _ := h.w_le
    have h4 : z.re * η + η ^ 2 ≤ 2 * (‖z‖ * η) := by nlinarith
    have h5 : (‖z‖ ^ 2 * r ^ 2) * (p ^ 2 / 4) ≤ (8 * B * (‖z‖ * η)) * (p ^ 2 / 4) := by
      calc _ = ‖z‖ ^ 2 * ((p / 2) ^ 2 * r ^ 2) := by ring
        _ ≤ _ := h3
        _ ≤ B * (2 * (‖z‖ * η)) * p ^ 2 := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h5 (by positivity)
  have h3 : ‖z‖ * (m ^ (1/3:ℝ)) ^ 2 ≤ M * η := by
    have h4 : ‖z‖ * (‖z‖ * r ^ 2) ≤ ‖z‖ * (8 * B * η) := by linarith
    have h5 := le_of_mul_le_mul_left h4 hz0
    rw [hM, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc _ = ‖z‖ * r ^ 2 := by rw [hr]; ring
      _ ≤ _ := h5
  rcases le_or_gt 1 ‖z‖ with h1z | h1z
  · exfalso
    have : m = 1 := min_eq_left h1z
    rw [this, Real.one_rpow, one_pow, mul_one] at h3
    have h6 : M * η ≤ 1 / 2 := by
      calc _ ≤ M * (1 / (2 * M)) := by gcongr
        _ = _ := by field_simp
    linarith
  · have : m = ‖z‖ := min_eq_right h1z.le
    rw [this] at h3
    have h7 : ‖z‖ ^ (5/3:ℝ) ≤ M * η := by
      have : ‖z‖ ^ (5/3:ℝ) = ‖z‖ * (‖z‖ ^ (1/3:ℝ)) ^ 2 := by
        nth_rewrite 2 [← Real.rpow_one ‖z‖]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le, ← Real.rpow_add hz0]; norm_num
      rw [this]; exact h3
    calc ‖z‖ = (‖z‖ ^ (5/3:ℝ)) ^ (3/5:ℝ) := by rw [← Real.rpow_mul hz0.le]; norm_num
      _ ≤ (M * η) ^ (3/5:ℝ) := by gcongr
      _ = M ^ (3/5:ℝ) * η ^ (3/5:ℝ) := Real.mul_rpow hM0.le hη.le
      _ ≤ _ := by
          gcongr
          have := Real.rpow_le_rpow_of_exponent_le hM1 (show (3/5:ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this

end

end Tearing
