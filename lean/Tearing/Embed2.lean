import Tearing.Embed

/-! # No eigenvalues near the imaginary axis: a-priori bounds -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- the slip as an `H¹` function -/
def wH (P : Prof c C) (U : HH) : H1 := HH.p1 U - mulH P.C1F (HH.x U)

theorem wH_toL2 (P : Prof c C) (U : HH) : H1.toL2 (wH P U) = wL P U := by
  rw [wH, map_sub, mulH_toL2]; rfl

/-- a-priori bounds of a (near-)neutral eigenvector in terms of `S = ‖Vψ‖` -/
structure APB (P : Prof c C) (U : HH) (ξ1 w1 : H1) (N e : ℝ) : Prop where
  hξ1 : H1.toL2 ξ1 = H1.d (HH.x U)
  hw1 : H1.toL2 w1 = H1.d (wH P U)
  w_le : ‖wL P U‖ ≤ e * ‖Vψ P U‖
  ξ_le : ‖H1.toL2 (HH.x U)‖ ≤ N * ‖Vψ P U‖
  dξ_le : ‖H1.d (HH.x U)‖ ≤ N * ‖Vψ P U‖
  ξs : ∀ x, ‖H1.f (HH.x U) x‖ ≤ N * ‖Vψ P U‖
  ξ1s : ∀ x, ‖H1.f ξ1 x‖ ≤ N * ‖Vψ P U‖
  dw1 : ‖H1.d w1‖ ≤ N * ‖Vψ P U‖
  w1s : ∀ x, ‖H1.f w1 x‖ ≤ N * ‖Vψ P U‖
  dw : ‖H1.d (wH P U)‖ ≤ N * ‖Vψ P U‖

set_option maxHeartbeats 1000000 in
theorem apriori (hc : 0 < c) (hC : 1 ≤ C) {ka kb τ : ℝ} (hka : 0 < ka) (hτ : 0 < τ) : ∃ N, 1 ≤ N ∧
    ∀ (P : Prof c C) (k η : ℝ) (z : ℂ) (U : HH), ka ≤ k → k ≤ kb → 0 < η → η ≤ τ → τ ≤ ‖z‖ →
      (∀ W, ⟪W, PcOp P k η z U⟫ = 0) → ‖z‖ / η * ‖wL P U‖ ≤ ‖Vψ P U‖ →
      nk k (HH.x U) ≤ 2 * C * (k / ‖z‖ ^ 2) * ‖Vψ P U‖ ∧ ∃ ξ1 w1, APB P U ξ1 w1 N (η / τ) := by
  have hC0 : 0 < C := by linarith
  set K0 := kb ^ 2 + 1 with hK0
  have hK00 : 0 < K0 := by positivity
  set N1 := 2 * C * (K0 / τ ^ 2) with hN1
  have hN10 : 0 < N1 := by positivity
  set N2 := N1 / ka with hN2
  have hN20 : 0 < N2 := by positivity
  set N3 := K0 / τ ^ 2 * (C * 2) + K0 * N2 with hN3
  have hN30 : 0 < N3 := by positivity
  set N4 := 1 + C * N2 with hN4
  have hN40 : 0 < N4 := by positivity
  set N5 := K0 * N4 + 3 + (C * (C * N2) + C * N1) + (C * N1 + C * N3) with hN5
  have hN50 : 0 < N5 := by positivity
  set N6 := N4 + 1 + C * N2 + C * N1 with hN6
  have hN60 : 0 < N6 := by positivity
  refine ⟨1 + N1 + N2 + N3 + N5 + N6, by linarith, fun P k η z U hka' hkb' hη hητ hz hU hw => ?_⟩
  have hk : 0 < k := hka.trans_le hka'
  have hz0 : 0 < ‖z‖ := hτ.trans_le hz
  have hzc : z ≠ 0 := norm_pos_iff.1 hz0
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hk2 : k ^ 2 ≤ K0 := by
    have : k ^ 2 ≤ kb ^ 2 := by gcongr
    rw [hK0]; linarith
  have hk1 : k ≤ K0 := by nlinarith [sq_nonneg (k - 1)]
  set S := ‖Vψ P U‖ with hS
  have hS0 : 0 ≤ S := norm_nonneg _
  set ψ := HH.p1 U with hψ
  set ξ := HH.p2 U with hξ
  have hxU : HH.x U = (ξ : H1) := rfl
  set g : L2 := (z / η) • wL P U + Vψ P U with hg
  have w_le : ‖wL P U‖ ≤ η / τ * S := by
    have h1 : ‖wL P U‖ ≤ η / ‖z‖ * S := by
      calc ‖wL P U‖ = η / ‖z‖ * (‖z‖ / η * ‖wL P U‖) := by field_simp
        _ ≤ _ := by gcongr
    exact h1.trans (by gcongr)
  have w_le1 : ‖wL P U‖ ≤ S := w_le.trans (mul_le_of_le_one_left hS0 ((div_le_one hτ).2 hητ))
  have g_le : ‖g‖ ≤ 2 * S := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le]; linarith
  -- strong form
  have hweak : ∀ (χ : H1) (ζ : H10), Qs P k ψ χ + ⟪wv P χ ζ, g⟫ + ipk k (((z ^ 2 / k ^ 2 : ℂ) • ξ : H10) : H1) ζ = 0 := by
    intro χ ζ
    have := hU (HH.mk χ ζ)
    rw [inner_PcOp] at this
    simp only [Pc, HH.p1_mk, HH.x_mk] at this
    rw [Submodule.coe_smul, ipk_smul_left, ← hxU, hg, wL_apply]
    exact this
  obtain ⟨⟨ψ1, s1, s0, s3⟩, hX⟩ := (weak_iff P hk ψ _ g).1 hweak
  have hipk : ∀ v : H10, ipk k (ξ:H1) v = (k ^ 2 / z ^ 2 : ℂ) * ⟪H1.toL2 (v:H1), mulL P.F g⟫ := by
    intro v
    have := ipk_LDinv hk (mulL P.F g) v
    rw [← hX, Submodule.coe_smul, ipk_smul_left] at this
    rw [← this]; field_simp
  -- `ξ`
  have hn0 := nk_nonneg k (ξ:H1)
  have hkk : ‖(k ^ 2 / z ^ 2 : ℂ)‖ = k ^ 2 / ‖z‖ ^ 2 := by
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
  have nξ' : nk k (ξ:H1) ≤ 2 * C * (k / ‖z‖ ^ 2) * S := by
    have h1 : nk k (ξ:H1) ^ 2 = ‖(k ^ 2 / z ^ 2 : ℂ) * ⟪H1.toL2 (ξ:H1), mulL P.F g⟫‖ := by
      rw [← hipk, ipk_self, Complex.norm_real, Real.norm_of_nonneg (nk2_nonneg _ _), nk_sq]
    rw [norm_mul, hkk] at h1
    have h2 : nk k (ξ:H1) ^ 2 ≤ k ^ 2 / ‖z‖ ^ 2 * ((nk k (ξ:H1) / k) * (C * (2 * S))) := by
      rw [h1]
      have h3 : ‖H1.toL2 (ξ:H1)‖ ≤ nk k (ξ:H1) / k := by rw [le_div_iff₀ hk, mul_comm]; exact L2_le_nk hk _
      gcongr
      refine (norm_inner_le_norm _ _).trans ?_
      gcongr
      exact (F_norm_le P g).trans (by gcongr)
    rcases hn0.eq_or_lt with h4 | h4
    · rw [← h4]; positivity
    · have : nk k (ξ:H1) * nk k (ξ:H1) ≤ (2 * C * (k / ‖z‖ ^ 2) * S) * nk k (ξ:H1) := by
        calc _ = nk k (ξ:H1) ^ 2 := by ring
          _ ≤ _ := h2
          _ = _ := by field_simp
      exact le_of_mul_le_mul_right this h4
  have hkz : k / ‖z‖ ^ 2 ≤ K0 / τ ^ 2 := by gcongr
  have hkz2 : k ^ 2 / ‖z‖ ^ 2 ≤ K0 / τ ^ 2 := by gcongr
  have nξ : nk k (ξ:H1) ≤ N1 * S := nξ'.trans (by rw [hN1]; gcongr)
  have dξ : ‖H1.d (ξ:H1)‖ ≤ N1 * S := (d_le_nk k _).trans nξ
  have lξ : ‖H1.toL2 (ξ:H1)‖ ≤ N2 * S := by
    have := L2_le_nk hk (ξ:H1)
    rw [hN2, div_mul_eq_mul_div, le_div_iff₀ hka, mul_comm]
    calc _ ≤ k * ‖H1.toL2 (ξ:H1)‖ := by gcongr
      _ ≤ _ := this.trans nξ
  obtain ⟨ξ1, r1, r2⟩ := regularity (u := (ξ:H1)) (g := (k ^ 2 / z ^ 2 : ℂ) • mulL P.F g - (k:ℂ) ^ 2 • H1.toL2 (ξ:H1))
    (fun v => by
      have := hipk v
      unfold ipk at this
      rw [inner_sub_right, inner_smul_right, inner_smul_right, ← this]; ring)
  have dξ1 : ‖H1.d ξ1‖ ≤ N3 * S := by
    rw [r2, norm_neg]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, hkk, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
    calc _ ≤ K0 / τ ^ 2 * (C * (2 * S)) + K0 * (N2 * S) := by
          gcongr; exact (F_norm_le P g).trans (by gcongr)
      _ = _ := by rw [hN3]; ring
  -- `ψ`
  have lψ : ‖H1.toL2 ψ‖ ≤ N4 * S := by
    have : H1.toL2 ψ = wL P U + mulL P.F (H1.toL2 (ξ:H1)) := by
      rw [wL_apply, wv, hxU]; abel
    rw [this]
    calc _ ≤ S + C * (N2 * S) := (norm_add_le _ _).trans (add_le_add w_le1 ((F_norm_le P _).trans (by gcongr)))
      _ = _ := by rw [hN4]; ring
  have dψ : ‖H1.d ψ‖ ≤ (N4 + 1) * S := by
    have h1 := (Pc_tests P hU).1 ψ
    rw [ipk_self] at h1
    have h2 : nk2 k ψ ≤ ‖H1.toL2 ψ‖ * S := by
      have : ‖((nk2 k ψ : ℝ) : ℂ)‖ = ‖z / η * ⟪H1.toL2 ψ, wL P U⟫‖ := by
        rw [eq_neg_of_add_eq_zero_left h1, norm_neg]
      rw [Complex.norm_real, Real.norm_of_nonneg (nk2_nonneg _ _), norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hη.le] at this
      rw [this]
      calc _ ≤ ‖z‖ / η * (‖H1.toL2 ψ‖ * ‖wL P U‖) := by gcongr; exact norm_inner_le_norm _ _
        _ = ‖H1.toL2 ψ‖ * (‖z‖ / η * ‖wL P U‖) := by ring
        _ ≤ _ := by gcongr
    have h3 : ‖H1.d ψ‖ ^ 2 ≤ nk2 k ψ := by
      unfold nk2; have : 0 ≤ k ^ 2 * ‖H1.toL2 ψ‖ ^ 2 := by positivity
      linarith
    apply le_of_sq_le_sq _ (by positivity)
    calc _ ≤ (N4 * S) * S := h3.trans (h2.trans (by gcongr))
      _ ≤ ((N4 + 1) * S) ^ 2 := by
          have : N4 ≤ (N4 + 1) ^ 2 := by nlinarith
          calc _ = N4 * S ^ 2 := by ring
            _ ≤ (N4 + 1) ^ 2 * S ^ 2 := by gcongr
            _ = _ := by ring
  -- `w`
  set w1 : H1 := ψ1 - mulH (C1F1 P) (ξ:H1) - mulH P.C1F ξ1 with hw1
  have hw1' : H1.toL2 w1 = H1.d (wH P U) := by
    rw [hw1, map_sub, map_sub, s1, mulH_toL2, mulH_toL2, r1, wH, map_sub, mulH_dL2, ← hxU]; abel
  have dw1 : ‖H1.d w1‖ ≤ N5 * S := by
    have e1 : H1.d ψ1 = (k:ℂ) ^ 2 • H1.toL2 ψ - Vψ P U + g := by
      have : Vψ P U = mulL P.V (H1.toL2 ψ) := rfl
      rw [this]
      have := s3
      rw [sub_eq_iff_eq_add] at this
      rw [sub_eq_iff_eq_add] at this
      rw [this]; abel
    have e2 : mulL (fun x => -(P.V x * P.F x)) (H1.toL2 (ξ:H1)) = -mulL P.V (mulL P.F (H1.toL2 (ξ:H1))) := by
      apply Lp.ext
      filter_upwards [mulL_ae (C1F1 P).bm' (H1.toL2 (ξ:H1)), Lp.coeFn_neg (mulL P.V (mulL P.F (H1.toL2 (ξ:H1)))),
        mulL_ae P.bddV (mulL P.F (H1.toL2 (ξ:H1))), mulL_ae P.bddF (H1.toL2 (ξ:H1))] with x a b d e
      rw [a, b, Pi.neg_apply, d, e]; push_cast; ring
    have a1 : ‖(k:ℂ) ^ 2 • H1.toL2 ψ - Vψ P U + g‖ ≤ K0 * (N4 * S) + S + 2 * S := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) g_le)
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
      exact mul_le_mul hk2 lψ (norm_nonneg _) hK00.le
    have a2 : ‖-mulL P.V (mulL P.F (H1.toL2 (ξ:H1))) + mulL P.F1 (H1.d (ξ:H1))‖ ≤ C * (C * (N2 * S)) + C * (N1 * S) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ((F1_norm_le P _).trans (mul_le_mul_of_nonneg_left dξ hC0.le)))
      rw [norm_neg]
      exact (V_norm_le P _).trans (mul_le_mul_of_nonneg_left
        ((F_norm_le P _).trans (mul_le_mul_of_nonneg_left lξ hC0.le)) hC0.le)
    have a3 : ‖mulL P.F1 (H1.d (ξ:H1)) + mulL P.F (H1.d ξ1)‖ ≤ C * (N1 * S) + C * (N3 * S) :=
      (norm_add_le _ _).trans (add_le_add ((F1_norm_le P _).trans (mul_le_mul_of_nonneg_left dξ hC0.le))
        ((F_norm_le P _).trans (mul_le_mul_of_nonneg_left dξ1 hC0.le)))
    have a0 : H1.d w1 = ((k:ℂ) ^ 2 • H1.toL2 ψ - Vψ P U + g) - (-mulL P.V (mulL P.F (H1.toL2 (ξ:H1))) +
        mulL P.F1 (H1.d (ξ:H1))) - (mulL P.F1 (H1.d (ξ:H1)) + mulL P.F (H1.d ξ1)) := by
      rw [hw1, map_sub, map_sub, mulH_dL2, mulH_dL2, e1, e2, r1]
    rw [a0]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add a1 a2)) a3).trans ?_)
    rw [hN5]; apply le_of_eq; ring
  have dw : ‖H1.d (wH P U)‖ ≤ N6 * S := by
    rw [wH, map_sub, mulH_dL2]
    refine (norm_sub_le _ _).trans ((add_le_add dψ ((norm_add_le _ _).trans (add_le_add
      ((F1_norm_le P _).trans (mul_le_mul_of_nonneg_left lξ hC0.le))
      ((F_norm_le P _).trans (mul_le_mul_of_nonneg_left dξ hC0.le))))).trans ?_)
    rw [hN6]; linarith
  have mono : ∀ {x y : ℝ}, x ≤ y * S → y ≤ 1 + N1 + N2 + N3 + N5 + N6 → x ≤ (1 + N1 + N2 + N3 + N5 + N6) * S :=
    fun h1 h2 => h1.trans (by gcongr)
  refine ⟨nξ', ξ1, w1, r1, hw1', w_le, mono lξ (by linarith), mono dξ (by linarith), fun x => ?_, fun x => ?_,
    mono dw1 (by linarith), fun x => ?_, mono dw (by linarith)⟩
  · refine (H1.f_norm_le _ x).trans ((H1_norm_le _).trans ?_)
    calc _ ≤ N2 * S + N1 * S := add_le_add lξ dξ
      _ = (N2 + N1) * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hS0
  · refine (H1.f_norm_le _ x).trans ((H1_norm_le _).trans ?_)
    rw [r1]
    calc _ ≤ N1 * S + N3 * S := add_le_add dξ dξ1
      _ = (N1 + N3) * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hS0
  · refine (H1.f_norm_le _ x).trans ((H1_norm_le _).trans ?_)
    rw [hw1']
    calc _ ≤ N6 * S + N5 * S := add_le_add dw dw1
      _ = (N6 + N5) * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hS0

/-- interpolation: the slip is small in `H¹` -/
theorem APB.dw_small {P : Prof c C} {U : HH} {ξ1 w1 : H1} {N e : ℝ} (h : APB P U ξ1 w1 N e) (hN : 0 ≤ N) (he : 0 ≤ e) :
    ‖H1.d (wH P U)‖ ^ 2 ≤ (√(2 * e * N) * N + e * N) * ‖Vψ P U‖ ^ 2 := by
  set S := ‖Vψ P U‖
  have hS : 0 ≤ S := norm_nonneg _
  have i1 := H1.ibp_inner w1 (wH P U)
  rw [h.hw1, inner_self_eq_norm_sq_to_K, wH_toL2] at i1
  have i2 : ‖H1.d (wH P U)‖ ^ 2 ≤ ‖H1.f (wH P U) 0‖ * ‖H1.f w1 0‖ + ‖wL P U‖ * ‖H1.d w1‖ := by
    have e1 : ((‖H1.d (wH P U)‖ ^ 2 : ℝ) : ℂ) = -(conj (H1.f (wH P U) 0) * H1.f w1 0) - ⟪wL P U, H1.d w1⟫ := by
      push_cast; linear_combination i1
    calc ‖H1.d (wH P U)‖ ^ 2 = ‖((‖H1.d (wH P U)‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ _ := by
          rw [e1]
          refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (norm_inner_le_norm _ _))
          rw [norm_neg, norm_mul, RCLike.norm_conj]
  have i3 : ‖H1.f (wH P U) 0‖ ≤ √(2 * e * N) * S := by
    have := H1.f_norm_sq_le (wH P U) le_rfl
    rw [wH_toL2] at this
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ 2 * (e * S) * (N * S) := this.trans (by gcongr; exacts [h.w_le, h.dw])
      _ = _ := by ring
  calc _ ≤ (√(2 * e * N) * S) * (N * S) + (e * S) * (N * S) :=
        i2.trans (by gcongr; exacts [h.w1s 0, h.w_le, h.dw1])
    _ = _ := by ring

end

end Tearing
