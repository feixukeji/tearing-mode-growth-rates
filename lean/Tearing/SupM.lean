import Tearing.SupL

/-! # Lemma 8.1: the inequality at one instant -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Lemma 8.1** at one instant, for two profiles `P` (the initial one) and `Q` (the diffused one) at distance `O(s)` -/
theorem Lem81_alg (hc : 0 < c) (hC : 1 ≤ C) {kb C2 C3 : ℝ} (hkb : 0 < kb) (hC2 : 0 < C2) (hC3 : 0 < C3) : ∃ t0 C1 K : ℝ, 0 < t0 ∧ 0 < C1 ∧ 0 < K ∧
    ∀ (P Q : Prof c C) (k η s : ℝ), 0 < k → k ≤ kb → 0 < η → η ≤ C2 * k ^ 4 → 0 ≤ s → s ≤ C3 * k → C / c * s ≤ 1 →
      (∀ x, 0 ≤ x → |Q.F x - P.F x| ≤ C * s * Real.exp (-(c * x))) → (∀ x, 0 ≤ x → |Q.F1 x - P.F1 x| ≤ C * s * Real.exp (-(c * x))) →
      ∀ (w : H1) (φ j : H10) (ψ W : H1) (Z : H10) (f : L2), ψ = mulH (rat_C1b P Q) (LN k w) →
        H1.toL2 W = (k:ℂ) • mulL P.F (H1.toL2 (φ:H1)) - (η:ℂ) • H1.toL2 w + (η:ℂ) • (mulL (tRS P Q) (H1.d (LN k w)) + mulL (betS P Q) (H1.toL2 (LN k w))) + f →
        Z = BO k Q.F Q.F1 ψ + j →
        0 ≤ NN P k (t0 * k) C1 (LN k w) φ ∧
        2 * (NB P k (t0 * k) C1 W Z (LN k w) φ).re + 1 / 2 * (η * ‖H1.toL2 w‖ ^ 2) ≤ K * k ^ 2 * NN P k (t0 * k) C1 (LN k w) φ + K / η * ‖f‖ ^ 2 +
          K * √(NN P k (t0 * k) C1 (LN k w) φ) * (‖mnL (t0 * k) f‖ / √k + nk k (j:H1)) := by
  obtain ⟨t0, ht0, C1, hC1, K, hK, -, hco'⟩ := XC_coer2 hc hC kb hkb
  have hco : Coer c C kb t0 C1 K := fun P k hk hkk ψ => by
    obtain ⟨a1, a2, a3, a4, a5, -, -⟩ := hco' P k hk hkk ψ; exact ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨K1, hK1, hdis⟩ := NB_diss2 hc hC hkb ht0 hC1 hK hC2 hco
  obtain ⟨K2, hK2, hmom⟩ := mom_bd hc hC kb hkb
  obtain ⟨K3, hK3, hwt⟩ := wt_L2 hc
  have hC0 : 0 < C := by linarith
  set T := 4 * C ^ 4 / c ^ 3 with hT
  set Bb := C + 4 * C ^ 5 / c ^ 4 * Real.exp c with hBb
  have hT0 : 0 < T := by positivity
  have hBb0 : 0 < Bb := by positivity
  set H := T * K + K3 * Bb * K with hH
  have hH0 : 0 < H := by positivity
  set A1 := (4 * H ^ 2 + H * K + K ^ 2) * C2 * kb with hA1
  set A2 := C1 * H * K / √t0 * C2 * √kb with hA2
  set A3 := 3 * (C / c * C3) * K2 with hA3
  have hA10 : 0 < A1 := by positivity
  have hA20 : 0 < A2 := by positivity
  have hA30 : 0 < A3 := by positivity
  refine ⟨t0, C1, 2 * K1 + 2 * A1 + 2 * A2 + 2 * A3 + 10 + 2 * C1 * K + 2, ht0, hC1, by positivity, fun P Q k η s hk hkk hη hηk hs hsk hsM h0 h1 w φ j ψ W Z f hψ hW hZ => ?_⟩
  obtain ⟨x0, x1, xp, x3, x4, x5, x6⟩ := hco' P k hk hkk (LN k w)
  have hd := hdis P k η hk hkk hη hηk w φ
  have hm := hmom P k _ hk hkk x0 (LN k w) x5 x6
  have hEs := Es_bd (P := P) (Q := Q) (k := k) (s := s) (M := C / c * s) hk (fun x hx => rat_sub_one P Q hs h0 h1 hx) hsM hψ
  set y := LN k w with hy
  set a := t0 * k with ha
  have ha0 : 0 < a := by positivity
  set X := XC P k a C1 y with hX
  set l := ‖H1.toL2 w‖ with hl
  have hl0 : 0 ≤ l := norm_nonneg _
  have hZ0 : 0 ≤ nk2 k (φ:H1) := nk2_nonneg _ _
  have hNN : NN P k a C1 y φ = X + nk2 k (φ:H1) := rfl
  set N := NN P k a C1 y φ with hN
  have hN0 : 0 ≤ N := by rw [hNN]; positivity
  have hXN : X ≤ N := by rw [hNN]; linarith
  have hsN : 0 ≤ √N := Real.sqrt_nonneg _
  have hsN2 : √N ^ 2 = N := Real.sq_sqrt hN0
  have hsXN : √X ≤ √N := Real.sqrt_le_sqrt hXN
  have hφN : nk k (φ:H1) ≤ √N := Real.sqrt_le_sqrt (by rw [hNN]; linarith)
  have hsk0 : 0 < √k := Real.sqrt_pos.2 hk
  have hsk2 : √k ^ 2 = k := Real.sq_sqrt hk.le
  set Y := √(X / k) with hY
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hY2 : Y ^ 2 = X / k := Real.sq_sqrt (by positivity)
  -- the lower order terms
  set g : L2 := (η:ℂ) • (mulL (tRS P Q) (H1.d y) + mulL (betS P Q) (H1.toL2 y)) with hg
  have hgb : ‖g‖ ≤ η * (H * Y) := by
    rw [hg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
    gcongr
    refine (norm_add_le _ _).trans ?_
    have g1 : ‖H1.d y‖ ≤ K * Y := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hY2]
      have : ‖H1.d y‖ ^ 2 ≤ nk2 k y := by unfold nk2; nlinarith [sq_nonneg (k * ‖H1.toL2 y‖)]
      calc _ ≤ K / k * X := this.trans x4
        _ = K * (X / k) := by ring
        _ ≤ K ^ 2 * (X / k) := mul_le_mul_of_nonneg_right (by nlinarith) (div_nonneg x0 hk.le)
    have g2 : ‖mulL (tRS P Q) (H1.d y)‖ ≤ T * (K * Y) := (mulL_norm_le (tRS_meas P Q) hT0.le (fun x hx => tRS_bd P Q hx) _).trans (by gcongr)
    have g3 : ‖mulL (betS P Q) (H1.toL2 y)‖ ≤ K3 * Bb * (K * Y) := by
      set b' : ℝ → ℝ := fun x => if x ≤ 0 then 0 else betS P Q x with hb'
      have e : mulL (betS P Q) (H1.toL2 y) = mulL b' (H1.toL2 y) := by
        have hb'm : BddM b' := ⟨(betS_meas P Q).meas.congr (ae_μp fun x hx => by simp only [hb']; rw [if_neg (not_le.2 hx)]), by
          obtain ⟨M, hM⟩ := (betS_meas P Q).bdd; exact ⟨M, fun x hx => by simp only [hb']; rw [if_neg (not_le.2 hx)]; exact hM x hx⟩⟩
        apply Lp.ext
        filter_upwards [mulL_ae (betS_meas P Q) (H1.toL2 y), mulL_ae hb'm (H1.toL2 y), ae_μp_pos] with x a1 a2 hx
        rw [a1, a2]; simp only [hb']; rw [if_neg (not_le.2 hx)]
      rw [e]
      refine hwt y b' Bb (K * Y) hBb0.le (by positivity) ⟨(betS_meas P Q).meas.congr (ae_μp fun x hx => by simp only [hb']; rw [if_neg (not_le.2 hx)]), by
          obtain ⟨M, hM⟩ := (betS_meas P Q).bdd; exact ⟨M, fun x hx => by simp only [hb']; rw [if_neg (not_le.2 hx)]; exact hM x hx⟩⟩ (fun x hx => ?_) xp
      simp only [hb']; split_ifs with h
      · rw [abs_zero]; positivity
      · exact betS_le P Q (not_le.1 h)
    calc _ ≤ T * (K * Y) + K3 * Bb * (K * Y) := add_le_add g2 g3
      _ = _ := by rw [hH]; ring
  -- splitting
  set W0 : H1 := -((η:ℂ) • w) + AO k P.F P.F1 φ with hW0
  set u : H1 := W - W0 with hu
  set E : H10 := BO k Q.F Q.F1 ψ - BO k P.F P.F1 y with hE
  have huL : H1.toL2 u = g + f := by
    have : H1.toL2 W0 = -((η:ℂ) • H1.toL2 w) + (k:ℂ) • mulL P.F (H1.toL2 (φ:H1)) := by
      rw [hW0]; simp only [AO, map_add, map_neg, map_smul, smul_apply, ContinuousLinearMap.comp_apply]
      rw [mH_eq P.C1F, mulH_toL2]; rfl
    rw [hu, map_sub, hW, this]; abel
  have hsplit : NB P k a C1 W Z y φ = NB P k a C1 W0 (BO k P.F P.F1 y) y φ + NB P k a C1 u 0 y φ + ipk k ((E + j : H10) : H1) φ := by
    have e1 : W = W0 + u := by rw [hu]; abel
    have e2 : Z = BO k P.F P.F1 y + (E + j) := by rw [hZ, hE]; abel
    rw [e1, e2]
    unfold NB
    simp only [map_add, Qs_add_left, Submodule.coe_add, ipk_add_left]
    have : ipk k (((0:H10)) : H1) (φ:H1) = 0 := by simp [ipk]
    rw [this]; ring
  have hsrc := src_y ht0 hC1 hK hco P hk hkk w u g f huL φ hgb
  rw [← hy, ← hX, ← hl, ← hY] at hsrc
  set F0 := ‖f‖ with hF0
  have hF00 : 0 ≤ F0 := norm_nonneg _
  set m0 := ‖mnL a f‖ with hm0
  have hm00 : 0 ≤ m0 := norm_nonneg _
  have hηY : η * Y ^ 2 ≤ C2 * kb * (k ^ 2 * N) := by
    rw [hY2]
    calc _ ≤ C2 * k ^ 4 * (X / k) := by gcongr
      _ = C2 * k * (k ^ 2 * X) := by field_simp
      _ ≤ _ := by gcongr
  have v1 : (η * (H * Y) + F0) * (l + K * Y) ≤ 1 / 8 * (η * l ^ 2) + A1 * (k ^ 2 * N) + 5 / η * F0 ^ 2 := by
    have i1 : η * (H * Y) * l ≤ 1 / 16 * (η * l ^ 2) + 4 * H ^ 2 * (η * Y ^ 2) := by nlinarith [mul_nonneg hη.le (sq_nonneg (l / 4 - 2 * H * Y))]
    have i2 : F0 * l ≤ 1 / 16 * (η * l ^ 2) + 4 / η * F0 ^ 2 := by
      have : 1 / 16 * (η * l ^ 2) + 4 / η * F0 ^ 2 - F0 * l = η * (l / 4 - 2 * F0 / η) ^ 2 := by field_simp; ring
      have : 0 ≤ η * (l / 4 - 2 * F0 / η) ^ 2 := by positivity
      linarith
    have i3 : F0 * (K * Y) ≤ K ^ 2 * (η * Y ^ 2) + 1 / η * F0 ^ 2 := by
      have e3 : K ^ 2 * (η * Y ^ 2) + 1 / η * F0 ^ 2 - F0 * (K * Y) = η * ((K * Y - F0 / (2 * η)) ^ 2 + 3 / 4 * (F0 / η) ^ 2) := by field_simp; ring
      have : 0 ≤ η * ((K * Y - F0 / (2 * η)) ^ 2 + 3 / 4 * (F0 / η) ^ 2) := by positivity
      linarith
    have i4 : (4 * H ^ 2 + H * K + K ^ 2) * (η * Y ^ 2) ≤ A1 * (k ^ 2 * N) := by
      calc _ ≤ (4 * H ^ 2 + H * K + K ^ 2) * (C2 * kb * (k ^ 2 * N)) := by gcongr
        _ = _ := by rw [hA1]; ring
    have i5 : (η * (H * Y) + F0) * (l + K * Y) = η * (H * Y) * l + F0 * l + F0 * (K * Y) + H * K * (η * Y ^ 2) := by ring
    have i6 : 5 / η * F0 ^ 2 = 4 / η * F0 ^ 2 + 1 / η * F0 ^ 2 := by ring
    rw [i5, i6]; linarith
  have ea : √a = √t0 * √k := Real.sqrt_mul ht0.le _
  have hst : 0 < √t0 := Real.sqrt_pos.2 ht0
  have hkX : √(k * X) = k * Y := by
    rw [hY, Real.sqrt_mul hk.le, Real.sqrt_div x0]; nth_rewrite 2 [← hsk2]; field_simp
  have hkX' : √(k * X) ≤ √k * √N := by rw [Real.sqrt_mul hk.le]; gcongr
  have v2 : C1 / k * (((√a)⁻¹ * (η * (H * Y)) + m0) * (K * √(k * X))) ≤ A2 * (k ^ 2 * N) + C1 * K * (√N * (m0 / √k)) := by
    have i1 : C1 / k * ((√a)⁻¹ * (η * (H * Y)) * (K * √(k * X))) ≤ A2 * (k ^ 2 * N) := by
      rw [hkX, ea]
      calc _ = C1 * H * K / √t0 * (η * Y ^ 2 / √k) := by field_simp
        _ = C1 * H * K / √t0 * (η * X / (k * √k)) := by rw [hY2]; field_simp
        _ ≤ C1 * H * K / √t0 * (C2 * k ^ 4 * N / (k * √k)) := by gcongr
        _ = C1 * H * K / √t0 * C2 * (k ^ 2 * N) * (√k ^ 2 / √k) := by rw [hsk2]; field_simp
        _ = C1 * H * K / √t0 * C2 * (k ^ 2 * N) * √k := by congr 1; field_simp
        _ ≤ C1 * H * K / √t0 * C2 * (k ^ 2 * N) * √kb := by gcongr
        _ = _ := by rw [hA2]; ring
    have i2 : C1 / k * (m0 * (K * √(k * X))) ≤ C1 * K * (√N * (m0 / √k)) := by
      calc _ ≤ C1 / k * (m0 * (K * (√k * √N))) := by gcongr
        _ = C1 / √k ^ 2 * (m0 * (K * (√k * √N))) := by rw [hsk2]
        _ = _ := by field_simp
    calc _ = C1 / k * ((√a)⁻¹ * (η * (H * Y)) * (K * √(k * X))) + C1 / k * (m0 * (K * √(k * X))) := by ring
      _ ≤ _ := add_le_add i1 i2
  have v3 : ‖ipk k ((E + j : H10) : H1) φ‖ ≤ A3 * (k ^ 2 * N) + √N * nk k (j:H1) := by
    have hj0 := nk_nonneg k (j:H1)
    have hE0 : nk k (E:H1) ≤ A3 * k ^ 2 * √N := by
      refine hEs.trans ?_
      calc _ ≤ k * (3 * (C / c * (C3 * k))) * (K2 * √N) := by gcongr; exact hm.trans (by gcongr)
        _ = _ := by rw [hA3]; ring
    rw [Submodule.coe_add, ipk_add_left]
    refine (norm_add_le _ _).trans (add_le_add ((ipk_le k _ _).trans ?_) ((ipk_le k _ _).trans ?_))
    · calc _ ≤ A3 * k ^ 2 * √N * √N := mul_le_mul hE0 hφN (nk_nonneg _ _) (by positivity)
        _ = A3 * k ^ 2 * √N ^ 2 := by ring
        _ = _ := by rw [hsN2]; ring
    · rw [mul_comm]; gcongr
  refine ⟨hN0, ?_⟩
  rw [hsplit, Complex.add_re, Complex.add_re]
  have r1 := (Complex.re_le_norm _).trans hsrc
  have r2 := (Complex.re_le_norm _).trans v3
  have z1 : 0 ≤ k ^ 2 * N := by positivity
  have z2 : 0 ≤ √N * (m0 / √k) := by positivity
  have z3 : 0 ≤ √N * nk k (j:H1) := mul_nonneg hsN (nk_nonneg _ _)
  have z4 : 0 ≤ F0 ^ 2 / η := by positivity
  set KK := 2 * K1 + 2 * A1 + 2 * A2 + 2 * A3 + 10 + 2 * C1 * K + 2 with hKK
  have hCK : 0 < C1 * K := by positivity
  have f1 : (2 * K1 + 2 * A1 + 2 * A2 + 2 * A3) * (k ^ 2 * N) ≤ KK * (k ^ 2 * N) := by gcongr; linarith
  have f2 : 10 * (F0 ^ 2 / η) ≤ KK * (F0 ^ 2 / η) := by gcongr; linarith
  have f3 : 2 * (C1 * K) * (√N * (m0 / √k)) ≤ KK * (√N * (m0 / √k)) := by gcongr; linarith
  have f4 : 2 * (√N * nk k (j:H1)) ≤ KK * (√N * nk k (j:H1)) := by gcongr; linarith
  have g1 : KK * k ^ 2 * N + KK / η * F0 ^ 2 + KK * √N * (m0 / √k + nk k (j:H1)) = KK * (k ^ 2 * N) + KK * (F0 ^ 2 / η) + KK * (√N * (m0 / √k)) + KK * (√N * nk k (j:H1)) := by ring
  have g2 : 5 / η * F0 ^ 2 = 5 * (F0 ^ 2 / η) := by ring
  rw [g1]; rw [g2] at v1
  linarith

end

end Tearing
