import Tearing.EigS
import Tearing.EnC4

/-! # The initial eigenvector for the diffusing background -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem cube_le {a b r : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (h : a ^ 3 ≤ r * b ^ 3) : a ≤ r ^ (1/3:ℝ) * b := by
  refine le_of_cube (by positivity) (h.trans (le_of_eq ?_))
  rw [mul_pow, ← Real.rpow_natCast (r ^ (1/3:ℝ)), ← Real.rpow_mul hr]; norm_num

set_option maxHeartbeats 3000000 in
theorem amp_to_NN (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 t0 Cb R1 R2 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ 1) (ht0 : 0 < t0) (hCb : 0 < Cb)
    (hR1 : 0 < R1) (hR2 : 0 < R2) :
    ∃ K d1, 0 < K ∧ 0 < d1 ∧ ∀ (P : Prof c C) (k δ l η s τ : ℝ) (_ : TP P Ko Ki l0 1 k δ l), δ ≤ d1 → s / η = l / δ ^ 2 →
      s ^ 2 / k ^ 2 = (l * P.b * δ) ^ 2 → |τ - 1| ≤ 1 / 2 → k ≤ R1 * δ → δ ≤ R2 * k → ∀ U, (∀ W, ⟪W, PcOp P k η (τ * s : ℝ) U⟫ = 0) →
      ∀ z : H10, (z : H1) = ((τ * s / k : ℝ) : ℂ) • HH.x U → NN P k (t0 * k) Cb (HH.p1 U) z ≤ K * k * nk2 k (HH.p1 U) := by
  obtain ⟨K1, d1, hK1, hd1, hd11, h1⟩ := eig_struct hc hC hKo hKi hl0 hl01
  obtain ⟨K2, d2, hK2, hd2, -, h2⟩ := test_bounds (l1 := 1) hc hC hl0 (le_refl (0:ℝ))
  obtain ⟨K3, hK3, h3⟩ := Q_chi hc hC
  obtain ⟨K4, hK4, h4⟩ := e1_facts hc hC
  set K5 := √K1 + 1 with hK5
  have hK50 : 0 < K5 := by positivity
  set K6 := K2 * K5 with hK6
  have hK60 : 0 < K6 := by positivity
  set d3 := 1 / (2 * ((1 + K4) * K6)) with hd3
  have hd30 : 0 < d3 := by positivity
  set KQ := K1 + K3 * (K6 * (K5 + 1) + K6 ^ 2) with hKQ
  have hKQ0 : 0 < KQ := by positivity
  refine ⟨4 * (KQ * R2 + Cb * (K6 * (R2 + t0)) ^ 2 + 4 * K1 * R2), min d1 (min d2 d3), by positivity, lt_min hd1 (lt_min hd2 hd30),
    fun P k δ l η s τ h hδ1 e1 e2 hτ hkδ hδk U hU z hz => ?_⟩
  have hδ := h.hδ
  have hk := h.hk
  have hb := P.b_pos
  have hlp := h.l_pos
  have hN := h1 P k δ l η s τ h (hδ1.trans (min_le_left _ _)) e1 e2 hτ U hU
  have hv := VP_const P (M0 := 0) hl0 le_rfl h.hk h.hk1 hδ (hδ1.trans ((min_le_right _ _).trans (min_le_left _ _))) h.hl h.hl1
  have hδ3 : δ ≤ d3 := hδ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨-, -, b1, b2, -, -⟩ := h2 P k δ l _ _ _ hv U
  set σ := l / δ ^ 2 with hσ
  set κ := (l * P.b * δ) ^ 2 with hκ
  have hσ0 : 0 < σ := by positivity
  have hκ0 : 0 < κ := by positivity
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := NV_parts (P := P) (m := fun _ => σ) hk (fun _ _ => hσ0.le) hκ0.le U
  set A := ‖iA P U‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  have hs0 : 0 ≤ √δ := Real.sqrt_nonneg _
  have hss : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  have hsd1 : √δ ≤ 1 := Real.sqrt_le_one.2 h.hδ1
  have m0 : NV P k (fun _ => σ) κ U ≤ √K1 * √δ * A := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [n1, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hδ.le]; exact hN
  have m1 : NT P k δ κ (fun _ => σ) U ≤ K5 * √δ * A := by unfold NT; rw [hK5]; linarith
  have m2 : ‖HH.p0 U‖ ≤ K6 * δ * A := by
    refine b1.trans ?_
    calc _ ≤ K2 * √δ * (K5 * √δ * A) := by gcongr
      _ = K6 * (√δ * √δ) * A := by rw [hK6]; ring
      _ = _ := by rw [hss]
  have m3 : ∀ x, 0 ≤ x → ‖H1.f (HH.p1 U) x‖ ≤ K6 * (δ + x) * A := fun x hx => by
    refine (b2 x hx).trans ?_
    calc _ ≤ K2 * √δ * (1 + x / δ) * (K5 * √δ * A) := by gcongr
      _ = K6 * ((√δ * √δ) * (1 + x / δ)) * A := by rw [hK6]; ring
      _ = _ := by rw [hss]; field_simp
  -- amplitude from the physical norm
  have hnk0 : 0 ≤ nk k (HH.p1 U) := nk_nonneg _ _
  have m4 : A ≤ 2 * nk k (HH.p1 U) := by
    have e0 : iA P U = (H1.f (HH.p1 U) 1 - H1.f (HH.p1 U) 0) + (HH.p0 U - HH.p0 U * H1.f (P.e 1) 1) := by
      have := congrArg (fun u => H1.f u 1) (p1_chi P U)
      simp only [H1.f_add, H1.f_smul] at this
      rw [iA_apply, HH.p0_apply]; rw [HH.p0_apply] at this; linear_combination -this
    have e3 : ‖H1.f (HH.p1 U) 1 - H1.f (HH.p1 U) 0‖ ≤ nk k (HH.p1 U) := by
      have := H1.f_sub_zero_le (HH.p1 U) (zero_le_one (α := ℝ)); rw [Real.sqrt_one, one_mul] at this
      exact this.trans (d_le_nk _ _)
    have e4 : ‖H1.f (P.e 1) 1‖ ≤ K4 := ((h4 P).1 1 zero_le_one).trans (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 (by norm_num)))
    have e5 : ‖HH.p0 U - HH.p0 U * H1.f (P.e 1) 1‖ ≤ A / 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      calc _ ≤ K6 * δ * A + K6 * δ * A * K4 := by gcongr
        _ = ((1 + K4) * K6) * δ * A := by ring
        _ ≤ ((1 + K4) * K6) * d3 * A := by gcongr
        _ = _ := by rw [hd3]; field_simp
    have e6 : A ≤ nk k (HH.p1 U) + A / 2 := by
      calc A = _ := congrArg norm e0
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add e3 e5)
    linarith
  have m5 : A ^ 2 ≤ 4 * nk2 k (HH.p1 U) := by
    rw [← nk_sq]; nlinarith
  -- `Q`
  have q1 : Qr P k (HH.p1 U) ≤ KQ * δ * A ^ 2 := by
    have a1 := (abs_le.1 (h3 P k U hk h.hk1)).2
    have a2 : √(Qr P k (chi P U)) ≤ K5 * A := n2.trans (m0.trans (by
      calc _ ≤ √K1 * 1 * A := by gcongr
        _ ≤ _ := by rw [hK5]; nlinarith))
    have a3 : ‖HH.p0 U‖ * (√(Qr P k (chi P U)) + A) + ‖HH.p0 U‖ ^ 2 ≤ (K6 * (K5 + 1) + K6 ^ 2) * δ * A ^ 2 := by
      have hδ1' := h.hδ1
      calc _ ≤ (K6 * δ * A) * (K5 * A + A) + (K6 * δ * A) ^ 2 := by gcongr
        _ = (K6 * (K5 + 1) + K6 ^ 2 * δ) * δ * A ^ 2 := by ring
        _ ≤ (K6 * (K5 + 1) + K6 ^ 2 * 1) * δ * A ^ 2 := by gcongr
        _ = _ := by ring
    have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ K3 by linarith)
    calc _ ≤ K1 * δ * A ^ 2 + K3 * ((K6 * (K5 + 1) + K6 ^ 2) * δ * A ^ 2) := by linarith
      _ = _ := by rw [hKQ]; ring
  -- mean
  have q2 : ‖mnL (t0 * k) (H1.toL2 (HH.p1 U))‖ ≤ K6 * (R2 + t0) * k * A := by
    have := mnL_pt (a := t0 * k) (by positivity) (HH.p1 U) 0 (G := K6 * (R2 + t0) * k * A) fun x hx hxa => by
      rw [sub_zero]
      refine (m3 x hx).trans ?_
      calc _ ≤ K6 * (R2 * k + t0 * k) * A := by gcongr
        _ = _ := by ring
    rwa [sub_zero] at this
  -- kinetic
  have q3 : nk2 k (z:H1) ≤ 4 * K1 * δ * A ^ 2 := by
    obtain ⟨hτa, hτb⟩ := abs_le.1 hτ
    have a1 : nk2 k (z:H1) = τ ^ 2 * (κ * nk2 k (HH.x U)) := by
      rw [hz, ← e2]; unfold nk2; rw [map_smul, map_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]; field_simp
    have a2 : τ ^ 2 ≤ 4 := by nlinarith
    have a3 : 0 ≤ κ * nk2 k (HH.x U) := mul_nonneg hκ0.le (nk2_nonneg _ _)
    rw [a1]
    calc _ ≤ 4 * (κ * nk2 k (HH.x U)) := by gcongr
      _ ≤ 4 * (K1 * δ * A ^ 2) := mul_le_mul_of_nonneg_left (n6.trans hN) (by norm_num)
      _ = _ := by ring
  unfold NN XC
  have hY0 := nk2_nonneg k (HH.p1 U)
  calc _ ≤ KQ * (R2 * k) * A ^ 2 + Cb / k * (K6 * (R2 + t0) * k * A) ^ 2 + 4 * K1 * (R2 * k) * A ^ 2 := by
        refine add_le_add (add_le_add (q1.trans (by gcongr)) (by gcongr)) (q3.trans (by gcongr))
    _ = (KQ * R2 + Cb * (K6 * (R2 + t0)) ^ 2 + 4 * K1 * R2) * k * A ^ 2 := by field_simp
    _ ≤ (KQ * R2 + Cb * (K6 * (R2 + t0)) ^ 2 + 4 * K1 * R2) * k * (4 * nk2 k (HH.p1 U)) := by gcongr
    _ = _ := by ring

end

end Tearing
