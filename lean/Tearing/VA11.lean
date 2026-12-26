import Tearing.VA10
import Tearing.Uniq

/-! # Theorem D (a), constant resistivity: sign of the scalar function and exclusion -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem wL_const (P : Prof c C) {l0 l k δ κ : ℝ} (hl0 : 0 < l0) (hl : l0 ≤ l) (hk : 0 < k) (hδ : 0 < δ) (hκ : 0 ≤ κ) (Y : HH) :
    ‖wL P Y‖ ≤ 1 / √l0 * δ * NV P k (fun _ => l / δ ^ 2) κ Y := by
  have hlp := hl0.trans_le hl
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := NV_parts (P := P) (m := fun _ => l / δ ^ 2) hk (fun _ _ => by positivity) hκ Y
  apply le_of_sq_le_sq _ (by positivity)
  rw [wq_const, ← n1] at n5
  have q : l0 / δ ^ 2 * ‖wL P Y‖ ^ 2 ≤ NV P k (fun _ => l / δ ^ 2) κ Y ^ 2 := le_trans (by gcongr) n5
  have q2 : (1 / √l0) ^ 2 = 1 / l0 := by rw [div_pow, Real.sq_sqrt hl0.le, one_pow]
  rw [mul_pow, mul_pow, q2]
  calc ‖wL P Y‖ ^ 2 = 1 / l0 * δ ^ 2 * (l0 / δ ^ 2 * ‖wL P Y‖ ^ 2) := by field_simp
    _ ≤ _ := by gcongr

/-- the trial pair at constant resistivity -/
theorem ua_c (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ 1) :
    ∃ K d1, 1 ≤ K ∧ 0 < d1 ∧ d1 ≤ 1 ∧ ∀ (P : Prof c C) (k δ l : ℝ) (h : TP P Ko Ki l0 1 k δ l), δ ≤ d1 →
      ‖Vψ P (UA h)‖ ≤ K ∧ ‖wL P (UA h)‖ ≤ K * δ * √δ ∧ NV P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) (UA h) ≤ K * √δ ∧
      |EV P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) (UA h)| ≤ K * (δ * δ ^ (1/4:ℝ)) ∧
      δ / K ≤ (l * P.b * δ) ^ 2 * nk2 k (HH.x (UA h)) ∧ 1 / K ≤ ‖iA P (UA h)‖ ∧ ‖iA P (UA h)‖ ≤ K ∧
      ∀ Y, iA P Y = 0 → ‖⟪Y, Em P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) (UA h)⟫‖ ≤
        K * (√δ * δ ^ (1/4:ℝ)) * NV P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) Y := by
  obtain ⟨K1, d1, hK1, hd1, hd11, h1⟩ := E_low hc hC hKo hKi hl0 hl01 (le_refl (0:ℝ))
  obtain ⟨K2, d2, hK2, hd2, -, h2⟩ := test_bounds hc hC (l1 := 1) hl0 (le_refl (0:ℝ))
  obtain ⟨K3, d3, hK3, hd3, -, h3⟩ := residual hc hC hKo hKi hl0 hl01 (le_refl (0:ℝ))
  obtain ⟨K4, hK4, h4⟩ := Vψ_V hc hC
  have hs0 : 0 < 1 / √l0 := by positivity
  set K5 := K4 * (K2 * K1 + K1 + K1) with hK5
  have hK50 : 0 < K5 := by positivity
  set K := K1 + K3 + K5 + 1 / √l0 * K1 with hK
  have hK6 : 0 < 1 / √l0 * K1 := by positivity
  have q1 : K1 ≤ K := by linarith
  have q3 : K3 ≤ K := by linarith
  have q5 : K5 ≤ K := by linarith
  have q6 : 1 / √l0 * K1 ≤ K := by linarith
  refine ⟨K, min d1 (min d2 d3), by linarith, lt_min hd1 (lt_min hd2 hd3), (min_le_left _ _).trans hd11, fun P k δ l h hδ1 => ?_⟩
  have hδ := h.hδ
  have hb := P.b_pos
  have v1 := VP_const P (M0 := 0) hl0 le_rfl h.hk h.hk1 hδ (hδ1.trans (min_le_left _ _)) h.hl h.hl1
  have v2 := VP_const P (M0 := 0) hl0 le_rfl h.hk h.hk1 hδ (hδ1.trans ((min_le_right _ _).trans (min_le_left _ _))) h.hl h.hl1
  have v3 := VP_const P (M0 := 0) hl0 le_rfl h.hk h.hk1 hδ (hδ1.trans ((min_le_right _ _).trans (min_le_right _ _))) h.hl h.hl1
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, -⟩ := h1 P k δ l _ _ _ h v1
  have hκ : 0 ≤ (l * P.b * δ) ^ 2 := by positivity
  obtain ⟨t0, t1, t2, -⟩ := h2 P k δ l _ _ _ v2 (UA h)
  obtain ⟨n0, n1, n2, -⟩ := NV_parts (P := P) h.hk v1.hm0 hκ (UA h)
  have hsδ : √δ ≤ 1 := by rw [Real.sqrt_le_one]; exact h.hδ1
  have hsδ0 : 0 ≤ √δ := Real.sqrt_nonneg _
  have hN : NV P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) (UA h) ≤ K1 * √δ := t1.trans a3
  have hN1 : NT P k δ ((l * P.b * δ) ^ 2) (fun _ => l / δ ^ 2) (UA h) ≤ K1 := a3.trans (mul_le_of_le_one_right (by linarith) hsδ)
  refine ⟨?_, ?_, hN.trans (by gcongr), a1.trans (by gcongr), le_trans (by gcongr) a2, le_trans (by gcongr) a4, a5.trans q1, fun Y hY => ?_⟩
  · refine (h4 P k (UA h) h.hk h.hk1).trans (le_trans ?_ q5)
    rw [hK5]
    gcongr
    · refine t2.trans ?_
      calc _ ≤ K2 * 1 * K1 := by gcongr
        _ = _ := by ring
    · exact n2.trans (t1.trans hN1)
  · refine (wL_const P hl0 h.hl h.hk hδ hκ (UA h)).trans ?_
    calc _ ≤ 1 / √l0 * δ * (K1 * √δ) := by gcongr
      _ = 1 / √l0 * K1 * δ * √δ := by ring
      _ ≤ _ := by gcongr
  · have := h3 P k δ l _ _ _ h v3 Y
    unfold NT at this
    rw [hY, norm_zero, mul_zero, add_zero] at this
    refine this.trans ?_
    have : 0 ≤ NV P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) Y := Real.sqrt_nonneg _
    gcongr

/-- change of the pencil with `s` -/
theorem Pc_shift (P : Prof c C) (k η s τ σ κ : ℝ) (h1 : s / η = σ) (h2 : s ^ 2 / k ^ 2 = κ) (U W : HH) :
    ⟪W, PcOp P k η (τ * s : ℝ) U⟫ = ⟪W, Em P k (fun _ => σ) κ U⟫ + ((τ - 1) * σ : ℝ) * ⟪wL P W, wL P U⟫ +
      ((τ ^ 2 - 1) * κ : ℝ) * ipk k (HH.x U) (HH.x W) + ⟪wL P W, Vψ P U⟫ := by
  rw [Pc_split, inner_Em, inner_Em, mulL_const, mulL_const, inner_smul_right, inner_smul_right,
    show τ * s / η = τ * σ by rw [← h1]; ring, show (τ * s) ^ 2 / k ^ 2 = τ ^ 2 * κ by rw [← h2]; ring]
  push_cast; ring

/-- size of the shift terms -/
theorem shift_bd (P : Prof c C) {k σ κ τ ε : ℝ} (hk : 0 < k) (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (hτ : |τ - 1| ≤ ε) (hε : ε ≤ 1) (U W : HH) :
    ‖(((τ - 1) * σ : ℝ) : ℂ) * ⟪wL P W, wL P U⟫ + ((τ ^ 2 - 1) * κ : ℝ) * ipk k (HH.x U) (HH.x W)‖ ≤
      4 * ε * (NV P k (fun _ => σ) κ U * NV P k (fun _ => σ) κ W) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := NV_parts (P := P) (m := fun _ => σ) hk (fun _ _ => hσ) hκ U
  obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := NV_parts (P := P) (m := fun _ => σ) hk (fun _ _ => hσ) hκ W
  rw [wq_const] at n5 m5
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hτ
  have hsq : ∀ {a x N : ℝ}, 0 ≤ a → 0 ≤ N → a * x ^ 2 ≤ N ^ 2 → 0 ≤ x → √a * x ≤ N := by
    intro a x N ha hN h hx
    apply le_of_sq_le_sq _ hN
    rw [mul_pow, Real.sq_sqrt ha]; exact h
  have b1 := hsq hσ n0 (by rw [n1]; exact n5) (norm_nonneg _)
  have b2 := hsq hσ m0 (by rw [m1]; exact m5) (norm_nonneg _)
  have hnk : ∀ u, nk k u ^ 2 = nk2 k u := fun u => by unfold nk; exact Real.sq_sqrt (nk2_nonneg _ _)
  have hnk0 : ∀ u, 0 ≤ nk k u := fun u => by unfold nk; exact Real.sqrt_nonneg _
  have b3 := hsq hκ n0 (by rw [n1, hnk]; exact n6) (hnk0 _)
  have b4 := hsq hκ m0 (by rw [m1, hnk]; exact m6) (hnk0 _)
  have hτ2 : |τ ^ 2 - 1| ≤ 3 * ε := by
    rw [show τ ^ 2 - 1 = (τ - 1) * ((τ - 1) + 2) by ring, abs_mul]
    have : |τ - 1 + 2| ≤ 3 := (abs_add_le _ _).trans (by rw [abs_two]; linarith)
    calc _ ≤ ε * 3 := by gcongr
      _ = _ := by ring
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg hσ, abs_of_nonneg hκ]
  have c1 : σ * ‖⟪wL P W, wL P U⟫‖ ≤ NV P k (fun _ => σ) κ U * NV P k (fun _ => σ) κ W := by
    calc _ ≤ σ * (‖wL P W‖ * ‖wL P U‖) := by gcongr; exact norm_inner_le_norm _ _
      _ = (√σ * ‖wL P U‖) * (√σ * ‖wL P W‖) := by
        nth_rewrite 1 [← Real.mul_self_sqrt hσ]; ring
      _ ≤ _ := by gcongr
  have c2 : κ * ‖ipk k (HH.x U) (HH.x W)‖ ≤ NV P k (fun _ => σ) κ U * NV P k (fun _ => σ) κ W := by
    calc _ ≤ κ * (nk k (HH.x U) * nk k (HH.x W)) := by gcongr; exact ipk_le _ _ _
      _ = (√κ * nk k (HH.x U)) * (√κ * nk k (HH.x W)) := by
        nth_rewrite 1 [← Real.mul_self_sqrt hκ]; ring
      _ ≤ _ := by gcongr; exact mul_nonneg (Real.sqrt_nonneg _) (hnk0 _)
  calc |τ - 1| * σ * ‖⟪wL P W, wL P U⟫‖ + |τ ^ 2 - 1| * κ * ‖ipk k (HH.x U) (HH.x W)‖
      = |τ - 1| * (σ * ‖⟪wL P W, wL P U⟫‖) + |τ ^ 2 - 1| * (κ * ‖ipk k (HH.x U) (HH.x W)‖) := by ring
    _ ≤ ε * (NV P k (fun _ => σ) κ U * NV P k (fun _ => σ) κ W) + 3 * ε * (NV P k (fun _ => σ) κ U * NV P k (fun _ => σ) κ W) := by gcongr
    _ = _ := by ring

/-- arithmetic of the scalar function -/
theorem sc_arith {K ε t δ a F G N e : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 ≤ t) (hte : t ≤ ε ^ 2) (hε1 : ε ≤ 1 / (5000 * K ^ 9))
    (he : e = ε ∨ e = -ε) (ha : 1 / K ≤ a) (ha1 : a ≤ K)
    (hF : ε ^ 2 * δ / K - ε * (2 * K ^ 2 * δ * t) ≤ e * F) (hN : 0 ≤ N) (hN1 : N ≤ 16 * K * (6 * K ^ 2 * (t + ε)) * √δ)
    (hG : |G| ≤ a * (6 * K ^ 2 * (t + ε) * √δ * N)) : 0 ≤ e * (a ^ 2 * F + G) := by
  have hK0 : 0 < K := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hs := Real.sq_sqrt hδ.le
  have hs0 : 0 ≤ √δ := Real.sqrt_nonneg _
  have hεK : ε * (5000 * K ^ 9) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hε1
  have hK9 : 1 ≤ K ^ 9 := one_le_pow₀ hK
  have hε2 : ε ≤ 1 := by nlinarith
  have hte2 : t + ε ≤ 2 * ε := by nlinarith
  have e1 : ε ^ 2 * δ / (2 * K) ≤ e * F := by
    refine le_trans ?_ hF
    have q : 2 * K ^ 2 * t ≤ ε / (2 * K) := by
      rw [le_div_iff₀ (by positivity)]
      have q1 : 2 * K ^ 2 * t * (2 * K) ≤ 4 * K ^ 3 * ε ^ 2 := by
        calc _ = 4 * K ^ 3 * t := by ring
          _ ≤ _ := by gcongr
      have q2 : 4 * K ^ 3 * ε ≤ 1 := by
        have : K ^ 3 ≤ K ^ 9 := pow_le_pow_right₀ hK (by norm_num)
        nlinarith
      nlinarith
    have q3 : ε * (2 * K ^ 2 * δ * t) ≤ ε * (δ * (ε / (2 * K))) := by
      have : 2 * K ^ 2 * δ * t = δ * (2 * K ^ 2 * t) := by ring
      rw [this]; gcongr
    have q4 : ε ^ 2 * δ / K = ε ^ 2 * δ / (2 * K) + ε * (δ * (ε / (2 * K))) := by field_simp; ring
    linarith
  have e2 : ε ^ 2 * δ / (2 * K ^ 3) ≤ a ^ 2 * (e * F) := by
    have q : (1 / K) ^ 2 ≤ a ^ 2 := by gcongr
    calc _ = (1 / K) ^ 2 * (ε ^ 2 * δ / (2 * K)) := by field_simp
      _ ≤ _ := by gcongr
  have e3 : |G| ≤ 2304 * K ^ 6 * ε ^ 2 * δ := by
    calc _ ≤ a * (6 * K ^ 2 * (t + ε) * √δ * N) := hG
      _ ≤ K * (6 * K ^ 2 * (2 * ε) * √δ * (16 * K * (6 * K ^ 2 * (2 * ε)) * √δ)) := by
        have : N ≤ 16 * K * (6 * K ^ 2 * (2 * ε)) * √δ := hN1.trans (by gcongr)
        gcongr
      _ = 2304 * K ^ 6 * ε ^ 2 * (√δ ^ 2) := by ring
      _ = _ := by rw [hs]
  have e4 : -(ε * |G|) ≤ e * G := by
    have := neg_abs_le (e * G)
    rw [abs_mul] at this
    have h : |e| = ε := by rcases he with h | h <;> simp [h, abs_of_pos hε]
    rw [h] at this; exact this
  have e5 : ε * |G| ≤ ε ^ 2 * δ / (2 * K ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ ε * (2304 * K ^ 6 * ε ^ 2 * δ) * (2 * K ^ 3) := by gcongr
      _ = ε * (4608 * K ^ 9) * (ε ^ 2 * δ) := by ring
      _ ≤ 1 * (ε ^ 2 * δ) := by gcongr; nlinarith [mul_pos hε (show (0:ℝ) < K ^ 9 by positivity)]
      _ = _ := one_mul _
  have : e * (a ^ 2 * F + G) = a ^ 2 * (e * F) + e * G := by ring
  rw [this]; linarith

set_option maxHeartbeats 1600000 in
/-- sign of the scalar function at `(1±ε)s` -/
theorem sc_sign (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ 1) :
    ∃ ε0 > 0, ε0 ≤ 1 / 2 ∧ ∀ ε, 0 < ε → ε ≤ ε0 → ∃ d1, 0 < d1 ∧ d1 ≤ 1 ∧
      ∀ (P : Prof c C) (k δ l η s e : ℝ) (_ : TP P Ko Ki l0 1 k δ l), δ ≤ d1 → s / η = l / δ ^ 2 →
        s ^ 2 / k ^ 2 = (l * P.b * δ) ^ 2 → (e = ε ∨ e = -ε) → ∀ U, iA P U = 1 →
        (∀ W, iA P W = 0 → ⟪W, PcOp P k η ((1 + e) * s : ℝ) U⟫ = 0) → 0 ≤ e * (⟪U, PcOp P k η ((1 + e) * s : ℝ) U⟫).re := by
  obtain ⟨K1, d1, hK1, hd1, hd11, h1⟩ := ua_c hc hC hKo hKi hl0 hl01
  obtain ⟨K2, d2, hK2, hd2, -, h2⟩ := Pc_coer0 (l1 := 2) hc hC (half_pos hl0)
  obtain ⟨K3, d3, hK3, hd3, -, h3⟩ := Pc_coer0 (l1 := 2) hc hC hl0
  set K := max K1 (K2 + K3) with hKd
  have hK : 1 ≤ K := hK1.trans (le_max_left _ _)
  have q1 : K1 ≤ K := le_max_left _ _
  have q3 : K3 ≤ K := (by linarith : K3 ≤ K2 + K3).trans (le_max_right _ _)
  have hK0 : 0 < K := by linarith
  have hK9 : 1 ≤ K ^ 9 := one_le_pow₀ hK
  refine ⟨1 / (5000 * K ^ 9), by positivity, ?_, fun ε hε hε1 => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hε2 : ε ≤ 1 / 2 := by
    refine hε1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨min (min d1 d2) (min d3 ((ε ^ 2) ^ (4:ℝ))), lt_min (lt_min hd1 hd2) (lt_min hd3 (by positivity)),
    (min_le_left _ _).trans ((min_le_left _ _).trans hd11), fun P k δ l η s e h hδ1 e1 e2 he U hU hor => ?_⟩
  have hδ := h.hδ
  have hb := P.b_pos
  have hlp := h.l_pos
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1 P k δ l h (hδ1.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ2 : δ ≤ d2 := hδ1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : δ ≤ d3 := hδ1.trans ((min_le_right _ _).trans (min_le_left _ _))
  set t := δ ^ (1/4:ℝ) with ht
  have ht0 : 0 ≤ t := by positivity
  have hte : t ≤ ε ^ 2 := by
    have := Real.rpow_le_rpow hδ.le (hδ1.trans ((min_le_right _ _).trans (min_le_right _ _))) (show (0:ℝ) ≤ 1/4 by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (4:ℝ) * (1/4) = 1 by norm_num, Real.rpow_one] at this
  have hst : √δ ≤ t := by
    rw [ht, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hδ h.hδ1 (by norm_num)
  have hs0 : 0 ≤ √δ := Real.sqrt_nonneg _
  have hss : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  have he1 : |e| = ε := by rcases he with h | h <;> simp [h, abs_of_pos hε]
  have he2 : |1 + e - 1| ≤ ε := by rw [add_sub_cancel_left, he1]
  have he3 := abs_le.1 he1.le
  set σ := l / δ ^ 2 with hσ
  set κ := (l * P.b * δ) ^ 2 with hκ
  have hσ0 : 0 < σ := by positivity
  have hκ0 : 0 < κ := by positivity
  set Ua := UA h with hUa
  set τ := 1 + e with hτ
  have hA0 : iA P Ua ≠ 0 := by
    intro h0; rw [h0, norm_zero] at a6
    have : 0 < 1 / K1 := by positivity
    linarith
  set α := (iA P Ua)⁻¹ with hα
  set Y := U - α • Ua with hY
  have hYA : iA P Y = 0 := by rw [hY, map_sub, map_smul, hU, hα, smul_eq_mul, inv_mul_cancel₀ hA0, sub_self]
  have eU : U = α • Ua + Y := by rw [hY]; abel
  set Pc' := PcOp P k η (τ * s : ℝ) with hPc'
  have hsh := fun U W => Pc_shift P k η s τ σ κ e1 e2 U W
  set N := NV P k (fun _ => σ) κ Y with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  -- `Y`-test of the residual
  have R1 : ‖⟪Y, Pc' Ua⟫‖ ≤ 6 * K ^ 2 * (t + ε) * √δ * N := by
    have b1 := a8 Y hYA
    have b2 := shift_bd P h.hk hσ0.le hκ0.le he2 (by linarith) Ua Y
    obtain ⟨-, b3⟩ := (h3 P k δ l η s h.hk h.hk1 hδ hδ3 h.hl (h.hl1.trans one_le_two) e1 e2 Y hYA).2
    have b4 : ‖⟪wL P Y, Vψ P Ua⟫‖ ≤ K * δ * N * K := (norm_inner_le_norm _ _).trans (by
      calc _ ≤ (K3 * δ * N) * K1 := by gcongr
        _ ≤ _ := by gcongr)
    have b5 : ⟪Y, Pc' Ua⟫ = ⟪Y, Em P k (fun _ => σ) κ Ua⟫ + ((((τ - 1) * σ : ℝ) : ℂ) * ⟪wL P Y, wL P Ua⟫ +
        ((τ ^ 2 - 1) * κ : ℝ) * ipk k (HH.x Ua) (HH.x Y)) + ⟪wL P Y, Vψ P Ua⟫ := by rw [hPc', hsh]; ring
    rw [b5]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    have b6 : 4 * ε * (NV P k (fun _ => σ) κ Ua * N) ≤ 4 * ε * (K * √δ * N) := by gcongr; exact a3.trans (by gcongr)
    have b7 : K1 * (√δ * t) * N ≤ K * (√δ * t) * N := by gcongr
    have b8 : K * δ * N * K ≤ K ^ 2 * (√δ * t) * N := by
      calc _ = K ^ 2 * (√δ * √δ) * N := by rw [hss]; ring
        _ ≤ _ := by gcongr
    have b9 : K ≤ K ^ 2 := by nlinarith
    have b10 : K * (√δ * t) * N ≤ K ^ 2 * (√δ * t) * N := by gcongr
    have b11 : 4 * ε * (K * √δ * N) ≤ 4 * ε * (K ^ 2 * √δ * N) := by gcongr
    have b12 : 0 ≤ K ^ 2 * √δ * N := by positivity
    calc _ ≤ K ^ 2 * (√δ * t) * N + 4 * ε * (K ^ 2 * √δ * N) + K ^ 2 * (√δ * t) * N := by linarith
      _ = (2 * t + 4 * ε) * (K ^ 2 * √δ * N) := by ring
      _ ≤ (6 * (t + ε)) * (K ^ 2 * √δ * N) := by gcongr; linarith
      _ = _ := by ring
  have R2 : ‖⟪Ua, Pc' Y⟫‖ ≤ 6 * K ^ 2 * (t + ε) * √δ * N := by
    have b1 := a8 Y hYA
    have b2 := shift_bd P h.hk hσ0.le hκ0.le he2 (by linarith) Y Ua
    obtain ⟨b3, -⟩ := (h3 P k δ l η s h.hk h.hk1 hδ hδ3 h.hl (h.hl1.trans one_le_two) e1 e2 Y hYA).2
    have b4 : ‖⟪wL P Ua, Vψ P Y⟫‖ ≤ K * δ * √δ * (K * N) := (norm_inner_le_norm _ _).trans (by
      calc _ ≤ (K1 * δ * √δ) * (K3 * N) := by gcongr
        _ ≤ _ := by gcongr)
    have b5 : ⟪Ua, Pc' Y⟫ = ⟪Ua, Em P k (fun _ => σ) κ Y⟫ + ((((τ - 1) * σ : ℝ) : ℂ) * ⟪wL P Ua, wL P Y⟫ +
        ((τ ^ 2 - 1) * κ : ℝ) * ipk k (HH.x Y) (HH.x Ua)) + ⟪wL P Ua, Vψ P Y⟫ := by rw [hPc', hsh]; ring
    have b13 : ‖⟪Ua, Em P k (fun _ => σ) κ Y⟫‖ = ‖⟪Y, Em P k (fun _ => σ) κ Ua⟫‖ := by
      rw [Em_symm P k (bdd_const _), RCLike.norm_conj]
    rw [b5]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [b13]
    have b6 : 4 * ε * (N * NV P k (fun _ => σ) κ Ua) ≤ 4 * ε * (N * (K * √δ)) := by gcongr; exact a3.trans (by gcongr)
    have b7 : K1 * (√δ * t) * N ≤ K * (√δ * t) * N := by gcongr
    have b8 : K * δ * √δ * (K * N) ≤ K ^ 2 * (√δ * t) * N := by
      have hδt : δ ≤ t := by
        rw [← hss]
        calc _ ≤ 1 * √δ := by gcongr; rw [Real.sqrt_le_one]; exact h.hδ1
          _ ≤ t := by linarith
      calc _ = K ^ 2 * (√δ * δ) * N := by ring
        _ ≤ _ := by gcongr
    have b9 : K ≤ K ^ 2 := by nlinarith
    have b10 : K * (√δ * t) * N ≤ K ^ 2 * (√δ * t) * N := by gcongr
    have b11 : 4 * ε * (N * (K * √δ)) ≤ 4 * ε * (K ^ 2 * √δ * N) := by
      calc _ = 4 * ε * (K * √δ * N) := by ring
        _ ≤ _ := by gcongr
    have b12 : 0 ≤ K ^ 2 * √δ * N := by positivity
    calc _ ≤ K ^ 2 * (√δ * t) * N + 4 * ε * (K ^ 2 * √δ * N) + K ^ 2 * (√δ * t) * N := by linarith
      _ = (2 * t + 4 * ε) * (K ^ 2 * √δ * N) := by ring
      _ ≤ (6 * (t + ε)) * (K ^ 2 * √δ * N) := by gcongr; linarith
      _ = _ := by ring
  have hα1 : ‖α‖ ≤ K := by
    rw [hα, norm_inv]
    calc _ ≤ (1 / K1)⁻¹ := by gcongr
      _ = K1 := by simp
      _ ≤ K := q1
  have hα2 : 1 / K ≤ ‖α‖ := by
    rw [hα, norm_inv, one_div]
    have : 0 < ‖iA P Ua‖ := norm_pos_iff.2 hA0
    gcongr; exact a7.trans q1
  have R3 : N ≤ 16 * K * (6 * K ^ 2 * (t + ε)) * √δ := by
    have hτ0 : 1 / 2 ≤ τ := by linarith
    have hτ1 : τ ≤ 3 / 2 := by linarith
    have c0 := (h2 P k δ (τ * l) η (τ * s) h.hk h.hk1 hδ hδ2 (by nlinarith [h.hl]) (by nlinarith [h.hl1])
      (by rw [mul_div_assoc, e1]; ring) (by rw [mul_pow, mul_div_assoc, e2, hκ]; ring) Y hYA).1
    have c1 := NV2_mono P (σ := σ) (σ' := τ * l / δ ^ 2) (κ := κ) (κ' := (τ * l * P.b * δ) ^ 2) (R := 4) h.hk (by positivity)
      (by positivity) (by norm_num) (by rw [mul_div_assoc]; nlinarith) (by
        rw [show (τ * l * P.b * δ) ^ 2 = τ ^ 2 * κ by rw [hκ]; ring]
        have : 1 / 4 ≤ τ ^ 2 := by nlinarith
        nlinarith) Y
    have c2 : ⟪Y, Pc' Y⟫ = -(α * ⟪Y, Pc' Ua⟫) := by
      have := hor Y hYA
      rw [eU, map_add, map_smul, inner_add_right, inner_smul_right] at this
      linear_combination this
    have c3 : N ^ 2 = NV2 P k (fun _ => σ) κ Y := (NV_parts (P := P) (m := fun _ => σ) h.hk (fun _ _ => hσ0.le) hκ0.le Y).2.1
    rw [← hPc', c2, norm_neg, norm_mul] at c0
    have c4 : N * N ≤ 16 * K * (6 * K ^ 2 * (t + ε)) * √δ * N := by
      have : ‖α‖ * ‖⟪Y, Pc' Ua⟫‖ ≤ K * (6 * K ^ 2 * (t + ε) * √δ * N) := by gcongr
      nlinarith
    rcases hN0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right c4 h0
  -- the scalar
  have S1 : (⟪U, Pc' U⟫).re = ‖α‖ ^ 2 * (⟪Ua, Pc' Ua⟫).re + (conj α * ⟪Ua, Pc' Y⟫).re := by
    have b1 : ⟪U, Pc' U⟫ = conj α * ⟪Ua, Pc' U⟫ := by
      nth_rewrite 1 [eU]
      rw [inner_add_left, inner_smul_left, hor Y hYA, add_zero]
    have b2 : ⟪Ua, Pc' U⟫ = α * ⟪Ua, Pc' Ua⟫ + ⟪Ua, Pc' Y⟫ := by
      nth_rewrite 1 [eU]
      rw [map_add, map_smul, inner_add_right, inner_smul_right]
    have b3 : conj α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rw [b1, b2, mul_add, ← mul_assoc, b3, Complex.add_re, Complex.re_ofReal_mul]
  have S2 : (⟪Ua, Pc' Ua⟫).re = EV P k (fun _ => σ) κ Ua + e * (σ * ‖wL P Ua‖ ^ 2) + (2 * e + e ^ 2) * (κ * nk2 k (HH.x Ua)) +
      (⟪wL P Ua, Vψ P Ua⟫).re := by
    rw [hPc', hsh, EV_eq P k (bdd_const _), ipk_self, inner_self_eq_norm_sq_to_K, Complex.add_re, Complex.add_re, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, hτ]
    have : (((‖wL P Ua‖ : ℝ) : ℂ) ^ 2).re = ‖wL P Ua‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [show ((RCLike.ofReal ‖wL P Ua‖ : ℂ) ^ 2).re = ‖wL P Ua‖ ^ 2 from this]
    ring
  rw [S1]
  refine sc_arith hK hε hδ ht0 hte hε1 he hα2 hα1 ?_ hN0 R3 ?_
  · rw [S2]
    have b1 : δ / K ≤ κ * nk2 k (HH.x Ua) := le_trans (by gcongr) a5
    have b2 : -(ε * (K * (δ * t))) ≤ e * EV P k (fun _ => σ) κ Ua := by
      have := neg_abs_le (e * EV P k (fun _ => σ) κ Ua)
      rw [abs_mul, he1] at this
      have q : ε * |EV P k (fun _ => σ) κ Ua| ≤ ε * (K * (δ * t)) := by gcongr; exact a4.trans (by gcongr)
      linarith
    have b3 : -(ε * (K ^ 2 * (δ * t))) ≤ e * (⟪wL P Ua, Vψ P Ua⟫).re := by
      have := neg_abs_le (e * (⟪wL P Ua, Vψ P Ua⟫).re)
      rw [abs_mul, he1] at this
      have q : ε * |(⟪wL P Ua, Vψ P Ua⟫).re| ≤ ε * (K ^ 2 * (δ * t)) := by
        gcongr
        refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        calc _ ≤ (K1 * δ * √δ) * K1 := by gcongr
          _ ≤ (K * δ * t) * K := by gcongr
          _ = _ := by ring
      linarith
    have b4 : 0 ≤ e * (e * (σ * ‖wL P Ua‖ ^ 2)) := by rw [← mul_assoc]; exact mul_nonneg (mul_self_nonneg e) (by positivity)
    have b5 : ε ^ 2 * δ / K ≤ e * ((2 * e + e ^ 2) * (κ * nk2 k (HH.x Ua))) := by
      have : e * ((2 * e + e ^ 2) * (κ * nk2 k (HH.x Ua))) = ε ^ 2 * (2 + e) * (κ * nk2 k (HH.x Ua)) := by
        rw [← he1, sq_abs]; ring
      rw [this, mul_div_assoc]
      have hp : 0 ≤ δ / K := by positivity
      calc _ ≤ ε ^ 2 * 1 * (κ * nk2 k (HH.x Ua)) := by rw [mul_one]; gcongr
        _ ≤ _ := by
          have h1 : (1:ℝ) ≤ 2 + e := by linarith
          have h2 : 0 ≤ κ * nk2 k (HH.x Ua) := hp.trans b1
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
    have b9 : ε * (K * (δ * t)) ≤ ε * (K ^ 2 * (δ * t)) := by
      have b9 : K ≤ K ^ 2 := by nlinarith
      gcongr
    linarith
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    gcongr

end

end Tearing
