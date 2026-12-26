import Tearing.VA7

/-! # Coercivity and lower bound of the energy, varying flux -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- (6.3) on `{A = 0}` -/
theorem coer0 (hc : 0 < c) (hC : 1 ≤ C) {l0 l1 M0 : ℝ} (hl0 : 0 < l0) (hM0 : 0 ≤ M0) : ∃ K d1, 1 ≤ K ∧ 0 < d1 ∧ d1 ≤ 1 ∧
    ∀ (P : Prof c C) (k δ l σ κ : ℝ) (m : ℝ → ℝ), VP P l0 l1 M0 d1 k δ l σ κ m → ∀ Y : HH, iA P Y = 0 →
      1 / 2 * NV2 P k m κ Y ≤ EV P k m κ Y ∧ ‖HH.p0 Y‖ ≤ K * √δ * NV P k m κ Y := by
  obtain ⟨K1, d1, hK1, hd1, hd11, h1⟩ := p_bound hc hC (l1 := l1) hl0 hM0
  obtain ⟨K3, hK3, h3⟩ := Q_chi hc hC
  set t := 1 / (4 * K3 * K1) with ht
  have ht0 : 0 < t := by positivity
  have hd2 : 0 < min d1 (t ^ 2) := lt_min hd1 (by positivity)
  refine ⟨K1, min d1 (t ^ 2), hK1, hd2, (min_le_left _ _).trans hd11, fun P k δ l σ κ m h Y hY => ?_⟩
  have hδ := h.hδ
  have h' : VP P l0 l1 M0 d1 k δ l σ κ m := { h with hδ1 := h.hδ1.trans (min_le_left _ _) }
  have hκ0 : 0 ≤ κ := by rw [h.hκ]; positivity
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := NV_parts (P := P) (κ := κ) h.hk h.hm0 hκ0 Y
  have a1 := h1 P k δ l σ κ m h' Y
  rw [hY, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, ← n1] at a1
  set N := NV P k m κ Y
  have hst : √δ ≤ t := by rw [Real.sqrt_le_left ht0.le]; exact h.hδ1.trans (min_le_right _ _)
  have hs0 : 0 ≤ √δ := Real.sqrt_nonneg _
  have hp : ‖HH.p0 Y‖ ≤ K1 * √δ * N := by
    apply le_of_sq_le_sq _ (by positivity)
    calc _ ≤ K1 * δ * N ^ 2 := a1
      _ ≤ K1 ^ 2 * δ * N ^ 2 := by gcongr; nlinarith
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hδ.le]
  refine ⟨?_, hp⟩
  have a2 := (abs_le.1 (h3 P k Y h.hk h.hk1)).1
  rw [hY, norm_zero, add_zero] at a2
  have hpt : ‖HH.p0 Y‖ ≤ (1 / (4 * K3)) * N := by
    refine hp.trans ?_
    calc _ ≤ K1 * t * N := by gcongr
      _ = _ := by rw [ht]; field_simp
  have a3 : K3 * (‖HH.p0 Y‖ * √(Qr P k (chi P Y)) + ‖HH.p0 Y‖ ^ 2) ≤ 1 / 2 * N ^ 2 := by
    have hp0 := norm_nonneg (HH.p0 Y)
    have b1 : ‖HH.p0 Y‖ * √(Qr P k (chi P Y)) ≤ (1 / (4 * K3)) * N * N := by gcongr
    have b2 : ‖HH.p0 Y‖ ≤ N := hpt.trans (mul_le_of_le_one_left n0 (by rw [div_le_one (by positivity)]; linarith))
    have b3 : ‖HH.p0 Y‖ ^ 2 ≤ (1 / (4 * K3)) * N * N := by rw [sq]; gcongr
    calc _ ≤ K3 * ((1 / (4 * K3)) * N * N + (1 / (4 * K3)) * N * N) := by gcongr
      _ = _ := by field_simp; ring
  have e : EV P k m κ Y = NV2 P k m κ Y + (Qr P k (HH.p1 Y) - Qr P k (chi P Y)) := by unfold EV NV2; ring
  rw [e, ← n1]; linarith

theorem nk2_le_two (k : ℝ) (u v : H1) : nk2 k (u + v) ≤ 2 * nk2 k u + 2 * nk2 k v := by
  have h : ((nk2 k (u + v) + nk2 k (u - v) : ℝ) : ℂ) = ((2 * nk2 k u + 2 * nk2 k v : ℝ) : ℂ) := by
    push_cast
    rw [← ipk_self, ← ipk_self, ← ipk_self, ← ipk_self, sub_eq_add_neg, ← neg_one_smul ℂ v]
    simp only [ipk_add_left, ipk_add_right, ipk_smul_left, ipk_smul_right]; simp; ring
  have h2 : nk2 k (u + v) + nk2 k (u - v) = 2 * nk2 k u + 2 * nk2 k v := by exact_mod_cast h
  linarith [nk2_nonneg k (u - v)]

set_option maxHeartbeats 800000 in
/-- splitting of the energy along the trial pair -/
theorem E_low (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 M0 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hM0 : 0 ≤ M0) : ∃ K d1, 1 ≤ K ∧ 0 < d1 ∧ d1 ≤ 1 ∧
    ∀ (P : Prof c C) (k δ l σ κ : ℝ) (m : ℝ → ℝ) (h : TP P Ko Ki l0 l1 k δ l), VP P l0 l1 M0 d1 k δ l σ κ m →
      (|EV P k m κ (UA h)| ≤ K * (δ * δ ^ (1/4:ℝ)) ∧ δ / K ≤ κ * nk2 k (HH.x (UA h)) ∧ NT P k δ κ m (UA h) ≤ K * √δ ∧
        1 / K ≤ ‖iA P (UA h)‖ ∧ ‖iA P (UA h)‖ ≤ K) ∧
      ∀ U : HH, ∃ (α : ℂ) (Y : HH), U = α • UA h + Y ∧ iA P Y = 0 ∧
        -(K * (δ * δ ^ (1/4:ℝ))) * ‖α‖ ^ 2 + 1 / 4 * NV2 P k m κ Y ≤ EV P k m κ U ∧
        ‖α‖ ^ 2 * (δ / K) ≤ 2 * (κ * nk2 k (HH.x U)) + 2 * NV2 P k m κ Y := by
  obtain ⟨K1, d1, hK1, hd1, hd11, h1⟩ := UA_facts hc hC hKo hKi hl0 hl01 hM0
  obtain ⟨K2, d2, -, hd2, -, h2⟩ := coer0 (l1 := l1) hc hC hl0 hM0
  obtain ⟨K3, d3, hK3, hd3, -, h3⟩ := residual hc hC hKo hKi hl0 hl01 hM0
  refine ⟨K1 + 4 * K3 ^ 2, min d1 (min d2 d3), by nlinarith, lt_min hd1 (lt_min hd2 hd3), (min_le_left _ _).trans hd11,
    fun P k δ l σ κ m h hv => ?_⟩
  have hv1 : VP P l0 l1 M0 d1 k δ l σ κ m := { hv with hδ1 := hv.hδ1.trans (min_le_left _ _) }
  have hv2 : VP P l0 l1 M0 d2 k δ l σ κ m := { hv with hδ1 := hv.hδ1.trans ((min_le_right _ _).trans (min_le_left _ _)) }
  have hv3 : VP P l0 l1 M0 d3 k δ l σ κ m := { hv with hδ1 := hv.hδ1.trans ((min_le_right _ _).trans (min_le_right _ _)) }
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 P k δ l σ κ m h hv1
  have hδ := h.hδ
  have hκ0 : 0 ≤ κ := by rw [hv.hκ]; positivity
  have hK30 : 0 ≤ 4 * K3 ^ 2 := by positivity
  have hdd : 0 ≤ δ * δ ^ (1/4:ℝ) := by positivity
  have low : δ / (K1 + 4 * K3 ^ 2) ≤ κ * nk2 k (HH.x (UA h)) := le_trans (by gcongr; linarith) a4
  refine ⟨⟨a5.trans (by gcongr; linarith), low, a1.trans (by gcongr; linarith),
    le_trans (by gcongr; linarith) a3, a2.trans (by linarith)⟩, fun U => ?_⟩
  have hA0 : iA P (UA h) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at a3
    have : 0 < 1 / K1 := by positivity
    linarith
  set α := iA P U / iA P (UA h) with hα
  set Y := U - α • UA h with hY
  have hYA : iA P Y = 0 := by rw [hY, map_sub, map_smul, hα, smul_eq_mul, div_mul_cancel₀ _ hA0, sub_self]
  have eU : U = α • UA h + Y := by rw [hY]; abel
  refine ⟨α, Y, eU, hYA, ?_, ?_⟩
  · have b1 := (h2 P k δ l σ κ m hv2 Y hYA).1
    have b2 := h3 P k δ l σ κ m h hv3 Y
    have eNT : NT P k δ κ m Y = NV P k m κ Y := by unfold NT; rw [hYA, norm_zero, mul_zero, add_zero]
    rw [eNT] at b2
    obtain ⟨n0, n1, -⟩ := NV_parts (P := P) (κ := κ) hv.hk hv.hm0 hκ0 Y
    have e1 : EV P k m κ U = ‖α‖ ^ 2 * EV P k m κ (UA h) + 2 * (α * ⟪Y, Em P k m κ (UA h)⟫).re + EV P k m κ Y := by
      have q : ((EV P k m κ U : ℝ) : ℂ) = ((‖α‖ ^ 2 * EV P k m κ (UA h) + 2 * (α * ⟪Y, Em P k m κ (UA h)⟫).re + EV P k m κ Y : ℝ) : ℂ) := by
        rw [← EV_eq P k hv.hm]
        nth_rewrite 1 2 [eU]
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
          inner_smul_right, inner_smul_right, Em_symm P k hv.hm κ (UA h) Y, EV_eq P k hv.hm, EV_eq P k hv.hm]
        have e2 : (α * ⟪Y, Em P k m κ (UA h)⟫) + conj α * conj ⟪Y, Em P k m κ (UA h)⟫ =
            ((2 * (α * ⟪Y, Em P k m κ (UA h)⟫).re : ℝ) : ℂ) := by rw [← map_mul, Complex.add_conj]
        have e3 : conj α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        push_cast at e2 e3 ⊢
        linear_combination e2 + (EV P k m κ (UA h) : ℂ) * e3
      exact_mod_cast q
    set N := NV P k m κ Y with hN
    set ρ := K3 * (√δ * δ ^ (1/4:ℝ)) with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have c1 : -(‖α‖ * (ρ * N)) ≤ (α * ⟪Y, Em P k m κ (UA h)⟫).re := by
      have := (abs_le.1 (Complex.abs_re_le_norm (α * ⟪Y, Em P k m κ (UA h)⟫))).1
      rw [norm_mul] at this
      have c2 : ‖α‖ * ‖⟪Y, Em P k m κ (UA h)⟫‖ ≤ ‖α‖ * (ρ * N) := by gcongr
      linarith
    have c3 : 2 * (‖α‖ * (ρ * N)) ≤ 1 / 4 * N ^ 2 + 4 * ρ ^ 2 * ‖α‖ ^ 2 := by nlinarith [sq_nonneg (1 / 2 * N - 2 * (‖α‖ * ρ))]
    have c4 : ρ ^ 2 ≤ K3 ^ 2 * (δ * δ ^ (1/4:ℝ)) := by
      have hd1 : δ ^ (1/4:ℝ) ≤ 1 := Real.rpow_le_one hδ.le h.hδ1 (by norm_num)
      have hd0 : 0 ≤ δ ^ (1/4:ℝ) := by positivity
      rw [hρ, mul_pow, mul_pow, Real.sq_sqrt hδ.le]
      gcongr; nlinarith
    have c5 := (abs_le.1 a5).1
    have c6 : -(K1 * (δ * δ ^ (1/4:ℝ))) * ‖α‖ ^ 2 ≤ ‖α‖ ^ 2 * EV P k m κ (UA h) := by
      rw [mul_comm (‖α‖ ^ 2)]; exact mul_le_mul_of_nonneg_right c5 (sq_nonneg _)
    have c7 : 4 * ρ ^ 2 * ‖α‖ ^ 2 ≤ 4 * (K3 ^ 2 * (δ * δ ^ (1/4:ℝ))) * ‖α‖ ^ 2 := by gcongr
    rw [e1, ← n1]
    rw [← n1] at b1
    linarith
  · have b3 : α • HH.x (UA h) = HH.x U + (-1 : ℂ) • HH.x Y := by
      rw [hY, map_sub, map_smul]; simp
    have b4 := nk2_le_two k (HH.x U) ((-1 : ℂ) • HH.x Y)
    rw [← b3, nk2_smul, nk2_smul, norm_neg, norm_one, one_pow, one_mul] at b4
    have b5 := (NV_parts (P := P) (κ := κ) hv.hk hv.hm0 hκ0 Y).2.2.2.2.2.2
    calc _ ≤ ‖α‖ ^ 2 * (κ * nk2 k (HH.x (UA h))) := by gcongr
      _ = κ * (‖α‖ ^ 2 * nk2 k (HH.x (UA h))) := by ring
      _ ≤ κ * (2 * nk2 k (HH.x U) + 2 * nk2 k (HH.x Y)) := by gcongr
      _ ≤ _ := by linarith

/-- with a little more inertia the energy is positive definite -/
theorem E_pos (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 M0 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hM0 : 0 ≤ M0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) : ∃ K d1, 1 ≤ K ∧ 0 < d1 ∧ d1 ≤ 1 ∧
    ∀ (P : Prof c C) (k δ l σ κ : ℝ) (m : ℝ → ℝ) (h : TP P Ko Ki l0 l1 k δ l), VP P l0 l1 M0 d1 k δ l σ κ m →
      (EV P k m κ (UA h) < ε * (κ * nk2 k (HH.x (UA h)))) ∧
      ∀ U : HH, ∃ (α : ℂ) (Y : HH), U = α • UA h + Y ∧ iA P Y = 0 ∧
        1 / K * (δ * ‖α‖ ^ 2 + NV2 P k m κ Y) ≤ EV P k m κ U + ε * (κ * nk2 k (HH.x U)) := by
  obtain ⟨K, d1, hK, hd1, hd11, h1⟩ := E_low hc hC hKo hKi hl0 hl01 hM0
  have hK0 : 0 < K := by linarith
  set t := ε / (4 * K ^ 2) with ht
  have ht0 : 0 < t := by positivity
  refine ⟨8 * K / ε, min d1 (t ^ (4:ℝ)), ?_, lt_min hd1 (by positivity), (min_le_left _ _).trans hd11, fun P k δ l σ κ m h hv => ?_⟩
  · rw [le_div_iff₀ hε]; linarith
  have hv1 : VP P l0 l1 M0 d1 k δ l σ κ m := { hv with hδ1 := hv.hδ1.trans (min_le_left _ _) }
  obtain ⟨⟨a1, a2, -⟩, a3⟩ := h1 P k δ l σ κ m h hv1
  have hδ := h.hδ
  have hκ0 : 0 ≤ κ := by rw [hv.hκ]; positivity
  have hd : δ ^ (1/4:ℝ) ≤ t := by
    have := Real.rpow_le_rpow hδ.le (hv.hδ1.trans (min_le_right _ _)) (show (0:ℝ) ≤ 1/4 by norm_num)
    rwa [← Real.rpow_mul ht0.le, show (4:ℝ) * (1/4) = 1 by norm_num, Real.rpow_one] at this
  have hKt : K * (δ * δ ^ (1/4:ℝ)) ≤ ε / (4 * K) * δ := by
    calc _ ≤ K * (δ * t) := by gcongr
      _ = _ := by rw [ht]; field_simp
  constructor
  · have b1 := (abs_le.1 a1).2
    have b2 : ε / K * δ ≤ ε * (κ * nk2 k (HH.x (UA h))) := by
      calc _ = ε * (δ / K) := by ring
        _ ≤ _ := by gcongr
    have b3 : ε / (4 * K) * δ < ε / K * δ := by
      gcongr; linarith
    linarith
  · intro U
    obtain ⟨α, Y, e1, e2, e3, e4⟩ := a3 U
    refine ⟨α, Y, e1, e2, ?_⟩
    have n1 : 0 ≤ NV2 P k m κ Y := by
      obtain ⟨-, n1, -⟩ := NV_parts (P := P) (κ := κ) hv.hk hv.hm0 hκ0 Y
      rw [← n1]; positivity
    have b1 : K * (δ * δ ^ (1/4:ℝ)) * ‖α‖ ^ 2 ≤ ε / (4 * K) * δ * ‖α‖ ^ 2 := by gcongr
    have b2 : ε / (2 * K) * δ * ‖α‖ ^ 2 ≤ ε * (κ * nk2 k (HH.x U)) + ε * NV2 P k m κ Y := by
      have := mul_le_mul_of_nonneg_left e4 (show 0 ≤ ε / 2 by positivity)
      calc _ = ε / 2 * (‖α‖ ^ 2 * (δ / K)) := by field_simp
        _ ≤ _ := this
        _ = _ := by ring
    have b3 : ε * NV2 P k m κ Y ≤ 1 / 16 * NV2 P k m κ Y := by gcongr
    have b4 : 1 / (8 * K / ε) * (δ * ‖α‖ ^ 2 + NV2 P k m κ Y) ≤ ε / (4 * K) * δ * ‖α‖ ^ 2 + 1 / 8 * NV2 P k m κ Y := by
      have q1 : 1 / (8 * K / ε) = ε / (8 * K) := by field_simp
      rw [q1, mul_add]
      have q2 : ε / (8 * K) * (δ * ‖α‖ ^ 2) ≤ ε / (4 * K) * δ * ‖α‖ ^ 2 := by
        rw [← mul_assoc]; gcongr; linarith
      have q3 : ε / (8 * K) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have q4 : ε / (8 * K) * NV2 P k m κ Y ≤ 1 / 8 * NV2 P k m κ Y := by gcongr
      linarith
    have b5 : ε / (2 * K) * δ * ‖α‖ ^ 2 = ε / (4 * K) * δ * ‖α‖ ^ 2 + ε / (4 * K) * δ * ‖α‖ ^ 2 := by field_simp; ring
    linarith

end

end Tearing
