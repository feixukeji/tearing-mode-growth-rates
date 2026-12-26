import Tearing.Uniq

/-! # Uniqueness and simplicity near `γ_F`, constant resistivity: core estimate -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem ar_near {R D θ x y : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 64) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (h : |R - D| ≤ θ * (R + D)) (h2 : -D + D - y + 1 / 2 * x ≤ R - D) (hy : y ≤ θ * D) :
    R ≤ 2 * D ∧ x ≤ D / 8 ∧ D / 2 ≤ R - x := by
  obtain ⟨a, b⟩ := abs_le.1 h
  have t1 : θ * R ≤ 1 / 64 * R := by gcongr
  have t2 : θ * D ≤ 1 / 64 * D := by gcongr
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- shifted parameter: a complex `z` close to `s` -/
theorem Pc_near (P : Prof c C) {k η s ε : ℝ} (hk : 0 < k) (hη : 0 < η) (hs : 0 < s) {z : ℂ}
    (hε1 : ε ≤ 1) (hz : ‖z - s‖ ≤ ε * s) (U W : HH) :
    ‖⟪W, PcOp P k η z U⟫ - ⟪W, PcOp P k η s U⟫‖ ≤
      4 * ε * (√(RR P k (s / η) (s ^ 2 / k ^ 2) U) * √(RR P k (s / η) (s ^ 2 / k ^ 2) W)) := by
  rw [Pc_diff, norm_mul]
  have hm : ‖z + s‖ ≤ 3 * s := by
    have e : z + s = (z - s) + (2 * s : ℝ) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have h1 := Rb_le P hk hη hs hm U W
  have h0 : 0 ≤ ε * s := (norm_nonneg _).trans hz
  calc _ ≤ (ε * s) * (4 / s * (√(RR P k (s / η) (s ^ 2 / k ^ 2) U) * √(RR P k (s / η) (s ^ 2 / k ^ 2) W))) := by gcongr
    _ = _ := by field_simp

set_option maxHeartbeats 1600000 in
theorem core (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {d0 : ℝ} (hd0 : 0 < d0) :
    ∃ ε M, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < M ∧ ∀ (P : Prof c C) (k η : ℝ), 0 < k → k ≤ kb → 0 < η → M * η ≤ k ^ 4 →
      d0 / k ≤ P.D k →
      (∀ z : ℂ, ‖z - gF P k η‖ ≤ ε * gF P k η → ∀ Y : HH, HH.p0 Y = 0 → (∀ X, ⟪X, PcOp P k η z Y⟫ = 0) → Y = 0) ∧
      ∀ z1 z2 : ℂ, ‖z1 - gF P k η‖ ≤ ε * gF P k η → ‖z2 - gF P k η‖ ≤ ε * gF P k η →
      ∀ (U W δ : HH) (t m : ℂ), HH.p0 U = 1 → HH.p0 W = 1 → HH.p0 δ = 0 →
        (∀ X, ⟪X, PcOp P k η z1 U⟫ = 0) → (∀ X, ⟪X, PcOp P k η z2 W⟫ = 0) →
        ‖m‖ ≤ 3 * gF P k η → gF P k η ≤ m.re →
        (∀ X, ⟪X, PcOp P k η z2 δ⟫ = t * Rb P k η m U X) → t = 0 ∧ δ = 0 := by
  have hC0 := C0_pos
  obtain ⟨K0, hK0, hE0⟩ := EB_of hc hC kb hkb
  obtain ⟨K, hK, hE, hap⟩ := cf_apply hc hC kb hkb (d0 / C0) (K0 / C0) (by positivity) (by positivity)
  obtain ⟨Kv, hKv, hV⟩ := V_bounds hc hC kb hkb
  obtain ⟨K1, hK1, h1⟩ := cf_main hc hC kb hkb (M0 := 0) le_rfl
  have hKp : 0 < K := by linarith
  set θ : ℝ := 1 / 64 with hθ
  set X1 := Kv * (K ^ 2 / d0 + 2) with hX1
  set X2 := 16 * Kv * (8 + 2 * K / √d0) with hX2
  have hX10 : 0 < X1 := by positivity
  have hX20 : 0 < X2 := by positivity
  set ν0 := min (θ / (2 * X1)) (min (1 / (8 * X2)) (min (1 / (2 * Kv)) (min 1 (θ * C0 / K1)))) with hν0
  have hν00 : 0 < ν0 := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min one_pos (by positivity))))
  have n1 : X1 * ν0 ≤ θ / 2 := by
    calc _ ≤ X1 * (θ / (2 * X1)) := by gcongr; exact min_le_left _ _
      _ = _ := by field_simp
  have n2 : ν0 * X2 ≤ 1 / 8 := by
    calc _ ≤ (1 / (8 * X2)) * X2 := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = _ := by field_simp
  have n3 : ν0 ≤ 1 / (2 * Kv) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have n4 : ν0 ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have n5 : K1 * ν0 ≤ θ * C0 := by
    calc _ ≤ K1 * (θ * C0 / K1) := by
          gcongr
          exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      _ = _ := by field_simp
  obtain ⟨M, hM, h3⟩ := hap (ν0 ^ 2) (by positivity)
  refine ⟨1 / 1024, M, by norm_num, by norm_num, hM, fun P k η hk hkb' hη hMk hD => ?_⟩
  have hDp : 0 < P.D k := lt_of_lt_of_le (by positivity) hD
  set s := gF P k η with hsd
  have hs : 0 < s := gF_pos P hk hη hDp
  have hG : Gf P.b k η s = P.D k / C0 := by
    have := Gf_gF P hk hη hDp one_pos
    rwa [one_mul, Real.one_rpow, one_mul] at this
  obtain ⟨hcf, hω, hηk⟩ := h3 P k η s hk hkb' hη hMk hs
    (by rw [hG, div_div, mul_comm C0 k, ← div_div]; gcongr)
    (by rw [hG, div_div, mul_comm C0 k, ← div_div]; gcongr; exact (le_abs_self _).trans (hE0 P k hk hkb').2.2)
  obtain ⟨hVe, hVχ⟩ := hV P k hk hkb'
  have hVe := hVe _ hcf.hE
  have hσ : 0 < s / η := by positivity
  have hκ : 0 < s ^ 2 / k ^ 2 := by positivity
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hsσ : (√(s / η))⁻¹ ≤ ν0 * √k := by
    rw [← Real.sqrt_inv, ← Real.sqrt_sq hν00.le, ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    calc (s / η)⁻¹ = η / (s * k) * k := by field_simp
      _ ≤ _ := by gcongr
  have hkD : (√k)⁻¹ ≤ √(P.D k) / √d0 := by
    rw [← Real.sqrt_inv, ← Real.sqrt_div hDp.le]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hd0, inv_mul_eq_div]; exact hD
  have hKk : K / k ≤ K / d0 * P.D k := by
    calc K / k = K / d0 * (d0 / k) := by field_simp
      _ ≤ _ := by gcongr
  -- size of `w` and `V ψ`
  have hwL : ∀ U : HH, ‖wL P U‖ ≤ ν0 * √k * √(RR P k (s / η) (s ^ 2 / k ^ 2) U) := fun U =>
    (w_le_RR P hk hσ hκ.le U).trans (by gcongr)
  have hVL := fun U => Vψ_le P hk hVe hVχ hKv.le hσ.le hκ.le U
  -- coercivity
  have coer : ∀ z : ℂ, ‖z - s‖ ≤ 1 / 1024 * s → ∀ Y : HH, HH.p0 Y = 0 →
      1 / 4 * RR P k (s / η) (s ^ 2 / k ^ 2) Y ≤ ‖⟪Y, PcOp P k η z Y⟫‖ := by
    intro z hz Y hY
    have a1 := Pc_coer P hk hη hs hKv hVχ (hηk.trans (by gcongr)) Y hY
    have a2 := Pc_near P hk hη hs (by norm_num) hz Y Y
    have a0 := (RR_parts P hk hσ.le hκ.le Y).1
    rw [Real.mul_self_sqrt a0] at a2
    have a3 := norm_sub_norm_le (⟪Y, PcOp P k η s Y⟫) (⟪Y, PcOp P k η z Y⟫)
    rw [norm_sub_rev] at a3
    linarith
  have triv : ∀ z : ℂ, ‖z - s‖ ≤ 1 / 1024 * s → ∀ Y : HH, HH.p0 Y = 0 → ⟪Y, PcOp P k η z Y⟫ = 0 → Y = 0 := by
    intro z hz Y hY h
    obtain ⟨d, hd, hdd⟩ := RR_norm (σ := s / η) (κ := s ^ 2 / k ^ 2) P hk hσ.le hκ
    have h1 := hdd Y hY
    have h2 := coer z hz Y hY
    rw [h, norm_zero] at h2
    have h3 : ‖Y‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg Y])
  refine ⟨fun z hz Y hY h => triv z hz Y hY (h Y), fun z1 z2 hz1 hz2 U W δ t m hU hW hδ hUe hWe hm1 hm2 ht => ?_⟩
  -- solution of the constrained problem with right side `t Rb`
  have solve : ∀ z : ℂ, ‖z - s‖ ≤ 1 / 1024 * s → ∀ (Y U : HH) (t m : ℂ), ‖m‖ ≤ 3 * s → HH.p0 Y = 0 →
      ⟪Y, PcOp P k η z Y⟫ = t * Rb P k η m U Y →
      √(RR P k (s / η) (s ^ 2 / k ^ 2) Y) ≤ 16 * ‖t‖ / s * √(RR P k (s / η) (s ^ 2 / k ^ 2) U) := by
    intro z hz Y U t m hm hY h
    have a1 := coer z hz Y hY
    rw [h, norm_mul] at a1
    have a2 := Rb_le P hk hη hs hm U Y
    have a0 := (RR_parts P hk hσ.le hκ.le Y).1
    rw [← Real.mul_self_sqrt a0] at a1
    set q := √(RR P k (s / η) (s ^ 2 / k ^ 2) Y)
    set r := √(RR P k (s / η) (s ^ 2 / k ^ 2) U) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    rcases (Real.sqrt_nonneg (RR P k (s / η) (s ^ 2 / k ^ 2) Y)).eq_or_lt with h0 | h0
    · change 0 = q at h0; rw [← h0]; positivity
    · change 0 < q at h0
      refine le_of_mul_le_mul_right ?_ h0
      have a3 : ‖t‖ * ‖Rb P k η m U Y‖ ≤ ‖t‖ * (4 / s * (r * q)) := by gcongr
      calc q * q ≤ 4 * (‖t‖ * (4 / s * (r * q))) := by linarith
        _ = _ := by ring
  -- facts about eigenvectors
  have facts : ∀ z : ℂ, ‖z - s‖ ≤ 1 / 1024 * s → ∀ Y : HH, HH.p0 Y = 1 → (∀ X, ⟪X, PcOp P k η z Y⟫ = 0) →
      RR P k (s / η) (s ^ 2 / k ^ 2) Y ≤ 2 * P.D k ∧
      P.D k / 2 ≤ s / η * ‖wL P Y‖ ^ 2 + s ^ 2 / k ^ 2 * nk2 k (HH.x Y) := by
    intro z hz Y hY hYe
    obtain ⟨hR0, hRQ, hRw, hRN⟩ := RR_parts P hk hσ.le hκ.le Y
    have hEm := Em_RR (σ := s / η) (κ := s ^ 2 / k ^ 2) P hk Y
    rw [hY, norm_one, one_pow, mul_one] at hEm
    have a2 := Pc_near P hk hη hs (by norm_num) hz Y Y
    rw [Real.mul_self_sqrt hR0, hYe, zero_sub, norm_neg, Pc_split, Em_self P k (bdd_const _), hEm] at a2
    have a3 := hVL Y
    rw [hY, norm_one, one_mul] at a3
    have a4 := hwL Y
    have hdef : RR P k (s / η) (s ^ 2 / k ^ 2) Y = Qr P k (HH.p1 Y - HH.p0 Y • P.e k) +
      s / η * ‖wL P Y‖ ^ 2 + s ^ 2 / k ^ 2 * nk2 k (HH.x Y) := rfl
    set R := RR P k (s / η) (s ^ 2 / k ^ 2) Y with hR
    set r := √R with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hrr : r * r = R := Real.mul_self_sqrt hR0
    have hskk : (√k)⁻¹ * (√k)⁻¹ = 1 / k := by rw [← mul_inv, Real.mul_self_sqrt hk.le, one_div]
    have a5 : ‖⟪wL P Y, Vψ P Y⟫‖ ≤ θ / 2 * (R + P.D k) := by
      refine (norm_inner_le_norm _ _).trans ?_
      have b1 : √k * (K / k) * r ≤ K ^ 2 / d0 * P.D k + R := by
        have e : √k * (K / k) * r = (K * (√k)⁻¹) * r := by
          rw [div_eq_mul_one_div K k, ← hskk]; field_simp
        have e2 : (K * (√k)⁻¹) * (K * (√k)⁻¹) ≤ K ^ 2 / d0 * P.D k := by
          calc _ = K * (K * ((√k)⁻¹ * (√k)⁻¹)) := by ring
            _ = K * (K / k) := by rw [hskk]; ring
            _ ≤ K * (K / d0 * P.D k) := by gcongr
            _ = _ := by ring
        rw [e]; nlinarith [sq_nonneg (K * (√k)⁻¹ - r), sq_nonneg (K * (√k)⁻¹), sq_nonneg r]
      calc ‖wL P Y‖ * ‖Vψ P Y‖ ≤ (ν0 * √k * r) * (Kv * (K / k) + Kv * (√k)⁻¹ * r) := by gcongr
        _ = ν0 * Kv * (√k * (K / k) * r + r * r) := by field_simp
        _ ≤ ν0 * Kv * ((K ^ 2 / d0 * P.D k + R) + R) := by rw [hrr]; gcongr
        _ = ν0 * Kv * (K ^ 2 / d0 * P.D k + 2 * R) := by ring
        _ ≤ ν0 * Kv * ((K ^ 2 / d0 + 2) * (R + P.D k)) := by
            gcongr
            have := mul_nonneg (by positivity : 0 ≤ K ^ 2 / d0) hR0
            nlinarith
        _ = X1 * ν0 * (R + P.D k) := by rw [hX1]; ring
        _ ≤ _ := by gcongr
    have a6 : |R - P.D k| ≤ θ * (R + P.D k) := by
      have b1 : ‖((R - P.D k : ℝ) : ℂ)‖ ≤ 4 * (1 / 1024) * R + θ / 2 * (R + P.D k) := by
        have := norm_sub_le (((R - P.D k : ℝ) : ℂ) + ⟪wL P Y, Vψ P Y⟫) (⟪wL P Y, Vψ P Y⟫)
        rw [add_sub_cancel_right] at this
        linarith
      rw [Complex.norm_real, Real.norm_eq_abs] at b1
      refine b1.trans ?_
      rw [hθ]; nlinarith
    have a7 := (h1 P k (K / k) (s / η) (s ^ 2 / k ^ 2) _ hcf (fun _ => s / η) (bdd_const _) (fun _ _ => hσ.le)
      (weight_c hσ.le)).1 Y
    have hGe : (s / η * (P.b * k / √(s * η)) ^ (-(1/2):ℝ)) = P.D k / C0 := hG
    rw [hEm, hGe, hY, norm_one, one_pow, one_mul, one_smul] at a7
    have a8 : Qr P k (HH.p1 Y - HH.p0 Y • P.e k) ≤ N0 P k (s ^ 2 / k ^ 2) (Y - Ua P hcf) ^ 2 := by
      rw [N0_sq hk hκ.le]
      have e : HH.p1 (Y - Ua P hcf) - HH.p0 (Y - Ua P hcf) • P.e k = HH.p1 Y - HH.p0 Y • P.e k := by
        rw [map_sub, map_sub, hY, Ua_p0, sub_self, zero_smul, sub_zero, one_smul]; rfl
      rw [e]
      have := mul_nonneg hκ.le (nk2_nonneg k (HH.x (Y - Ua P hcf)))
      linarith
    have a9 : P.D k / C0 * (K1 * omR (K / k) (s / η) (P.b * k / √(s * η))) ≤ θ * P.D k := by
      have : ν0 ^ 2 ≤ ν0 := by nlinarith
      calc _ ≤ P.D k / C0 * (K1 * ν0) := by gcongr; exact hω.trans this
        _ ≤ P.D k / C0 * (θ * C0) := by gcongr
        _ = _ := by field_simp
    have a10 : P.D k / C0 * (C0 - K1 * omR (K / k) (s / η) (P.b * k / √(s * η))) =
        P.D k - P.D k / C0 * (K1 * omR (K / k) (s / η) (P.b * k / √(s * η))) := by field_simp
    rw [a10] at a7
    obtain ⟨c1, c2, c3⟩ := ar_near (x := Qr P k (HH.p1 Y - HH.p0 Y • P.e k)) (by norm_num) le_rfl hR0 hDp.le a6
      (by linarith) a9
    exact ⟨c1, by linarith⟩
  -- the conjugate eigenvector
  have hWJ : ∀ X, ⟪X, PcOp P k η (conj z2) (HH.J W)⟫ = 0 := by
    intro X
    have := PcOp_J P k η z2 W (HH.J X)
    rw [HH.J_J, hWe, map_zero] at this; exact this
  have hz2' : ‖conj z2 - s‖ ≤ 1 / 1024 * s := by
    rw [← Complex.conj_ofReal, ← map_sub, RCLike.norm_conj]; exact hz2
  have hWJ0 : HH.p0 (HH.J W) = 1 := by rw [HH.p0_J, hW, map_one]
  obtain ⟨u1, u2⟩ := facts z1 hz1 U hU hUe
  obtain ⟨w1, -⟩ := facts z2 hz2 W hW hWe
  set rU := √(RR P k (s / η) (s ^ 2 / k ^ 2) U) with hrU
  set rW := √(RR P k (s / η) (s ^ 2 / k ^ 2) W) with hrW
  have hrU0 : 0 ≤ rU := Real.sqrt_nonneg _
  have hrW0 : 0 ≤ rW := Real.sqrt_nonneg _
  have hDD : √(2 * P.D k) ≤ 2 * √(P.D k) := by
    rw [Real.sqrt_mul (by norm_num)]; gcongr
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have rU2 : rU ≤ 2 * √(P.D k) := (Real.sqrt_le_sqrt u1).trans hDD
  have rW2 : rW ≤ 2 * √(P.D k) := (Real.sqrt_le_sqrt w1).trans hDD
  have hrUU : rU * rU ≤ 2 * P.D k := by rw [hrU, Real.mul_self_sqrt (RR_parts P hk hσ.le hκ.le U).1]; exact u1
  -- lower bound of the derivative
  have low : P.D k / (4 * s) ≤ ‖Rb P k η m U (HH.J W)‖ := by
    set Y := HH.J W - U with hY
    have hY0 : HH.p0 Y = 0 := by rw [hY, map_sub, hWJ0, hU, sub_self]
    have b1 : ⟪Y, PcOp P k η (conj z2) Y⟫ = (z1 - conj z2) * Rb P k η (z1 + conj z2) U Y := by
      rw [← Pc_diff, hUe, zero_sub]
      nth_rewrite 2 [hY]
      rw [map_sub, inner_sub_right, hWJ, zero_sub]
    have hzz : ‖z1 - conj z2‖ ≤ 2 * (1 / 1024) * s := by
      have : z1 - conj z2 = (z1 - s) - (conj z2 - s) := by ring
      rw [this]; refine (norm_sub_le _ _).trans ?_; linarith
    have hzz' : ‖z1 + conj z2‖ ≤ 3 * s := by
      have : z1 + conj z2 = (z1 - s) + (conj z2 - s) + (2 * s : ℝ) := by push_cast; ring
      rw [this]
      refine (norm_add₃_le).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    have b2 := solve _ hz2' Y U _ _ hzz' hY0 b1
    have b3 : √(RR P k (s / η) (s ^ 2 / k ^ 2) Y) ≤ 1 / 32 * rU := by
      refine b2.trans ?_
      calc _ ≤ 16 * (2 * (1 / 1024) * s) / s * rU := by gcongr
        _ = _ := by field_simp; ring
    have b4 := Rb_le P hk hη hs hm1 U Y
    have b5 : ‖Rb P k η m U Y‖ ≤ 1 / (4 * s) * P.D k := by
      refine b4.trans ?_
      calc _ ≤ 4 / s * (rU * (1 / 32 * rU)) := by gcongr
        _ = 1 / (8 * s) * (rU * rU) := by field_simp; ring
        _ ≤ 1 / (8 * s) * (2 * P.D k) := by gcongr
        _ = _ := by field_simp; ring
    have b6 : Rb P k η m U (HH.J W) = Rb P k η m U U + Rb P k η m U Y := by
      have e : HH.J W = U + Y := by rw [hY]; abel
      rw [e]
      unfold Rb
      rw [map_add, map_add, inner_add_left, ipk_add_right]; ring
    have b7 : P.D k / (2 * s) ≤ ‖Rb P k η m U U‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      have e : (Rb P k η m U U).re = 1 / η * ‖wL P U‖ ^ 2 + m.re / k ^ 2 * nk2 k (HH.x U) := by
        unfold Rb
        rw [inner_self_eq_norm_sq_to_K, ipk_self]
        have : (1 / (η:ℂ) * (‖wL P U‖ : ℂ) ^ 2 + m / (k:ℂ) ^ 2 * (nk2 k (HH.x U) : ℂ)) =
            ((1 / η * ‖wL P U‖ ^ 2 : ℝ) : ℂ) + m * ((1 / k ^ 2 * nk2 k (HH.x U) : ℝ) : ℂ) := by push_cast; ring
        refine (congrArg Complex.re this).trans ?_
        rw [Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal]; ring
      rw [e]
      have := nk2_nonneg k (HH.x U)
      calc P.D k / (2 * s) = 1 / s * (P.D k / 2) := by field_simp
        _ ≤ 1 / s * (s / η * ‖wL P U‖ ^ 2 + s ^ 2 / k ^ 2 * nk2 k (HH.x U)) := by gcongr
        _ = 1 / η * ‖wL P U‖ ^ 2 + s / k ^ 2 * nk2 k (HH.x U) := by field_simp
        _ ≤ _ := by gcongr
    have b8 := norm_sub_le (Rb P k η m U U + Rb P k η m U Y) (Rb P k η m U Y)
    rw [add_sub_cancel_right] at b8
    rw [b6]
    have e : P.D k / (2 * s) = P.D k / (4 * s) + 1 / (4 * s) * P.D k := by field_simp; norm_num
    linarith
  -- the pairing
  have hpair : t * Rb P k η m U (HH.J W) = ⟪wL P (HH.J W), Vψ P δ⟫ - ⟪wL P (HH.J δ), Vψ P W⟫ := by
    rw [← ht, ← Pc_antisymm P k η z2, hWe, sub_zero]
  have hq := solve z2 hz2 δ U t m hm1 hδ (ht δ)
  set q := √(RR P k (s / η) (s ^ 2 / k ^ 2) δ) with hqd
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hup : ‖t‖ * ‖Rb P k η m U (HH.J W)‖ ≤ ‖t‖ * (1 / 8 * (P.D k / s)) := by
    rw [← norm_mul, hpair]
    have c1 := hwL (HH.J W); rw [RR_J P hk, ← hrW] at c1
    have c2 := hwL (HH.J δ); rw [RR_J P hk, ← hqd] at c2
    have c3 := hVL δ; rw [hδ, norm_zero, zero_mul, zero_add, ← hqd] at c3
    have c4 := hVL W; rw [hW, norm_one, one_mul, ← hrW] at c4
    refine (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_)
    have hsD := Real.sqrt_pos.2 hDp
    have hsd := Real.sqrt_pos.2 hd0
    calc _ ≤ (ν0 * √k * rW) * (Kv * (√k)⁻¹ * q) + (ν0 * √k * q) * (Kv * (K / k) + Kv * (√k)⁻¹ * rW) := by gcongr
      _ = ν0 * q * Kv * (2 * rW + K * (√k)⁻¹) := by
          have : K / k = K * ((√k)⁻¹ * (√k)⁻¹) := by rw [← mul_inv, Real.mul_self_sqrt hk.le]; rfl
          rw [this]; field_simp; ring
      _ ≤ ν0 * (16 * ‖t‖ / s * (2 * √(P.D k))) * Kv * (2 * (2 * √(P.D k)) + K * (√(P.D k) / √d0)) := by
          gcongr; exact hq.trans (by gcongr)
      _ = ‖t‖ * ((ν0 * (16 * Kv * (8 + 2 * K / √d0))) * ((√(P.D k) * √(P.D k)) / s)) := by field_simp; ring
      _ ≤ _ := by
          rw [Real.mul_self_sqrt hDp.le]
          gcongr
  have ht0 : t = 0 := by
    by_contra h
    have h0 : 0 < ‖t‖ := norm_pos_iff.2 h
    have := le_of_mul_le_mul_left hup h0
    have e : P.D k / (4 * s) = 1 / 4 * (P.D k / s) := by field_simp
    have : 0 < P.D k / s := by positivity
    linarith
  exact ⟨ht0, triv z2 hz2 δ hδ (by rw [ht, ht0, zero_mul])⟩

end

end Tearing
