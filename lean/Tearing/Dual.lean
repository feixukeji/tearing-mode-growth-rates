import Tearing.Beta

/-! # The scalar equation (3.7), by duality with the constant-flux trial pair -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem EB.mono {P : Prof c C} {k E E' : ℝ} (h : EB P k E) (hE : E ≤ E') : EB P k E' :=
  ⟨h.E1.trans hE, fun x hx => (h.e_le x hx).trans hE, fun x hx => (h.e1_le x hx).trans hE, h.d_le.trans hE, h.L2_le.trans hE⟩

theorem nk_J (k : ℝ) (u : H1) : nk k (H1.J u) = nk k u := by
  have h := ipk_JJ k u u
  rw [ipk_self, ipk_self, Complex.conj_ofReal] at h
  unfold nk; rw [Complex.ofReal_injective h]

/-- the eigenvalue equation paired with the trial functions -/
theorem dual_eq (P : Prof c C) {k η : ℝ} (hk : 0 < k) {z β : ℂ} (h : Sec β) {U : HH} (hU : ∀ W, ⟪W, PcOp P k η z U⟫ = 0) :
    -(P.D k : ℂ) * HH.p0 U + z / η * ⟪H1.toL2 (H1.J (HH.p1 U)), wv P (P.e k) (xiA P h k)⟫ +
      ⟪mulL P.V (H1.toL2 (H1.J (HH.p1 U))), wv P (P.e k) (xiA P h k)⟫ +
      (z ^ 2 / k ^ 2 * ipk k (xiA P h k : H1) (H1.J (HH.x U)) -
        z / η * ⟪H1.toL2 (H1.J (HH.x U)), mulL P.F (wv P (P.e k) (xiA P h k))⟫) = 0 := by
  set wa := wv P (P.e k) (xiA P h k) with hwa
  have h1 := PcOp_J P k η z U (HH.J (HH.mk (P.e k) (xiA P h k)))
  rw [hU, map_zero, HH.J_J, inner_PcOp] at h1
  simp only [Pc, HH.p1_mk, HH.x_mk, HH.p1_J, HH.x_J] at h1
  rw [← hwa] at h1
  have h2 := congrArg (starRingEnd ℂ) h1
  simp only [map_add, map_mul, map_div₀, map_pow, Complex.conj_conj, Complex.conj_ofReal, Qs_conj, ipk_conj,
    inner_conj_symm, map_zero, inner_add_left, inner_smul_left] at h2
  rw [Qs_e P hk, H1.J_f _ le_rfl, Complex.conj_conj] at h2
  have e1 : wv P (H1.J (HH.p1 U)) (H1.J (HH.x U)) = H1.toL2 (H1.J (HH.p1 U)) - mulL P.F (H1.toL2 (H1.J (HH.x U))) := rfl
  rw [e1, inner_sub_left, mulL_symm P.bddF] at h2
  rw [HH.p0_apply]
  linear_combination h2

set_option maxHeartbeats 1600000 in
theorem dual (hc : 0 < c) (hC : 1 ≤ C) {ka kb B L : ℝ} (hka : 0 < ka) (hkab : ka ≤ kb) (hB : 1 ≤ B) (hL : 0 ≤ L) :
    ∃ K, 0 < K ∧ ∀ (P : Prof c C) (k η : ℝ) (z : ℂ) (U : HH), ka ≤ k → k ≤ kb → 0 < η → 0 < z.re →
      (∀ x, 0 < x → |P.V x - P.V 0| ≤ L * x) →
      K ≤ ‖βz P.b k η z‖ → (∀ W, ⟪W, PcOp P k η z U⟫ = 0) → EB3 P k η B z U →
      ‖-(P.D k : ℂ) + C0 * βz P.b k η z ^ (-(1/2) : ℂ) * (z / η + P.V 0)‖ ≤
        K * ‖βz P.b k η z‖ ^ (-(3/4) : ℝ) * (1 + ‖z‖ / η) := by
  have hkb : 0 < kb := hka.trans_le hkab
  have hC0 : 0 < C := by linarith
  obtain ⟨KE, hKE, hEB⟩ := EB_of hc hC kb hkb
  obtain ⟨Kd, cd, hKd, hcd, hKk⟩ := compact_k (C := C) hc hC hka hkab
  obtain ⟨K1, hK1, h1⟩ := kin_res hc hC kb hkb
  obtain ⟨K3, hK3, h3⟩ := qe_six
  have hKE0 : 0 < KE := by linarith
  set E := KE / ka with hE
  have hE0 : 0 < E := by positivity
  set Kψ := Kd + √(B / cd) with hKψ
  have hKψ0 : 0 < Kψ := by have := Real.sqrt_nonneg (B / cd); linarith
  set M1 := K3 * (E * (Kψ + 1)) with hM1
  set M2 := K3 * (C * E * (Kψ + 1) + L) with hM2
  set M3 := K1 * E * √B * (1 + 2 * C ^ 2) * (kb / (c * ka)) with hM3
  have hM10 : 0 < M1 := by positivity
  have hM20 : 0 < M2 := by positivity
  have hM30 : 0 < M3 := by positivity
  refine ⟨M1 + M2 + M3 + 1 + E ^ 2 + 1 / ka ^ 2, by positivity, fun P k η z U hka' hkb' hη hz hLip hKβ hU hEB3 => ?_⟩
  have hk : 0 < k := hka.trans_le hka'
  have hb := P.b_pos
  have hbc := P.b_ge
  have hz0 : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hsec := βz_sec (b := P.b) (k := k) hb hk hη hz
  have hβn := βz_norm (η := η) (z := z) hb hk
  have hrel := βz_rel (b := P.b) hk hη hz
  set β := βz P.b k η z with hβ
  set a := ‖β‖ with ha
  have hka2 : 0 < 1 / ka ^ 2 := by positivity
  have hE2 := sq_nonneg E
  have ha1 : 1 ≤ a := by linarith
  have haE : E ≤ √a := by rw [← Real.sqrt_sq hE0.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hak : 1 / ka ^ 2 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hEk : EB P k E := (hEB P k hk hkb').1.mono (by rw [hE]; exact div_le_div_of_nonneg_left hKE0.le hka hka')
  obtain ⟨-, hen, -, hcoer⟩ := hKk P k hka' hkb'
  set p := ‖HH.p0 U‖ with hp
  have hp0 := hEB3.p_pos
  have hχm : HH.p1 U - HH.p0 U • P.e k ∈ H10 := sub_mem hk (HH.p1 U)
  have hχn : ‖HH.p1 U - HH.p0 U • P.e k‖ ≤ √(B / cd) * p := by
    have h5 := (hcoer _ hχm).trans hEB3.Q_le
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hcd]; linarith
  have hψn : ‖HH.p1 U‖ ≤ Kψ * p := by
    have e : HH.p1 U = HH.p0 U • P.e k + (HH.p1 U - HH.p0 U • P.e k) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    calc _ ≤ p * Kd + √(B / cd) * p := by gcongr
      _ = _ := by ring
  have hdψ : ‖H1.d (HH.p1 U)‖ ≤ Kψ * p := by
    refine le_trans ?_ hψn
    have := H1.norm_sq (HH.p1 U)
    apply le_of_sq_le_sq _ (norm_nonneg _); nlinarith [sq_nonneg ‖H1.toL2 (HH.p1 U)‖]
  -- pointwise
  have hpt : ∀ x, 0 < x → ‖(P.er k x : ℂ) * H1.f (HH.p1 U) x - HH.p0 U‖ ≤ E * (Kψ * p) * √x + E * p * x := by
    intro x hx
    have e : (P.er k x : ℂ) * H1.f (HH.p1 U) x - HH.p0 U = P.er k x * (H1.f (HH.p1 U) x - H1.f (HH.p1 U) 0) +
        ((P.er k x - 1 : ℝ) : ℂ) * HH.p0 U := by rw [HH.p0_apply]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have q1 := hEk.e_le x hx.le
    have q2 := hEk.e_sub hk hx.le
    have q3 := (H1.f_sub_zero_le (HH.p1 U) hx.le).trans (mul_le_mul_of_nonneg_left hdψ (Real.sqrt_nonneg x))
    calc _ ≤ E * (√x * (Kψ * p)) + E * x * p := by gcongr
      _ = _ := by ring
  have hwa := wv_xiA P hsec hk
  set wa := wv P (P.e k) (xiA P hsec k) with hwad
  have hiq := (qb_integrable hsec).integrableOn (s := Ioi 0)
  have hra : a ^ (-1:ℝ) ≤ a ^ (-(3/4):ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have hra0 : 0 < a ^ (-(3/4):ℝ) := by positivity
  -- (1)
  have T1 : ‖⟪H1.toL2 (H1.J (HH.p1 U)), wa⟫ - HH.p0 U * (C0 * β ^ (-(1/2) : ℂ))‖ ≤ M1 * a ^ (-(3/4):ℝ) * p := by
    have e1 : ⟪H1.toL2 (H1.J (HH.p1 U)), wa⟫ - HH.p0 U * (C0 * β ^ (-(1/2) : ℂ)) =
        ∫ x in Ioi (0:ℝ), (wa x * conj ((H1.toL2 (H1.J (HH.p1 U)) : ℝ → ℂ) x) - HH.p0 U * qb β x) := by
      rw [integral_sub]
      · rw [L2.inner_eq, integral_const_mul, integral_qb hsec]
      · exact (L2.integrable_inner (𝕜 := ℂ) (H1.toL2 (H1.J (HH.p1 U))) wa).congr
          (Eventually.of_forall fun x => by simp [RCLike.inner_apply])
      · exact hiq.const_mul _
    rw [e1]
    have := h3 β E hsec hE0.le haE (fun x => wa x * conj ((H1.toL2 (H1.J (HH.p1 U)) : ℝ → ℂ) x) - HH.p0 U * qb β x)
      0 (E * (Kψ * p)) (E * p) 0 0 0 le_rfl (by positivity) (by positivity) le_rfl le_rfl le_rfl
      (by
        filter_upwards [hwa, H1.ae_eq (H1.J (HH.p1 U)), ae_μp_pos] with x b1 b2 hx
        rw [b1, b2, H1.J_f _ hx.le, Complex.conj_conj]
        have g2 : qb β x * P.er k x * H1.f (HH.p1 U) x - HH.p0 U * qb β x =
          qb β x * (P.er k x * H1.f (HH.p1 U) x - HH.p0 U) := by ring
        rw [g2, norm_mul]
        have g3 := hpt x hx
        rw [Real.sqrt_eq_rpow] at g3
        have g4 : ‖qb β x‖ ≤ (1 + E * x) * ‖qb β x‖ := le_mul_of_one_le_left (norm_nonneg _) (by
          have : 0 ≤ E * x := by positivity
          linarith)
        calc _ ≤ ((1 + E * x) * ‖qb β x‖) * (E * (Kψ * p) * x ^ (1/2:ℝ) + E * p * x) := by gcongr
          _ = _ := by ring)
    refine this.trans ?_
    calc _ = K3 * (E * (Kψ * p) * a ^ (-(3/4):ℝ) + E * p * a ^ (-1:ℝ)) := by ring
      _ ≤ K3 * (E * (Kψ * p) * a ^ (-(3/4):ℝ) + E * p * a ^ (-(3/4):ℝ)) := by gcongr
      _ = _ := by rw [hM1]; ring
  -- (2)
  have T2 : ‖⟪mulL P.V (H1.toL2 (H1.J (HH.p1 U))), wa⟫ - P.V 0 * HH.p0 U * (C0 * β ^ (-(1/2) : ℂ))‖ ≤ M2 * a ^ (-(3/4):ℝ) * p := by
    have e1 : ⟪mulL P.V (H1.toL2 (H1.J (HH.p1 U))), wa⟫ - P.V 0 * HH.p0 U * (C0 * β ^ (-(1/2) : ℂ)) =
        ∫ x in Ioi (0:ℝ), (wa x * conj ((mulL P.V (H1.toL2 (H1.J (HH.p1 U))) : ℝ → ℂ) x) - P.V 0 * HH.p0 U * qb β x) := by
      rw [integral_sub]
      · rw [L2.inner_eq, integral_const_mul, integral_qb hsec]
      · exact (L2.integrable_inner (𝕜 := ℂ) (mulL P.V (H1.toL2 (H1.J (HH.p1 U)))) wa).congr
          (Eventually.of_forall fun x => by simp [RCLike.inner_apply])
      · exact hiq.const_mul _
    rw [e1]
    have := h3 β E hsec hE0.le haE
      (fun x => wa x * conj ((mulL P.V (H1.toL2 (H1.J (HH.p1 U))) : ℝ → ℂ) x) - P.V 0 * HH.p0 U * qb β x)
      0 (C * (E * (Kψ * p))) (C * (E * p) + L * p) 0 0 0 le_rfl (by positivity) (by positivity) le_rfl le_rfl le_rfl
      (by
        filter_upwards [hwa, H1.ae_eq (H1.J (HH.p1 U)), mulL_ae P.bddV (H1.toL2 (H1.J (HH.p1 U))), ae_μp_pos] with x b1 b2 b3 hx
        rw [b1, b3, b2, H1.J_f _ hx.le]
        have g2 : qb β x * P.er k x * conj ((P.V x : ℂ) * conj (H1.f (HH.p1 U) x)) - P.V 0 * HH.p0 U * qb β x =
          qb β x * (P.V x * (P.er k x * H1.f (HH.p1 U) x - HH.p0 U) + ((P.V x - P.V 0 : ℝ) : ℂ) * HH.p0 U) := by
          simp; ring
        rw [g2, norm_mul]
        have g3 := hpt x hx
        rw [Real.sqrt_eq_rpow] at g3
        have g5 : ‖(P.V x * (P.er k x * H1.f (HH.p1 U) x - HH.p0 U) + ((P.V x - P.V 0 : ℝ) : ℂ) * HH.p0 U : ℂ)‖ ≤
            C * (E * (Kψ * p) * x ^ (1/2:ℝ) + E * p * x) + L * x * p := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have := P.V_le hx.le; have := hLip x hx
          gcongr
        have g4 : ‖qb β x‖ ≤ (1 + E * x) * ‖qb β x‖ := le_mul_of_one_le_left (norm_nonneg _) (by
          have : 0 ≤ E * x := by positivity
          linarith)
        calc _ ≤ ((1 + E * x) * ‖qb β x‖) * (C * (E * (Kψ * p) * x ^ (1/2:ℝ) + E * p * x) + L * x * p) := by gcongr
          _ = _ := by ring)
    refine this.trans ?_
    calc _ = K3 * (C * (E * (Kψ * p)) * a ^ (-(3/4):ℝ) + (C * (E * p) + L * p) * a ^ (-1:ℝ)) := by ring
      _ ≤ K3 * (C * (E * (Kψ * p)) * a ^ (-(3/4):ℝ) + (C * (E * p) + L * p) * a ^ (-(3/4):ℝ)) := by gcongr
      _ = _ := by rw [hM2]; ring
  -- (3)
  have hσ0 : 0 ≤ ‖z‖ / η := by positivity
  have T3 : ‖z ^ 2 / k ^ 2 * ipk k (xiA P hsec k : H1) (H1.J (HH.x U)) -
        z / η * ⟪H1.toL2 (H1.J (HH.x U)), mulL P.F wa⟫‖ ≤ M3 * a ^ (-(3/4):ℝ) * (1 + ‖z‖ / η) * p := by
    have := h1 P k E β (z / η) (z ^ 2 / k ^ 2) hsec hk hkb' ha1 hEk hrel ⟨H1.J (HH.x U), J_mem (HH.x_mem U)⟩
    refine this.trans ?_
    simp only
    rw [nk_J]
    have n1 : ‖(z / η : ℂ)‖ = ‖z‖ / η := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le]
    have n2 : ‖(z ^ 2 / k ^ 2 : ℂ)‖ = ‖z‖ / η * P.b ^ 2 / a ^ 2 := by
      have := congrArg norm hrel
      rw [norm_mul, norm_pow, norm_mul, n1, norm_pow, Complex.norm_real, Real.norm_of_nonneg hb.le] at this
      rw [eq_div_iff (by positivity)]; exact this
    rw [n1, n2]
    have nξ : nk k (HH.x U) ≤ kb / ‖z‖ * (√B * √(1 + η / ‖z‖)) * p := by
      have h5 := hEB3.K_le
      rw [← nk_sq] at h5
      have h6 : (‖z‖ / k * nk k (HH.x U)) ^ 2 ≤ (√B * √(1 + η / ‖z‖) * p) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        calc _ = ‖z‖ ^ 2 / k ^ 2 * nk k (HH.x U) ^ 2 := by ring
          _ ≤ _ := h5
      have h7 := le_of_sq_le_sq h6 (by positivity)
      have h8 := nk_nonneg k (HH.x U)
      calc nk k (HH.x U) = k / ‖z‖ * (‖z‖ / k * nk k (HH.x U)) := by field_simp
        _ ≤ kb / ‖z‖ * (√B * √(1 + η / ‖z‖) * p) := by gcongr
        _ = _ := by ring
    have hk4 : (√k)⁻¹ ≤ a ^ (1/4:ℝ) := by
      have h5 : (√k)⁻¹ ≤ (√ka)⁻¹ := inv_anti₀ (Real.sqrt_pos.2 hka) (Real.sqrt_le_sqrt hka')
      have h6 : (√ka)⁻¹ = (1 / ka ^ 2) ^ (1/4:ℝ) := by
        rw [one_div, ← Real.sqrt_inv, Real.sqrt_eq_rpow, ← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [h6] at h5
      exact h5.trans (Real.rpow_le_rpow hka2.le hak (by norm_num))
    have r1 : 1 / a ^ 2 * a ^ (1/4:ℝ) = a ^ (-(7/4):ℝ) := by
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg ha0.le, ← Real.rpow_add ha0]; norm_num
    have r2 : a * a ^ (-(7/4):ℝ) = a ^ (-(3/4):ℝ) := by
      nth_rewrite 1 [← Real.rpow_one a]; rw [← Real.rpow_add ha0]; norm_num
    have hbr : ‖z‖ / η * a ^ (-(7/4):ℝ) + ‖z‖ / η * P.b ^ 2 / a ^ 2 * (a ^ (1/4:ℝ) + (√k)⁻¹) ≤
        ‖z‖ / η * ((1 + 2 * C ^ 2) * a ^ (-(7/4):ℝ)) := by
      have := P.b_le
      calc _ ≤ ‖z‖ / η * a ^ (-(7/4):ℝ) + ‖z‖ / η * C ^ 2 / a ^ 2 * (a ^ (1/4:ℝ) + a ^ (1/4:ℝ)) := by gcongr
        _ = ‖z‖ / η * (a ^ (-(7/4):ℝ) + 2 * C ^ 2 * (1 / a ^ 2 * a ^ (1/4:ℝ))) := by ring
        _ = _ := by rw [r1]; ring
    -- `1/η = √(|z|/η) a/(bk)`
    have hηa : 1 / η = √(‖z‖ / η) * a / (P.b * k) := by
      rw [hβn, Real.sqrt_mul hz0.le, Real.sqrt_div hz0.le]
      have s1 : 0 < √‖z‖ := Real.sqrt_pos.2 hz0
      have s2 : 0 < √η := Real.sqrt_pos.2 hη
      field_simp
      exact Real.sq_sqrt hη.le
    have hsq : √(‖z‖ / η) * √(1 + η / ‖z‖) ≤ 1 + ‖z‖ / η := by
      rw [← Real.sqrt_mul hσ0, Real.sqrt_le_left (by positivity)]
      have : ‖z‖ / η * (1 + η / ‖z‖) = 1 + ‖z‖ / η := by field_simp; ring
      rw [this]; nlinarith
    calc _ ≤ K1 * E * (kb / ‖z‖ * (√B * √(1 + η / ‖z‖)) * p) * (‖z‖ / η * ((1 + 2 * C ^ 2) * a ^ (-(7/4):ℝ))) := by gcongr
      _ = K1 * E * √B * (1 + 2 * C ^ 2) * kb * p * √(1 + η / ‖z‖) * a ^ (-(7/4):ℝ) * (1 / η) := by field_simp
      _ = K1 * E * √B * (1 + 2 * C ^ 2) * (kb / (P.b * k)) * p * (√(‖z‖ / η) * √(1 + η / ‖z‖)) * (a * a ^ (-(7/4):ℝ)) := by
          rw [hηa]; ring
      _ ≤ K1 * E * √B * (1 + 2 * C ^ 2) * (kb / (c * ka)) * p * (1 + ‖z‖ / η) * (a * a ^ (-(7/4):ℝ)) := by gcongr
      _ = _ := by rw [r2, hM3]; ring
  -- total
  have h0 := dual_eq P hk hsec hU
  rw [← hwad] at h0
  have e5 : (-(P.D k : ℂ) + C0 * β ^ (-(1/2) : ℂ) * (z / η + P.V 0)) * HH.p0 U =
      -(z / η * (⟪H1.toL2 (H1.J (HH.p1 U)), wa⟫ - HH.p0 U * (C0 * β ^ (-(1/2) : ℂ)))) -
      (⟪mulL P.V (H1.toL2 (H1.J (HH.p1 U))), wa⟫ - P.V 0 * HH.p0 U * (C0 * β ^ (-(1/2) : ℂ))) -
      (z ^ 2 / k ^ 2 * ipk k (xiA P hsec k : H1) (H1.J (HH.x U)) -
        z / η * ⟪H1.toL2 (H1.J (HH.x U)), mulL P.F wa⟫) := by linear_combination h0
  have h6 : ‖-(P.D k : ℂ) + C0 * β ^ (-(1/2) : ℂ) * (z / η + P.V 0)‖ * p ≤
      ((M1 + M2 + M3 + 1 + E ^ 2 + 1 / ka ^ 2) * a ^ (-(3/4):ℝ) * (1 + ‖z‖ / η)) * p := by
    rw [hp, ← norm_mul, e5, ← hp]
    have T1' : ‖-(z / η * (⟪H1.toL2 (H1.J (HH.p1 U)), wa⟫ - HH.p0 U * (C0 * β ^ (-(1/2) : ℂ))))‖ ≤
        ‖z‖ / η * (M1 * a ^ (-(3/4):ℝ) * p) := by
      rw [norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le]; gcongr
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add T1' T2)) T3).trans ?_)
    · have q0 : 0 ≤ a ^ (-(3/4):ℝ) * p := by positivity
      have q1 : 0 ≤ (1 + E ^ 2 + 1 / ka ^ 2) * (a ^ (-(3/4):ℝ) * p * (1 + ‖z‖ / η)) := by positivity
      have q2 : 0 ≤ M1 * (a ^ (-(3/4):ℝ) * p) := by positivity
      have q3 : 0 ≤ M2 * (a ^ (-(3/4):ℝ) * p * (‖z‖ / η)) := by positivity
      linarith
  exact le_of_mul_le_mul_right h6 hp0

end

end Tearing
