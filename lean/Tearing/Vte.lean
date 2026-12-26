import Tearing.Vtd

/-! # Form residual and energy of the viscous trial pair -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C) {k : ℝ} (hk : 0 < k)

/-- the layer part of the viscous energy form -/
def Blay (k δ : ℝ) (U W : HV) : ℂ := (P.b ^ 2 * δ ^ 6 : ℂ) * ⟪HV.Lx k W, HV.Lx k U⟫ + ⟪wL P (HV.j W), wL P (HV.j U)⟫

theorem Blay_def (k δ : ℝ) (U W : HV) : Blay P k δ U W = (P.b ^ 2 * δ ^ 6 : ℂ) * ⟪HV.Lx k W, HV.Lx k U⟫ + ⟪wL P (HV.j W), wL P (HV.j U)⟫ := rfl
theorem Blay_split (k δ : ℝ) (U W : HV) : Blay P k δ U W = ((P.b ^ 2 * δ ^ 6 : ℂ) * ⟪HV.Lx k W, HV.Lx k U⟫ -
      ⟪mulL P.F (H1.toL2 (HH.x (HV.j W))), wL P (HV.j U)⟫) + ⟪H1.toL2 (HH.p1 (HV.j W)), wL P (HV.j U)⟫ := by
  have : wL P (HV.j W) = H1.toL2 (HH.p1 (HV.j W)) - mulL P.F (H1.toL2 (HH.x (HV.j W))) := rfl
  rw [Blay_def, this, inner_sub_left]; ring

set_option maxHeartbeats 2000000 in
theorem UV_res : ∃ K, 0 < K ∧ ∀ (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (W : HV) (p : L2) (A1 M : ℝ), 0 ≤ A1 → 0 ≤ M →
    (∀ x, 0 ≤ x → ‖H1.f (HH.p1 (HV.j W)) x‖ ≤ A1 * √x) →
    (∀ᵐ x ∂μp, ‖wL P (HV.j W) x‖ ≤ ‖p x‖ + M * (x * (‖H1.f (HH.p1 (HV.j W)) x‖ + P.F x * ‖H1.f (HH.x (HV.j W)) x‖))) →
    ‖Blay P k δ (UV P hk hδ hδ1) W‖ ≤ K * (1 + M) * (δ * √δ * A1 + δ ^ 4 * √δ * ‖HV.Lx k W‖ + δ * √δ * ‖p‖) := by
  obtain ⟨K1, hK1, h1⟩ := UV_kin P hk
  obtain ⟨K, hK, h⟩ := nVr_bounds P hk
  obtain ⟨Kq, hKq, dq⟩ := vq_decay
  have hc := P.c_pos; have hC := P.C_pos
  set T := 2 * Kq / c with hT
  have hT0 : 0 < T := by positivity
  refine ⟨K1 * (1 + T + T * C / k) + 2 * K * Kq, by positivity, fun δ hδ hδ1 W p A1 M hA1 hM hχ hw => ?_⟩
  set χ := HH.p1 (HV.j W) with hχd
  set ζ := HH.x (HV.j W) with hζd
  set L := ‖HV.Lx k W‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg _
  have pζ : ∀ x, 0 ≤ x → ‖H1.f ζ x‖ ≤ √x * (L / k) := fun x hx => by
    refine (H10_le_sqrt k (HH.p2 (HV.j W)) hx).trans ?_
    gcongr; exact nk_le_Lx hk W
  set a := T * (1 + M) * A1 * (δ * √δ) + T * M * C * (L / k) * (δ ^ 3 * √δ) with ha
  set b := T * δ with hb
  have hsδ := Real.sqrt_nonneg δ
  have hZ : ∀ᵐ x ∂μp, x ^ 2 * ‖H1.f ζ x‖ * |vq (x / δ)| ≤ a * gq δ x + b * (gd δ x * ‖p x‖) := by
    have eW : wL P (HV.j W) = H1.toL2 χ - mulL P.F (H1.toL2 ζ) := rfl
    filter_upwards [hw, Lp.coeFn_sub (H1.toL2 χ) (mulL P.F (H1.toL2 ζ)), mulL_ae P.bddF (H1.toL2 ζ), H1.ae_eq χ, H1.ae_eq ζ, ae_μp_pos]
      with x a1 a2 a3 a4 a5 hx
    have hF0 := P.F_nonneg hx.le
    have hF1 := P.F_ge x hx.le
    have hF2 := P.F_le_mul hx.le
    have hs := Real.sqrt_nonneg x
    have q1 : P.F x * ‖H1.f ζ x‖ ≤ ‖H1.f χ x‖ + ‖wL P (HV.j W) x‖ := by
      have e : (P.F x : ℂ) * H1.f ζ x = H1.f χ x - wL P (HV.j W) x := by
        rw [eW, a2, Pi.sub_apply, a3, a4, a5]; ring
      have := norm_sub_le (H1.f χ x) (wL P (HV.j W) x)
      rwa [← e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hF0] at this
    have q2 : P.F x * ‖H1.f ζ x‖ ≤ C * x * (√x * (L / k)) := by gcongr; exact pζ x hx.le
    have q3 : c * x ≤ (1 + x) * P.F x := by
      rcases le_total x 1 with h | h
      · rw [min_eq_left h] at hF1; nlinarith
      · rw [min_eq_right h] at hF1; nlinarith
    have q4 : P.F x * ‖H1.f ζ x‖ ≤ A1 * √x * (1 + M * x) + ‖p x‖ + M * x * (C * x * (√x * (L / k))) := by
      have r1 := hχ x hx.le
      calc _ ≤ ‖H1.f χ x‖ + (‖p x‖ + M * (x * (‖H1.f χ x‖ + P.F x * ‖H1.f ζ x‖))) := q1.trans (add_le_add_right a1 _)
        _ ≤ A1 * √x + (‖p x‖ + M * (x * (A1 * √x + C * x * (√x * (L / k))))) := by gcongr
        _ = _ := by ring
    have q5 := lay_dec dq hδ hx.le
    have hg := gd_pos hδ hx.le
    have hg1 := gd_le hδ hx.le
    have hxg := x_gd hδ hx.le
    set Y := A1 * √x * (1 + M * x) + ‖p x‖ + M * x * (C * x * (√x * (L / k))) with hY
    have hY0 : 0 ≤ Y := by positivity
    have q6 : x ^ 2 * ‖H1.f ζ x‖ ≤ x * (1 + x) / c * Y := by
      calc _ = x / c * ((c * x) * ‖H1.f ζ x‖) := by field_simp
        _ ≤ x / c * (((1 + x) * P.F x) * ‖H1.f ζ x‖) := by gcongr
        _ = x * (1 + x) / c * (P.F x * ‖H1.f ζ x‖) := by ring
        _ ≤ _ := by gcongr
    have hd : ∀ n, 1 ≤ n → δ ^ n ≤ δ := fun n hn => pow_le_of_le_one hδ.le hδ1 (by omega)
    have hd3 : δ ^ 4 ≤ δ ^ 3 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
    have hgq := gq_nonneg hδ hx.le
    have z1 : ∀ n, 1 ≤ n → n ≤ 4 → x ^ n * √x * gd δ x ^ 6 ≤ δ * √δ * gq δ x := fun n h1 h4 =>
      (lay_pow hδ hx.le h4).trans (by gcongr; exact hd n h1)
    have z2 : ∀ n, 3 ≤ n → n ≤ 4 → x ^ n * √x * gd δ x ^ 6 ≤ δ ^ 3 * √δ * gq δ x := fun n h1 h4 =>
      (lay_pow hδ hx.le h4).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ.le hδ1 h1) hsδ) hgq)
    have z3 : x * gd δ x ^ 6 ≤ δ * gd δ x := by
      calc _ = (x * gd δ x) * gd δ x ^ 5 := by ring
        _ ≤ δ * gd δ x := by gcongr; exact pow_le_of_le_one hg.le hg1 (by norm_num)
    have z4 : x ^ 2 * gd δ x ^ 6 ≤ δ * gd δ x := by
      calc _ = (x * gd δ x) ^ 2 * gd δ x ^ 4 := by ring
        _ ≤ δ ^ 2 * gd δ x := by gcongr; exact pow_le_of_le_one hg.le hg1 (by norm_num)
        _ ≤ _ := by gcongr; exact hd 2 (by norm_num)
    calc _ ≤ x * (1 + x) / c * Y * (Kq * gd δ x ^ 6) := by gcongr
      _ = Kq / c * (A1 * (x ^ 1 * √x * gd δ x ^ 6 + x ^ 2 * √x * gd δ x ^ 6 + M * (x ^ 2 * √x * gd δ x ^ 6 + x ^ 3 * √x * gd δ x ^ 6)) +
            M * C * (L / k) * (x ^ 3 * √x * gd δ x ^ 6 + x ^ 4 * √x * gd δ x ^ 6) + (x * gd δ x ^ 6 + x ^ 2 * gd δ x ^ 6) * ‖p x‖) := by
          rw [hY]; ring
      _ ≤ Kq / c * (A1 * (δ * √δ * gq δ x + δ * √δ * gq δ x + M * (δ * √δ * gq δ x + δ * √δ * gq δ x)) +
            M * C * (L / k) * (δ ^ 3 * √δ * gq δ x + δ ^ 3 * √δ * gq δ x) + (δ * gd δ x + δ * gd δ x) * ‖p x‖) := by
          have w1 := z1 1 le_rfl (by norm_num); have w2 := z1 2 (by norm_num) (by norm_num); have w3 := z1 3 (by norm_num) (by norm_num)
          have w4 := z2 3 le_rfl (by norm_num); have w5 := z2 4 (by norm_num) le_rfl
          have hKc : 0 ≤ Kq / c := by positivity
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add w1 w2)
            (mul_le_mul_of_nonneg_left (add_le_add w2 w3) hM)) hA1) (mul_le_mul_of_nonneg_left (add_le_add w4 w5) (by positivity)))
            (mul_le_mul_of_nonneg_right (add_le_add z3 z4) (norm_nonneg _))) hKc
      _ = _ := by rw [ha, hb, hT]; ring
  have t1 := h1 δ hδ hδ1 W p a b (by positivity) hZ
  have t2 : ‖⟪H1.toL2 χ, wL P (HV.j (UV P hk hδ hδ1))⟫‖ ≤ 2 * (A1 * K * Kq * √δ) * δ := by
    rw [L2.inner_eq]
    refine (lay_int hδ (p := 0) (a := A1 * K * Kq * √δ) (b := 0) le_rfl ?_).trans (by simp)
    filter_upwards [H1.ae_eq χ, UV_w P hk hδ hδ1, ae_μp_pos] with x a1 a2 hx
    rw [norm_mul, RCLike.norm_conj, a1, a2, Complex.norm_real, Real.norm_eq_abs, abs_mul, zero_mul, add_zero]
    have q5 := lay_dec dq hδ hx.le
    have q6 := (h δ hδ hδ1 x hx).2.2.2.2.2.1
    have q7 := lay_pow hδ hx.le (n := 0) (by norm_num)
    rw [pow_zero, pow_zero, one_mul, one_mul] at q7
    have hg := gd_pos hδ hx.le
    calc _ ≤ Kq * gd δ x ^ 6 * K * (A1 * √x) := by gcongr; exact hχ x hx.le
      _ = A1 * K * Kq * (√x * gd δ x ^ 6) := by ring
      _ ≤ A1 * K * Kq * (√δ * gq δ x) := by gcongr
      _ = _ := by ring
  rw [Blay_split]
  refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  have hp := norm_nonneg p
  have m1 : 1 ≤ 1 + M := by linarith
  have eaδ : a * δ ≤ T * (1 + M) * (δ * √δ * A1) + T * C / k * (1 + M) * (δ ^ 4 * √δ * L) := by
    calc a * δ = T * (1 + M) * (δ * √δ * A1) * δ + T * C / k * M * (δ ^ 4 * √δ * L) := by rw [ha]; ring
      _ ≤ T * (1 + M) * (δ * √δ * A1) * 1 + T * C / k * (1 + M) * (δ ^ 4 * √δ * L) := by gcongr; linarith
      _ = _ := by ring
  set X1 := δ * √δ * A1 with hX1
  set X2 := δ ^ 4 * √δ * L with hX2
  set X3 := δ * √δ * ‖p‖ with hX3
  have x1 : 0 ≤ X1 := by positivity
  have x2 : 0 ≤ X2 := by positivity
  have x3 : 0 ≤ X3 := by positivity
  calc _ ≤ K1 * ((1 + M) * X2 + (T * (1 + M) * X1 + T * C / k * (1 + M) * X2) + T * (1 + M) * X3) + 2 * K * Kq * ((1 + M) * X1) := by
        have e3 : b * (√δ * ‖p‖) = T * X3 := by rw [hb, hX3]; ring
        have e4 : 2 * (A1 * K * Kq * √δ) * δ = 2 * K * Kq * X1 := by rw [hX1]; ring
        rw [e3, e4]
        have i1 : X2 ≤ (1 + M) * X2 := le_mul_of_one_le_left x2 m1
        have i2 : T * X3 ≤ T * (1 + M) * X3 := by gcongr; exact le_mul_of_one_le_right hT0.le m1
        have i3 : X1 ≤ (1 + M) * X1 := le_mul_of_one_le_left x1 m1
        gcongr
    _ ≤ _ := by
        have j1 : 0 ≤ K1 * (1 + M) * (X1 + X3 + T * X2 + T * C / k * (X1 + X3)) := by positivity
        have j2 : 0 ≤ 2 * K * Kq * (1 + M) * (X2 + X3) := by positivity
        linarith

theorem int_scaled (g : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) : ∫ x in Ioi (0:ℝ), g (x / δ) = δ * ∫ x in Ioi (0:ℝ), g x := by
  have := integral_comp_mul_left_Ioi g 0 (inv_pos.2 hδ)
  rw [mul_zero, inv_inv, smul_eq_mul] at this
  rw [← this]; congr 1; funext x; rw [div_eq_inv_mul]
theorem vq_scaled {δ : ℝ} (hδ : 0 < δ) : ∫ x in Ioi (0:ℝ), vq (x / δ) = δ * Cv := by
  rw [int_scaled _ hδ, vq_integral]

set_option maxHeartbeats 1000000 in
/-- **energy** of the viscous trial pair in the layer -/
theorem UV_val : ∃ K, 0 < K ∧ ∀ (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1),
    |P.b ^ 2 * δ ^ 6 * ‖HV.Lx k (UV P hk hδ hδ1)‖ ^ 2 + ‖wL P (HV.j (UV P hk hδ hδ1))‖ ^ 2 - δ * Cv| ≤ K * δ ^ 2 := by
  obtain ⟨K1, hK1, h1⟩ := UV_kin P hk
  obtain ⟨KL', hKL', hL⟩ := UV_L P hk
  obtain ⟨K, hK, h⟩ := nVr_bounds P hk
  obtain ⟨Kq, hKq, dq⟩ := vq_decay
  obtain ⟨K2, hK2, d2⟩ := vv2_decay
  have hb0 := P.b_pos
  refine ⟨K1 * (KL' + K2 / P.b + 2 * K * K * Kq) + 2 * (K * (K + 1) * Kq), by positivity, fun δ hδ hδ1 => ?_⟩
  set Ua := UV P hk hδ hδ1 with hUa
  set wa := wL P (HV.j Ua) with hwa
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hss : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  -- size of `L ξ_a`
  obtain ⟨g, g1, r1, r2, r3⟩ := layH hδ
  have n1 : ‖HV.Lx k Ua‖ ≤ (KL' + K2 / P.b) * (√δ / δ ^ 3) := by
    have a1 := (hL δ hδ hδ1).1 g r2
    have a2 : ‖H1.toL2 (g:H1)‖ ≤ K2 * √δ := by
      have := L2_lay hδ (f := H1.toL2 (g:H1)) (e := 0) (a1 := K2) (a2 := 0) hK2.le le_rfl (by
        filter_upwards [H1.ae_eq (g:H1), ae_μp_pos] with x a hx
        rw [a, r2 x hx.le, Complex.norm_real, Real.norm_eq_abs, zero_mul, add_zero]
        refine (lay_dec d2 hδ hx.le).trans ?_
        gcongr; exact pow_le_of_le_one (gd_pos hδ hx.le).le (gd_le hδ hx.le) (by norm_num))
      simpa using this
    have a3 : ‖(1 / (P.b * δ ^ 3) : ℂ) • H1.toL2 (g:H1)‖ ≤ K2 / P.b * (√δ / δ ^ 3) := by
      rw [norm_smul, show (1 / (P.b * δ ^ 3) : ℂ) = ((1 / (P.b * δ ^ 3) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 1 / (P.b * δ ^ 3) * (K2 * √δ) := by gcongr
        _ = _ := by field_simp
    have a4 : √δ / δ ^ 2 ≤ √δ / δ ^ 3 := div_le_div_of_nonneg_left hs.le (by positivity) (pow_le_pow_of_le_one hδ.le hδ1 (by norm_num))
    have a5 := norm_sub_le (HV.Lx k Ua + (1 / (P.b * δ ^ 3) : ℂ) • H1.toL2 (g:H1)) ((1 / (P.b * δ ^ 3) : ℂ) • H1.toL2 (g:H1))
    rw [add_sub_cancel_right] at a5
    calc _ ≤ KL' * (√δ / δ ^ 3) + K2 / P.b * (√δ / δ ^ 3) := a5.trans (add_le_add (a1.trans (by gcongr)) a3)
      _ = _ := by ring
  have hx1 : HH.x (HV.j Ua) = (xiV P hδ hδ1 k : H1) := rfl
  have t1 := h1 δ hδ hδ1 Ua 0 (2 * K * K * Kq * δ) 0 le_rfl (by
    filter_upwards [ae_μp_pos] with x hx
    rw [hx1, xiV_f P hδ hδ1 hx.le, P.f_e hk hx.le, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, zero_mul, add_zero]
    obtain ⟨b0, -, -, -, -, b5, -, -⟩ := h δ hδ hδ1 x hx
    have hg := gd_pos hδ hx.le
    have hg1 := gd_le hδ hx.le
    have q := lay_pow' hδ hx.le (n := 2) (by norm_num)
    have q5 := lay_dec dq hδ hx.le
    have i1 : gd δ x / δ + 1 ≤ 2 / δ := by
      rw [div_add' _ _ _ hδ.ne', one_mul]; gcongr; linarith
    calc _ ≤ x ^ 2 * (K * (2 / δ) * K) * (Kq * gd δ x ^ 6) := by gcongr; exact b0.trans (by gcongr)
      _ = 2 * K * K * Kq / δ * (x ^ 2 * gd δ x ^ 6) := by ring
      _ ≤ 2 * K * K * Kq / δ * (δ ^ 2 * gq δ x) := by gcongr
      _ = _ := by field_simp)
  rw [← hUa, ← hwa, zero_mul, add_zero] at t1
  have t1' : K1 * (δ ^ 4 * √δ * ‖HV.Lx k Ua‖ + 2 * K * K * Kq * δ * δ) ≤ K1 * (KL' + K2 / P.b + 2 * K * K * Kq) * δ ^ 2 := by
    calc _ ≤ K1 * (δ ^ 4 * √δ * ((KL' + K2 / P.b) * (√δ / δ ^ 3)) + 2 * K * K * Kq * δ * δ) := by gcongr
      _ = K1 * ((KL' + K2 / P.b) * (√δ * √δ) * δ + 2 * K * K * Kq * δ * δ) := by field_simp
      _ = _ := by rw [hss]; ring
  -- `⟨e, w_a⟩`
  have iq : IntegrableOn (fun x => vq (x / δ)) (Ioi 0) := by
    have := vq_int.comp_div hδ.ne'
    exact this.integrableOn
  have t2 : ‖⟪H1.toL2 (P.e k), wa⟫ - (δ * Cv : ℝ)‖ ≤ 2 * (K * (K + 1) * Kq * δ) * δ := by
    have e1 : ⟪H1.toL2 (P.e k), wa⟫ - ((δ * Cv : ℝ) : ℂ) = ∫ x in Ioi (0:ℝ), ((vq (x / δ) * (P.er k x ^ 2 - 1) : ℝ) : ℂ) := by
      have i2 : IntegrableOn (fun x => (wa x * conj (H1.toL2 (P.e k) x))) (Ioi 0) := (L2.memLp wa).integrable_mul (L2.memLp (H1.toL2 (P.e k))).star
      have i3 : IntegrableOn (fun x => ((vq (x / δ) : ℝ) : ℂ)) (Ioi 0) := iq.ofReal
      rw [L2.inner_eq, ← vq_scaled hδ, ← integral_complex_ofReal, ← integral_sub i2 i3]
      apply integral_congr_ae
      filter_upwards [H1.ae_eq (P.e k), UV_w P hk hδ hδ1, ae_μp_pos] with x a1 a2 hx
      rw [a1, hwa, a2, P.f_e hk hx.le, Complex.conj_ofReal]; push_cast; ring
    rw [e1]
    refine (lay_int hδ (p := 0) (a := K * (K + 1) * Kq * δ) (b := 0) le_rfl ?_).trans (by simp)
    filter_upwards [ae_μp_pos] with x hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, zero_mul, add_zero]
    obtain ⟨-, -, -, -, -, b5, -, b7⟩ := h δ hδ hδ1 x hx
    have q := lay_pow' hδ hx.le (n := 1) (by norm_num)
    have q5 := lay_dec dq hδ hx.le
    have hg := gd_pos hδ hx.le
    have e2 : |P.er k x ^ 2 - 1| ≤ K * x * (K + 1) := by
      rw [show P.er k x ^ 2 - 1 = (P.er k x - 1) * (P.er k x + 1) by ring, abs_mul]
      gcongr
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    calc _ ≤ Kq * gd δ x ^ 6 * (K * x * (K + 1)) := by gcongr
      _ = K * (K + 1) * Kq * (x ^ 1 * gd δ x ^ 6) := by ring
      _ ≤ K * (K + 1) * Kq * (δ ^ 1 * gq δ x) := by gcongr
      _ = _ := by ring
  have e3 : ((P.b ^ 2 * δ ^ 6 * ‖HV.Lx k Ua‖ ^ 2 + ‖wa‖ ^ 2 - δ * Cv : ℝ) : ℂ) =
      ((P.b ^ 2 * δ ^ 6 : ℂ) * ⟪HV.Lx k Ua, HV.Lx k Ua⟫ - ⟪mulL P.F (H1.toL2 (HH.x (HV.j Ua))), wa⟫) + (⟪H1.toL2 (P.e k), wa⟫ - (δ * Cv : ℝ)) := by
    have : ⟪wa, wa⟫ = ⟪H1.toL2 (P.e k), wa⟫ - ⟪mulL P.F (H1.toL2 (HH.x (HV.j Ua))), wa⟫ := by
      nth_rewrite 1 [hwa]
      rw [show wL P (HV.j Ua) = H1.toL2 (P.e k) - mulL P.F (H1.toL2 (HH.x (HV.j Ua))) from rfl, inner_sub_left]
    rw [inner_self_eq_norm_sq_to_K] at this
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    simp only [Complex.coe_algebraMap] at this ⊢
    linear_combination this
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e3]
  refine (norm_add_le _ _).trans ((add_le_add (t1.trans t1') t2).trans (le_of_eq (by ring)))

end

end Tearing
