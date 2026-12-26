import Tearing.Vtc

/-! # Residual and energy of the viscous trial pair -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `(1+x/δ)^{-3/2}` -/
def gq (δ x : ℝ) : ℝ := gd δ x * √(gd δ x)
theorem gq_nonneg {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) : 0 ≤ gq δ x := mul_nonneg (gd_pos hδ hx).le (Real.sqrt_nonneg _)

theorem gq_int {δ : ℝ} (hδ : 0 < δ) : IntegrableOn (gq δ) (Ioi 0) ∧ ∫ x in Ioi (0:ℝ), gq δ x = 2 * δ := by
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt (fun x => -(2 * δ) * √(gd δ x)) (gq δ x) x := fun x hx => by
    have hx : 0 ≤ x := hx
    have h0 : (1 + x / δ) ≠ 0 := by positivity
    have hg := gd_pos hδ hx
    have h1 : HasDerivAt (gd δ) (-(gd δ x ^ 2 / δ)) x := by
      have h1 := ((((hasDerivAt_id' x).div_const δ).const_add 1).fun_inv h0)
      refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [gd])
      unfold gd; field_simp
    refine ((h1.sqrt hg.ne').const_mul (-(2 * δ))).congr_deriv ?_
    have h2 := Real.mul_self_sqrt hg.le
    have h3 : 0 < √(gd δ x) := Real.sqrt_pos.2 hg
    unfold gq
    field_simp
    rw [sq]; exact h2.symm
  have ht : Tendsto (fun x => -(2 * δ) * √(gd δ x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 + x / δ) atTop atTop := tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hδ)
    have h2 : Tendsto (gd δ) atTop (𝓝 0) := h1.inv_tendsto_atTop.congr fun x => by simp [gd]
    have := (h2.sqrt).const_mul (-(2 * δ))
    simpa using this
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun x hx => gq_nonneg hδ (le_of_lt hx)) ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x hx => gq_nonneg hδ (le_of_lt hx)) ht]
  simp [gd]

/-- integrals over the layer -/
theorem lay_int {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℂ} {p : L2} {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂μp, ‖f x‖ ≤ a * gq δ x + b * (gd δ x * ‖p x‖)) : ‖∫ x in Ioi (0:ℝ), f x‖ ≤ 2 * a * δ + b * (√δ * ‖p‖) := by
  have i1 := (gq_int hδ).1.const_mul a
  have m1 : MemLp (fun x => (gd δ x)) 2 μp := by
    have := (gd_memLp hδ).norm
    exact (memLp_congr_ae (by filter_upwards [ae_μp_pos] with x hx; rw [Complex.norm_real, Real.norm_of_nonneg (gd_pos hδ hx.le).le])).1 this
  have m2 : MemLp (fun x => ‖p x‖) 2 μp := (L2.memLp p).norm
  have i2 : IntegrableOn (fun x => gd δ x * ‖p x‖) (Ioi 0) := m1.integrable_mul m2
  have hcs : ∫ x in Ioi (0:ℝ), gd δ x * ‖p x‖ ≤ √δ * ‖p‖ := by
    let P2 : L2 := (m2.ofReal (K := ℂ)).toLp _
    have e2 : (P2 : ℝ → ℂ) =ᵐ[μp] fun x => ((‖p x‖ : ℝ) : ℂ) := (m2.ofReal (K := ℂ)).coeFn_toLp
    have h1 : ⟪gdL hδ, P2⟫ = ((∫ x in Ioi (0:ℝ), gd δ x * ‖p x‖ : ℝ) : ℂ) := by
      rw [L2.inner_eq, ← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [gdL_ae hδ, e2] with x a b
      rw [a, b, Complex.conj_ofReal]; push_cast; ring
    have h2 : ‖P2‖ ≤ 1 * ‖p‖ := L2.norm_le_of_ae zero_le_one (by
      filter_upwards [e2] with x a; rw [a, Complex.norm_real, norm_norm, one_mul])
    calc _ ≤ ‖((∫ x in Ioi (0:ℝ), gd δ x * ‖p x‖ : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
      _ ≤ ‖gdL hδ‖ * ‖P2‖ := by rw [← h1]; exact norm_inner_le_norm _ _
      _ ≤ √δ * ‖p‖ := by rw [gdL_norm]; gcongr; linarith
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (i1.add (i2.const_mul b)) h).trans ?_
  have := integral_add i1 (i2.const_mul b)
  simp only [Pi.add_apply] at this ⊢
  rw [this, integral_const_mul, integral_const_mul, (gq_int hδ).2]
  have := mul_le_mul_of_nonneg_left hcs hb
  linarith

/-- powers of `x` are worth powers of `δ` in the layer -/
theorem lay_pow {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) {n : ℕ} (hn : n ≤ 4) : x ^ n * √x * gd δ x ^ 6 ≤ δ ^ n * √δ * gq δ x := by
  have hg := gd_pos hδ hx
  have hg1 := gd_le hδ hx
  have hxg := x_gd hδ hx
  have h2 := Real.mul_self_sqrt hg.le
  have h3 : √x * √(gd δ x) ≤ √δ := by rw [← Real.sqrt_mul hx]; exact Real.sqrt_le_sqrt hxg
  have h4 : gd δ x ^ (5 - n) ≤ gd δ x := pow_le_of_le_one hg.le hg1 (by omega)
  have e : gd δ x ^ 6 = gd δ x ^ n * gd δ x ^ (5 - n) * (√(gd δ x) * √(gd δ x)) := by
    rw [h2, ← pow_add, ← pow_succ]; congr 1; omega
  calc _ = (x * gd δ x) ^ n * (√x * √(gd δ x)) * (gd δ x ^ (5 - n) * √(gd δ x)) := by rw [e, mul_pow]; ring
    _ ≤ δ ^ n * √δ * (gd δ x * √(gd δ x)) := by gcongr
theorem lay_pow' {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) {n : ℕ} (hn : n ≤ 4) : x ^ n * gd δ x ^ 6 ≤ δ ^ n * gq δ x := by
  have hg := gd_pos hδ hx
  have hg1 := gd_le hδ hx
  have hxg := x_gd hδ hx
  have h3 : gd δ x ≤ √(gd δ x) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h4 : gd δ x ^ (5 - n) ≤ gd δ x := pow_le_of_le_one hg.le hg1 (by omega)
  have e : gd δ x ^ 6 = gd δ x ^ n * (gd δ x ^ (5 - n) * gd δ x) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  calc _ = (x * gd δ x) ^ n * (gd δ x ^ (5 - n) * gd δ x) := by rw [e, mul_pow]; ring
    _ ≤ δ ^ n * (gd δ x * √(gd δ x)) := by gcongr

theorem nk_le_Lx {k : ℝ} (hk : 0 < k) (W : HV) : nk k (HH.x (HV.j W)) ≤ ‖HV.Lx k W‖ / k := by
  have h1 := HV.ipk_Lx k (HH.p2 (HV.j W)) W
  rw [← HH.x_eq, ipk_self] at h1
  set n := nk k (HH.x (HV.j W)) with hn
  have hn0 : 0 ≤ n := nk_nonneg _ _
  have hsq : n ^ 2 = nk2 k (HH.x (HV.j W)) := by rw [hn, nk, Real.sq_sqrt (nk2_nonneg _ _)]
  have h2 : n ^ 2 ≤ ‖HV.Lx k W‖ * ‖H1.toL2 (HH.x (HV.j W))‖ := by
    rw [hsq]
    calc _ = ‖((nk2 k (HH.x (HV.j W)) : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (nk2_nonneg _ _)]
      _ ≤ _ := by rw [h1]; exact norm_inner_le_norm _ _
  have h3 : k * ‖H1.toL2 (HH.x (HV.j W))‖ ≤ n := by
    rw [hn, nk]; apply Real.le_sqrt_of_sq_le; unfold nk2; nlinarith [sq_nonneg ‖H1.d (HH.x (HV.j W))‖]
  rw [le_div_iff₀ hk]
  rcases hn0.eq_or_lt with h | h
  · rw [← h]; simp
  · refine le_of_mul_le_mul_right ?_ h
    calc n * k * n = k * n ^ 2 := by ring
      _ ≤ k * (‖HV.Lx k W‖ * ‖H1.toL2 (HH.x (HV.j W))‖) := by gcongr
      _ = ‖HV.Lx k W‖ * (k * ‖H1.toL2 (HH.x (HV.j W))‖) := by ring
      _ ≤ _ := by gcongr

variable {c C : ℝ} (P : Prof c C) {k : ℝ} (hk : 0 < k)

set_option maxHeartbeats 1000000 in
/-- **kinetic residual** of the viscous trial pair -/
theorem UV_kin : ∃ K, 0 < K ∧ ∀ (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (W : HV) (p : L2) (a b : ℝ), 0 ≤ b →
    (∀ᵐ x ∂μp, x ^ 2 * ‖H1.f (HH.x (HV.j W)) x‖ * |vq (x / δ)| ≤ a * gq δ x + b * (gd δ x * ‖p x‖)) →
    ‖(P.b ^ 2 * δ ^ 6 : ℂ) * ⟪HV.Lx k W, HV.Lx k (UV P hk hδ hδ1)⟫ -
      ⟪mulL P.F (H1.toL2 (HH.x (HV.j W))), wL P (HV.j (UV P hk hδ hδ1))⟫‖ ≤
        K * (δ ^ 4 * √δ * ‖HV.Lx k W‖ + a * δ + b * (√δ * ‖p‖)) := by
  obtain ⟨K1, hK1, h1⟩ := UV_L P hk
  obtain ⟨K, hK, h⟩ := nVr_bounds P hk
  obtain ⟨K2, hK2, d2⟩ := vv2_decay
  have hb0 := P.b_pos
  refine ⟨P.b ^ 2 * K1 + P.b * k * (2 * K2) + 2 * K, by positivity, fun δ hδ hδ1 W p a b hb hZ => ?_⟩
  obtain ⟨g, g1, r1, r2, r3⟩ := layH hδ
  set ζ := HH.x (HV.j W) with hζ
  set Ua := UV P hk hδ hδ1 with hUa
  set rr := HV.Lx k Ua + (1 / (P.b * δ ^ 3) : ℂ) • H1.toL2 (g : H1) with hrr
  have hrn := (h1 δ hδ hδ1).1 g r2
  rw [← hUa, ← hrr] at hrn
  have hbc : (P.b : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hibp := H1.ibp_inner g1 ζ
  rw [show H1.f ζ 0 = 0 from HH.x_mem _, map_zero, zero_mul, neg_zero, r1] at hibp
  have hip := HV.ipk_Lx k g W
  rw [← hζ, ipk] at hip
  -- decomposition
  have e1 : (P.b ^ 2 * δ ^ 6 : ℂ) * ⟪HV.Lx k W, HV.Lx k Ua⟫ - ⟪mulL P.F (H1.toL2 ζ), wL P (HV.j Ua)⟫ =
      (P.b ^ 2 * δ ^ 6 : ℂ) * ⟪HV.Lx k W, rr⟫ - (P.b * δ ^ 3 * k ^ 2 : ℂ) * ⟪H1.toL2 ζ, H1.toL2 (g : H1)⟫ +
        ((P.b * δ ^ 3 : ℂ) * ⟪H1.toL2 ζ, H1.d g1⟫ - ⟪mulL P.F (H1.toL2 ζ), wL P (HV.j Ua)⟫) := by
    rw [hrr, inner_add_right, inner_smul_right, ← hip]
    field_simp
    linear_combination (-(P.b * δ ^ 3) : ℂ) * hibp
  have t1 : ‖(P.b ^ 2 * δ ^ 6 : ℂ) * ⟪HV.Lx k W, rr⟫‖ ≤ P.b ^ 2 * K1 * (δ ^ 4 * √δ * ‖HV.Lx k W‖) := by
    rw [norm_mul]
    have e : ‖(P.b ^ 2 * δ ^ 6 : ℂ)‖ = P.b ^ 2 * δ ^ 6 := by
      rw [show (P.b ^ 2 * δ ^ 6 : ℂ) = ((P.b ^ 2 * δ ^ 6 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e]
    calc _ ≤ P.b ^ 2 * δ ^ 6 * (‖HV.Lx k W‖ * (K1 * (√δ / δ ^ 2))) := by
          gcongr; exact (norm_inner_le_norm _ _).trans (by gcongr)
      _ = _ := by field_simp
  have pζ : ∀ x, 0 ≤ x → ‖H1.f ζ x‖ ≤ √x * (‖HV.Lx k W‖ / k) := fun x hx => by
    refine (H10_le_sqrt k (HH.p2 (HV.j W)) hx).trans ?_
    gcongr; exact nk_le_Lx hk W
  have t2 : ‖(P.b * δ ^ 3 * k ^ 2 : ℂ) * ⟪H1.toL2 ζ, H1.toL2 (g : H1)⟫‖ ≤ P.b * k * (2 * K2) * (δ ^ 4 * √δ * ‖HV.Lx k W‖) := by
    rw [norm_mul]
    have e : ‖(P.b * δ ^ 3 * k ^ 2 : ℂ)‖ = P.b * δ ^ 3 * k ^ 2 := by
      rw [show (P.b * δ ^ 3 * k ^ 2 : ℂ) = ((P.b * δ ^ 3 * k ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e]
    have := lay_int hδ (f := fun x => H1.toL2 (g:H1) x * conj (H1.toL2 ζ x)) (p := 0) (a := K2 * √δ * (‖HV.Lx k W‖ / k)) (b := 0) le_rfl (by
      filter_upwards [H1.ae_eq (g:H1), H1.ae_eq ζ, ae_μp_pos] with x a1 a2 hx
      rw [a1, a2, norm_mul, RCLike.norm_conj, r2 x hx.le, Complex.norm_real, Real.norm_eq_abs, zero_mul, add_zero]
      have hg := gd_pos hδ hx.le
      have hg1 := gd_le hδ hx.le
      have q1 : √x * √(gd δ x) ≤ √δ := by rw [← Real.sqrt_mul hx.le]; exact Real.sqrt_le_sqrt (x_gd hδ hx.le)
      have q2 := Real.mul_self_sqrt hg.le
      calc _ ≤ K2 * gd δ x ^ 3 * (√x * (‖HV.Lx k W‖ / k)) := by gcongr; exacts [lay_dec d2 hδ hx.le, pζ x hx.le]
        _ = K2 * (√x * √(gd δ x)) * (‖HV.Lx k W‖ / k) * (gd δ x * √(gd δ x)) * gd δ x := by
            rw [pow_succ, sq]; nth_rewrite 1 [← q2]; ring
        _ ≤ K2 * √δ * (‖HV.Lx k W‖ / k) * (gd δ x * √(gd δ x)) * 1 := by gcongr
        _ = _ := by rw [mul_one]; rfl)
    rw [← L2.inner_eq] at this
    calc _ ≤ P.b * δ ^ 3 * k ^ 2 * (2 * (K2 * √δ * (‖HV.Lx k W‖ / k)) * δ + 0 * (√δ * ‖(0:L2)‖)) := by gcongr
      _ = _ := by field_simp; ring
  have t3 : ‖(P.b * δ ^ 3 : ℂ) * ⟪H1.toL2 ζ, H1.d g1⟫ - ⟪mulL P.F (H1.toL2 ζ), wL P (HV.j Ua)⟫‖ ≤ 2 * K * (a * δ + b * (√δ * ‖p‖)) := by
    have e : (P.b * δ ^ 3 : ℂ) * ⟪H1.toL2 ζ, H1.d g1⟫ - ⟪mulL P.F (H1.toL2 ζ), wL P (HV.j Ua)⟫ =
        ⟪H1.toL2 ζ, (P.b * δ ^ 3 : ℂ) • H1.d g1 - mulL P.F (wL P (HV.j Ua))⟫ := by
      rw [inner_sub_right, inner_smul_right, mulL_symm P.bddF]
    rw [e, L2.inner_eq]
    refine (lay_int hδ (p := p) (a := K * a) (b := K * b) (by positivity) ?_).trans ?_
    · filter_upwards [hZ, H1.ae_eq ζ, Lp.coeFn_sub ((P.b * δ ^ 3 : ℂ) • H1.d g1) (mulL P.F (wL P (HV.j Ua))),
        Lp.coeFn_smul (P.b * δ ^ 3 : ℂ) (H1.d g1), r3, mulL_ae P.bddF (wL P (HV.j Ua)), UV_w P hk hδ hδ1, ae_μp_pos] with x b1 b2 b3 b4 b5 b6 b7 hx
      rw [norm_mul, RCLike.norm_conj, b2, b3, Pi.sub_apply, b4, Pi.smul_apply, b5, b6, b7, smul_eq_mul]
      have e2 : (P.b * δ ^ 3 : ℂ) * ((x / δ * vq (x / δ) / δ ^ 2 : ℝ) : ℂ) - P.F x * ((vq (x / δ) * P.er k x : ℝ) : ℂ) =
          ((-(P.F x * P.er k x - P.b * x) * vq (x / δ) : ℝ) : ℂ) := by push_cast; field_simp; ring
      rw [e2, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
      have := (h δ hδ hδ1 x hx).2.2.2.2.1
      calc _ ≤ K * x ^ 2 * |vq (x / δ)| * ‖H1.f ζ x‖ := by gcongr
        _ = K * (x ^ 2 * ‖H1.f ζ x‖ * |vq (x / δ)|) := by ring
        _ ≤ K * (a * gq δ x + b * (gd δ x * ‖p x‖)) := by gcongr
        _ = _ := by ring
    · have : 0 ≤ K * b * (√δ * ‖p‖) := by positivity
      linarith
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  have q1 : 0 ≤ δ ^ 4 * √δ * ‖HV.Lx k W‖ := by positivity
  have q2 : 0 ≤ a * δ + b * (√δ * ‖p‖) := by
    have := (norm_nonneg _).trans t3
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have q3 := mul_nonneg (show 0 ≤ P.b ^ 2 * K1 + P.b * k * (2 * K2) by positivity) q2
  have q4 := mul_nonneg (show 0 ≤ 2 * K by positivity) q1
  linarith

end

end Tearing
