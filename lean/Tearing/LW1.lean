import Tearing.VA13

/-! # Very long waves, transported resistivity: lower bound of the energy -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

namespace Prof
variable (P : Prof c C)

/-- `∫₀^∞ F'² ` -/
def I2 : ℝ := ∫ x in Ioi (0:ℝ), P.F1 x ^ 2

theorem F1_int : IntegrableOn P.F1 (Ioi 0) := by
  refine ((exp_int c P.c_pos 0).1.const_mul C).mono' P.F1_cont.aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun x hx => P.F1_dec x (le_of_lt hx)

theorem F1_integral : ∫ x in Ioi (0:ℝ), P.F1 x = P.B := by
  have := integral_Ioi_of_hasDerivAt_of_tendsto P.F_cont.continuousWithinAt (fun x (hx : x ∈ Ioi (0:ℝ)) => P.hF x hx) P.F1_int P.F_tendsto
  rw [this, P.F0, sub_zero]

theorem F1_sq_le {x : ℝ} (hx : 0 ≤ x) : P.F1 x ^ 2 ≤ C ^ 2 * Real.exp (-(c * x)) := by
  have h := P.F1_dec x hx
  have h1 := P.exp_le_one hx
  have h0 := Real.exp_pos (-(c * x))
  calc _ = |P.F1 x| ^ 2 := (sq_abs _).symm
    _ ≤ (C * Real.exp (-(c * x))) ^ 2 := by gcongr
    _ = C ^ 2 * (Real.exp (-(c * x)) * Real.exp (-(c * x))) := by ring
    _ ≤ C ^ 2 * (1 * Real.exp (-(c * x))) := by gcongr
    _ = _ := by ring

theorem F1_sq_int : IntegrableOn (fun x => P.F1 x ^ 2) (Ioi 0) := by
  refine ((exp_int c P.c_pos 0).1.const_mul (C ^ 2)).mono' (P.F1_cont.pow 2).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun x hx => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact P.F1_sq_le (le_of_lt hx)

theorem I2_nonneg : 0 ≤ P.I2 := setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
theorem I2_le : P.I2 ≤ C ^ 2 / c := by
  have h := exp_int c P.c_pos 0
  calc _ ≤ ∫ x in Ioi (0:ℝ), C ^ 2 * Real.exp (-(c * x)) :=
        setIntegral_mono_on P.F1_sq_int (h.1.const_mul _) measurableSet_Ioi fun x hx => P.F1_sq_le (le_of_lt hx)
    _ = _ := by rw [integral_const_mul, h.2]; simp; ring

theorem VFF_int : IntegrableOn (fun x => P.V x * P.F x ^ 2) (Ioi 0) := by
  refine ((exp_int c P.c_pos 0).1.const_mul (C * C ^ 2)).mono' (P.V_cont.mul (P.F_cont.pow 2)).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun x hx => by
    have hx := le_of_lt (mem_Ioi.1 hx)
    have h1 := P.V_dec x hx
    have h2 := P.F_le x hx; have h3 := P.F_nonneg hx; have := P.C_pos
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (P.F x))]
    calc _ ≤ C * Real.exp (-(c * x)) * C ^ 2 := by gcongr
      _ = _ := by ring

/-- `∫ V F² = ∫ F'²` -/
theorem VFF_integral : ∫ x in Ioi (0:ℝ), P.V x * P.F x ^ 2 = P.I2 := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => P.F x * P.F1 x) (P.F1 x ^ 2 - P.V x * P.F x ^ 2) x := fun x hx => by
    convert (P.hF x hx).fun_mul (P.hF1 x hx) using 1; ring
  have := integral_Ioi_of_hasDerivAt_of_tendsto (P.F_cont.mul P.F1_cont).continuousWithinAt hd (P.F1_sq_int.sub P.VFF_int)
    (P.F_tendsto.mul P.F1_tendsto)
  rw [integral_sub P.F1_sq_int P.VFF_int] at this
  simp only [P.F0, zero_mul, mul_zero, sub_zero] at this
  unfold I2
  rw [Pi.mul_apply, P.F0] at this; linarith

theorem F1_mem : MemLp (fun x => (P.F1 x : ℂ)) 2 μp :=
  (memLp_exp2 (B2 := 0) (a2 := 1) P.F1_cont.continuousOn P.c_pos one_pos P.C_pos.le le_rfl
    fun x hx => by rw [zero_mul, add_zero]; exact P.F1_dec x hx.le).1

theorem VF_mem : MemLp (fun x => ((-(P.V x * P.F x) : ℝ) : ℂ)) 2 μp :=
  (memLp_exp2 (B2 := 0) (a2 := 1) (f := fun x => -(P.V x * P.F x)) (P.V_cont.mul P.F_cont).neg.continuousOn P.c_pos one_pos
    (show 0 ≤ C * C by have := P.C_pos; positivity) le_rfl
    fun x hx => by
      have h1 := P.V_dec x hx.le
      have h2 := P.F_le x hx.le; have h3 := P.F_nonneg hx.le; have := P.C_pos
      rw [zero_mul, add_zero, abs_neg, abs_mul, abs_of_nonneg h3]
      calc _ ≤ C * Real.exp (-(c * x)) * C := by gcongr
        _ = _ := by ring).1

/-- `F'` as an element of `H¹` -/
def F1H : H1 := H1.ofR P.F1 (fun x => -(P.V x * P.F x)) P.F1_cont.continuousOn (fun x hx => P.hF1 x hx) P.F1_mem P.VF_mem

theorem F1H_norm : ‖H1.toL2 P.F1H‖ ^ 2 = P.I2 := by
  rw [H1.norm_toL2_sq]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  change ‖H1.f P.F1H x‖ ^ 2 = P.F1 x ^ 2
  unfold F1H; rw [H1.ofR_f (le_of_lt hx), Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `∫ V F ξ̄ = ∫ F' ξ̄'` for `ξ(0)=0` -/
theorem VF_ibp (ξ : H1) (h0 : H1.f ξ 0 = 0) : Integrable (fun x => ((P.V x * P.F x : ℝ) : ℂ) * H1.f ξ x) μp ∧
    ∫ x in Ioi (0:ℝ), ((P.V x * P.F x : ℝ) : ℂ) * H1.f ξ x = ∫ x in Ioi (0:ℝ), (P.F1 x : ℂ) * H1.d ξ x := by
  have h := H1.ibp P.F1H ξ
  rw [h0, mul_zero, neg_zero] at h
  have e : ∀ᵐ x ∂μp, H1.d P.F1H x * H1.f ξ x + H1.f P.F1H x * H1.d ξ x =
      -(((P.V x * P.F x : ℝ) : ℂ) * H1.f ξ x) + (P.F1 x : ℂ) * H1.d ξ x := by
    filter_upwards [H1.ofR_d (hc := P.F1_cont.continuousOn) (hd := fun x hx => P.hF1 x hx) (hf := P.F1_mem) (hf' := P.VF_mem), ae_μp_pos] with x h1 h2
    unfold F1H; rw [h1, H1.ofR_f h2.le]; push_cast; ring
  have i1 : Integrable (fun x => ((P.V x * P.F x : ℝ) : ℂ) * H1.f ξ x) μp := by
    have := (P.VF_mem.neg).integrable_mul (H1.f_memLp ξ)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp
  have i2 : Integrable (fun x => (P.F1 x : ℂ) * H1.d ξ x) μp := P.F1_mem.integrable_mul (L2.memLp _)
  refine ⟨i1, ?_⟩
  rw [integral_congr_ae e] at h
  have h2 := integral_add i1.neg i2
  simp only [Pi.neg_apply] at h2
  rw [h2, integral_neg] at h
  linear_combination -h

end Prof

/-- weighted moments -/
theorem mom (hc : 0 < c) : ∃ J, 0 < J ∧ IntegrableOn (fun x => (1 + x) ^ 2 * Real.exp (-(c * x))) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), (1 + x) ^ 2 * Real.exp (-(c * x)) ≤ J := exp_lin hc

theorem sq_int (P : Prof c C) {m : ℝ → ℝ} (hm : BddM m) (u : H1) : wq m (H1.toL2 u) = ∫ x in Ioi (0:ℝ), m x * ‖H1.f u x‖ ^ 2 := by
  unfold wq
  refine integral_congr_ae ?_
  filter_upwards [H1.ae_eq u] with x hx; rw [hx]

theorem Qr_int (P : Prof c C) (k : ℝ) (ψ : H1) : Qr P k ψ = nk2 k ψ - wq P.V (H1.toL2 ψ) := by
  rw [Qr, sq_int P P.bddV]; rfl

/-- lower bound of the potential part -/
theorem pot_ge (hc : 0 < c) (hC : 1 ≤ C) : ∃ J, 0 < J ∧ ∀ (P : Prof c C), P.Mono → ∀ U : HH, HH.p0 U = 1 →
    -(2 * √P.I2 * ‖H1.d (HH.x U)‖) - 2 * J * (‖H1.d (HH.p1 U)‖ * ‖H1.d (HH.x U)‖) ≤ wq P.V (wL P U) - wq P.V (H1.toL2 (HH.p1 U)) := by
  obtain ⟨J, hJ, iJ, lJ⟩ := mom hc
  have hC0 : 0 < C := by linarith
  refine ⟨C ^ 2 * J, by positivity, fun P hP U hU => ?_⟩
  set ψ := H1.f (HH.p1 U)
  set ξ := H1.f (HH.x U)
  set a := ‖H1.d (HH.p1 U)‖
  set y := ‖H1.d (HH.x U)‖
  have hx0 : H1.f (HH.x U) 0 = 0 := (HH.p2 U).2
  obtain ⟨i1, e1⟩ := P.VF_ibp (HH.x U) hx0
  have hU' : H1.f (HH.p1 U) 0 = 1 := hU
  have iw := wq_int P.bddV (wL P U)
  have iψ := wq_int P.bddV (H1.toL2 (HH.p1 U))
  rw [wq, wq, ← integral_sub iw iψ]
  have key : ∀ᵐ x ∂μp, -2 * (((P.V x * P.F x : ℝ) : ℂ) * ξ x).re - 2 * C ^ 2 * (a * y) * ((1 + x) ^ 2 * Real.exp (-(c * x))) ≤
      P.V x * ‖wL P U x‖ ^ 2 - P.V x * ‖H1.toL2 (HH.p1 U) x‖ ^ 2 := by
    filter_upwards [wL_ae P U, H1.ae_eq (HH.p1 U), ae_μp_pos] with x h1 h2 hx
    rw [h1, h2]
    have hV := hP.V_nonneg x hx.le
    have hF := P.F_nonneg hx.le
    have b1 : ‖ψ x - 1‖ ≤ √x * a := by have := H1.f_sub_zero_le (HH.p1 U) hx.le; rwa [hU'] at this
    have b2 : ‖ξ x‖ ≤ √x * y := by have := H1.f_sub_zero_le (HH.x U) hx.le; rwa [hx0, sub_zero] at this
    have e2 : ‖ψ x - P.F x * ξ x‖ ^ 2 = ‖ψ x‖ ^ 2 - 2 * P.F x * (ψ x * conj (ξ x)).re + P.F x ^ 2 * ‖ξ x‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, map_mul, Complex.conj_ofReal]
      ring
    have e3 : (ψ x * conj (ξ x)).re = (ξ x).re + ((ψ x - 1) * conj (ξ x)).re := by
      rw [sub_mul, one_mul, Complex.sub_re, Complex.conj_re]; ring
    have b3 : ((ψ x - 1) * conj (ξ x)).re ≤ x * (a * y) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      calc _ ≤ (√x * a) * (√x * y) := by gcongr
        _ = (√x * √x) * (a * y) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hx.le]
    have hay : 0 ≤ a * y := by positivity
    have b4 : P.V x * P.F x * (x * (a * y)) ≤ C ^ 2 * (a * y) * ((1 + x) ^ 2 * Real.exp (-(c * x))) := by
      have v1 := P.V_dec x hx.le
      rw [abs_of_nonneg hV] at v1
      have v2 := P.F_le x hx.le
      have v3 : x ≤ (1 + x) ^ 2 := by nlinarith
      calc _ ≤ (C * Real.exp (-(c * x))) * C * ((1 + x) ^ 2 * (a * y)) := by gcongr
        _ = _ := by ring
    have hVF : 0 ≤ P.V x * P.F x := mul_nonneg hV hF
    have b5 := mul_le_mul_of_nonneg_left b3 hVF
    have b6 : 0 ≤ P.V x * (P.F x ^ 2 * ‖ξ x‖ ^ 2) := by positivity
    rw [e2, e3, Complex.re_ofReal_mul]
    nlinarith
  have i3 : Integrable (fun x => (((P.V x * P.F x : ℝ) : ℂ) * ξ x).re) μp := i1.re
  have e4 : ∫ x in Ioi (0:ℝ), (((P.V x * P.F x : ℝ) : ℂ) * ξ x).re = (∫ x in Ioi (0:ℝ), (P.F1 x : ℂ) * H1.d (HH.x U) x).re := by
    rw [← e1]; exact integral_re i1
  have b7 : (∫ x in Ioi (0:ℝ), (P.F1 x : ℂ) * H1.d (HH.x U) x).re ≤ √P.I2 * y := by
    have e5 : ∫ x in Ioi (0:ℝ), (P.F1 x : ℂ) * H1.d (HH.x U) x = ⟪H1.toL2 P.F1H, H1.d (HH.x U)⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [H1.ae_eq P.F1H, ae_μp_pos] with x h1 hx
      rw [h1]; unfold Prof.F1H; rw [H1.ofR_f hx.le, RCLike.inner_apply, Complex.conj_ofReal]; ring
    rw [e5]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [← P.F1H_norm, Real.sqrt_sq (norm_nonneg _)]
  have iL : Integrable (fun x => -2 * (((P.V x * P.F x : ℝ) : ℂ) * ξ x).re - 2 * C ^ 2 * (a * y) * ((1 + x) ^ 2 * Real.exp (-(c * x)))) μp :=
    (i3.const_mul (-2)).sub (iJ.const_mul _)
  refine le_trans ?_ (integral_mono_ae iL (iw.sub iψ) key)
  rw [integral_sub (i3.const_mul (-2)) (iJ.const_mul _), integral_const_mul, integral_const_mul, e4]
  have hay : 0 ≤ a * y := by positivity
  have := mul_le_mul_of_nonneg_left lJ (show 0 ≤ 2 * C ^ 2 * (a * y) by positivity)
  linarith

/-- lower bound of the resistive part -/
theorem res_ge (hc : 0 < c) (hC : 1 ≤ C) : ∃ J, 0 < J ∧ ∀ (P : Prof c C), P.Mono → ∀ U : HH, HH.p0 U = 1 →
    P.B / P.b - J * (‖H1.d (HH.p1 U)‖ + ‖H1.d (HH.x U)‖) ≤ wq P.r (wL P U) := by
  obtain ⟨J, hJ, iJ, lJ⟩ := mom hc
  have hC0 : 0 < C := by linarith
  refine ⟨2 * (C / c) * C * J, by positivity, fun P hP U hU => ?_⟩
  set ψ := H1.f (HH.p1 U)
  set ξ := H1.f (HH.x U)
  set a := ‖H1.d (HH.p1 U)‖
  set y := ‖H1.d (HH.x U)‖
  have hb := P.b_pos
  have hx0 : H1.f (HH.x U) 0 = 0 := (HH.p2 U).2
  have hU' : H1.f (HH.p1 U) 0 = 1 := hU
  have iw := wq_int P.bddr (wL P U)
  have e0 : ∫ x in Ioi (0:ℝ), P.r x = P.B / P.b := by
    unfold Prof.r; rw [integral_div, P.F1_integral]
  have i0 : IntegrableOn P.r (Ioi 0) := P.F1_int.div_const _
  rw [wq, ← e0]
  have key : ∀ᵐ x ∂μp, P.r x - 2 * (C / c) * C * (a + y) * ((1 + x) ^ 2 * Real.exp (-(c * x))) ≤ P.r x * ‖wL P U x‖ ^ 2 := by
    filter_upwards [wL_ae P U, ae_μp_pos] with x h1 hx
    rw [h1]
    have hr : 0 ≤ P.r x := (div_pos (hP.F1_pos x hx.le) hb).le
    have hF := P.F_nonneg hx.le
    have b1 : ‖ψ x - 1‖ ≤ √x * a := by have := H1.f_sub_zero_le (HH.p1 U) hx.le; rwa [hU'] at this
    have b2 : ‖ξ x‖ ≤ √x * y := by have := H1.f_sub_zero_le (HH.x U) hx.le; rwa [hx0, sub_zero] at this
    have b3 : ‖ψ x - P.F x * ξ x - 1‖ ≤ C * (1 + x) ^ 2 * (a + y) := by
      rw [show ψ x - P.F x * ξ x - 1 = (ψ x - 1) - P.F x * ξ x by ring]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hF]
      have hs : √x ≤ (1 + x) ^ 2 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith [pow_pos hx 3, pow_pos hx 4, pow_pos hx 2]
      calc _ ≤ √x * a + C * (√x * y) := by gcongr; exact P.F_le x hx.le
        _ ≤ C * (√x * a) + C * (√x * y) := by
          have : 0 ≤ √x * a := by positivity
          nlinarith
        _ = C * √x * (a + y) := by ring
        _ ≤ _ := by gcongr
    have b4 : 1 - 2 * (C * (1 + x) ^ 2 * (a + y)) ≤ ‖ψ x - P.F x * ξ x‖ ^ 2 := by
      have t := norm_sub_norm_le (1:ℂ) (1 - (ψ x - P.F x * ξ x))
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at t
      nlinarith [sq_nonneg (‖ψ x - P.F x * ξ x‖ - 1)]
    have b5 : P.r x ≤ C / c * Real.exp (-(c * x)) := by
      unfold Prof.r
      have := P.F1_dec x hx.le
      calc _ ≤ C * Real.exp (-(c * x)) / c := by
            gcongr
            · exact (le_abs_self _).trans this
            · exact P.b_ge
        _ = _ := by ring
    have b6 := mul_le_mul_of_nonneg_left b4 hr
    have b7 : P.r x * (C * (1 + x) ^ 2 * (a + y)) ≤ C / c * Real.exp (-(c * x)) * (C * (1 + x) ^ 2 * (a + y)) := by gcongr
    nlinarith
  have iL := (i0.sub (iJ.const_mul (2 * (C / c) * C * (a + y))))
  refine le_trans ?_ (integral_mono_ae iL iw key)
  simp only [Pi.sub_apply]
  rw [integral_sub i0 (iJ.const_mul _), integral_const_mul]
  have := mul_le_mul_of_nonneg_left lJ (show 0 ≤ 2 * (C / c) * C * (a + y) by positivity)
  linarith

theorem lw_arith {J S n q β a y : ℝ} (hJ : 0 < J) (hS : 0 ≤ S) (hn : 0 ≤ n) (hq : 0 < q) (hq1 : q ≤ 1 / (4 * J + 1)) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h0 : a ^ 2 + y ^ 2 / q ^ 2 - 2 * S * y - 2 * J * (a * y) ≤ 0)
    (h1 : a ^ 2 + n * (β - J * (a + y)) + y ^ 2 / q ^ 2 - 2 * S * y - 2 * J * (a * y) ≤ 0) :
    n * (β - J * (4 * S + 4 * S) * q) ≤ q ^ 2 * (S ^ 2 + 2 * J * (4 * S) * (4 * S) * q) := by
  have hq2 : q * (4 * J + 1) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hq1
  have hq3 : q ≤ 1 := by nlinarith
  obtain ⟨t, ht⟩ : ∃ t, t = y / q := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ey : y = t * q := by rw [ht]; field_simp
  have e2 : y ^ 2 / q ^ 2 = t ^ 2 := by rw [ht, div_pow]
  rw [e2] at h0 h1
  rw [ey] at h0 h1
  have hJq : J * q ≤ 1 / 4 := by nlinarith
  -- `a, t ≤ 4 S q`
  have h3 : 2 * J * (a * (t * q)) ≤ 1 / 4 * (a ^ 2 + t ^ 2) := by
    have : 2 * J * (a * (t * q)) = 2 * (J * q) * (a * t) := by ring
    rw [this]
    have h4 : (J * q) * (a * t) ≤ 1 / 4 * (a * t) := by gcongr
    nlinarith [sq_nonneg (a - t)]
  have h5 : 3 / 4 * (a ^ 2 + t ^ 2) ≤ 2 * S * q * t := by nlinarith
  have ht1 : t ≤ 4 * S * q := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; positivity
    · have : 3 / 4 * t ≤ 2 * S * q := by
        refine le_of_mul_le_mul_right ?_ h
        nlinarith [sq_nonneg a]
      nlinarith [mul_nonneg hS hq.le]
  have ha1 : a ≤ 4 * S * q := by
    apply le_of_sq_le_sq _ (by positivity)
    have : 2 * S * q * t ≤ 2 * S * q * (4 * S * q) := by gcongr
    nlinarith [sq_nonneg t, sq_nonneg (S * q)]
  have h6 : n * (J * (a + t * q)) ≤ n * (J * (4 * S * q + 4 * S * q)) := by
    have : t * q ≤ 4 * S * q := by
      calc t * q ≤ 4 * S * q * 1 := by gcongr
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ha1 this) hJ.le) hn
  have h7 : 2 * J * (a * (t * q)) ≤ 2 * J * (4 * S * q * (4 * S * q * q)) := by gcongr
  nlinarith [sq_nonneg (t - S * q), sq_nonneg a]

/-- states of nonpositive energy for very long waves -/
theorem lw_low (hc : 0 < c) (hC : 1 ≤ C) : ∃ K q0, 1 ≤ K ∧ 0 < q0 ∧ ∀ (P : Prof c C), P.Mono → ∀ (k η s : ℝ), 0 < k → 0 < η → 0 < s →
    k / s ≤ q0 → ∀ U : HH, HH.p0 U = 1 → EE P k η s U ≤ 0 → s / η * (P.B / P.b - K * (k / s)) ≤ (k / s) ^ 2 * (P.I2 + K * (k / s)) := by
  obtain ⟨J1, hJ1, h1⟩ := pot_ge hc hC
  obtain ⟨J2, hJ2, h2⟩ := res_ge hc hC
  set J := J1 + J2 with hJ
  have hJ0 : 0 < J := by positivity
  have hC0 : 0 < C := by linarith
  set S0 := √(C ^ 2 / c) with hS0
  set K := 1 + J * (4 * S0 + 4 * S0) + 2 * J * (4 * S0) * (4 * S0) with hK
  refine ⟨K, 1 / (4 * J + 1), ?_, by positivity, fun P hP k η s hk hη hs hq U hU hE => ?_⟩
  · have : 0 ≤ J * (4 * S0 + 4 * S0) + 2 * J * (4 * S0) * (4 * S0) := by positivity
    linarith
  have a1 := h1 P hP U hU
  have a2 := h2 P hP U hU
  set a := ‖H1.d (HH.p1 U)‖
  set y := ‖H1.d (HH.x U)‖
  have hr0 : ∀ x > 0, 0 ≤ P.r x := fun x hx => (div_pos (hP.F1_pos x (le_of_lt hx)) P.b_pos).le
  have hw := wq_nonneg hr0 (wL P U)
  have ha : 0 ≤ a := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hn : 0 ≤ s / η := by positivity
  set S := √P.I2 with hS
  have hS1 : 0 ≤ S := Real.sqrt_nonneg _
  have hSS : S ^ 2 = P.I2 := Real.sq_sqrt P.I2_nonneg
  have hSle : S ≤ S0 := Real.sqrt_le_sqrt P.I2_le
  have e1 : EE P k η s U = a ^ 2 + k ^ 2 * ‖H1.toL2 (HH.p1 U)‖ ^ 2 + s / η * wq P.r (wL P U) +
      (wq P.V (wL P U) - wq P.V (H1.toL2 (HH.p1 U))) + (y ^ 2 / (k / s) ^ 2 + s ^ 2 * ‖H1.toL2 (HH.x U)‖ ^ 2) := by
    unfold EE; rw [Qr_int]; unfold nk2; field_simp; ring
  have p1 : 0 ≤ k ^ 2 * ‖H1.toL2 (HH.p1 U)‖ ^ 2 := by positivity
  have p2 : 0 ≤ s ^ 2 * ‖H1.toL2 (HH.x U)‖ ^ 2 := by positivity
  have hay : 0 ≤ a * y := by positivity
  have g0 : a ^ 2 + y ^ 2 / (k / s) ^ 2 - 2 * S * y - 2 * J * (a * y) ≤ 0 := by
    have : 0 ≤ s / η * wq P.r (wL P U) := by positivity
    nlinarith
  have g1 : a ^ 2 + s / η * (P.B / P.b - J * (a + y)) + y ^ 2 / (k / s) ^ 2 - 2 * S * y - 2 * J * (a * y) ≤ 0 := by
    have q1 : s / η * (P.B / P.b - J * (a + y)) ≤ s / η * wq P.r (wL P U) := by
      gcongr
      refine le_trans ?_ a2
      have : J2 * (a + y) ≤ J * (a + y) := by gcongr; linarith
      linarith
    nlinarith
  have hq0 : 0 < k / s := by positivity
  have := lw_arith hJ0 hS1 hn hq0 hq ha hy g0 g1
  rw [hSS] at this
  have k1 : J * (4 * S + 4 * S) ≤ K := by
    have q1 : J * (4 * S + 4 * S) ≤ J * (4 * S0 + 4 * S0) := by gcongr
    have q2 : 0 ≤ 2 * J * (4 * S0) * (4 * S0) := by positivity
    linarith
  have k2 : 2 * J * (4 * S) * (4 * S) ≤ K := by
    have q1 : 2 * J * (4 * S) * (4 * S) ≤ 2 * J * (4 * S0) * (4 * S0) := by gcongr
    have q2 : 0 ≤ J * (4 * S0 + 4 * S0) := by positivity
    linarith
  calc _ ≤ s / η * (P.B / P.b - J * (4 * S + 4 * S) * (k / s)) := by gcongr
    _ ≤ _ := this
    _ ≤ _ := by gcongr

end

end Tearing
