import Tearing.Trial

/-! # Uniform coercivity of `Q` (Lemma 4.1) through pointwise bounds -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C)

/-- `v/F` changes by at most `(∫ F⁻²)^{1/2} Q(v)^{1/2}`. -/
theorem quot_diff {k : ℝ} (v : H10) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {B : ℝ} (hB : 0 ≤ B)
    (hBd : ∫ t in x..y, (P.F t ^ 2)⁻¹ ≤ B ^ 2) :
    ‖H1.f (v:H1) y / P.F y - H1.f (v:H1) x / P.F x‖ ≤ B * √(Qr P k v) := by
  have hy : 0 < y := hx.trans_le hxy
  have hFc : ContinuousOn (fun t => (P.F t)⁻¹) (Icc x y) := fun t ht =>
    (P.F_cont.continuousAt.inv₀ (P.F_pos (hx.trans_le ht.1)).ne').continuousWithinAt
  have hgc : ContinuousOn P.g (Icc x y) := fun t ht =>
    (P.g_hasDerivAt (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  have hd' : ∀ t ∈ Icc x y, HasDerivAt (fun t => (P.F t)⁻¹) (-(P.F1 t) / P.F t ^ 2) t := fun t ht =>
    (P.hF t (hx.trans_le ht.1)).fun_inv (P.F_pos (hx.trans_le ht.1)).ne'
  have hc1 : ContinuousOn (fun t => -(P.F1 t) / P.F t ^ 2) (Icc x y) := fun t ht =>
    ((P.F1_cont.continuousAt.neg).div (P.F_cont.continuousAt.pow 2)
      (pow_ne_zero 2 (P.F_pos (hx.trans_le ht.1)).ne')).continuousWithinAt
  have hv := L2.intInt (H1.d (v:H1)) hx.le hy.le
  have key := ftc_mul (U := fun t => (((P.F t)⁻¹ : ℝ) : ℂ)) (V := H1.f (v:H1))
    (u := fun t => ((-(P.F1 t) / P.F t ^ 2 : ℝ) : ℂ)) (v := H1.d (v:H1)) hxy
    (fun z hz => by
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hd' t ⟨by rw [uIcc_of_le hz.1] at ht; exact ht.1,
          by rw [uIcc_of_le hz.1] at ht; exact ht.2.trans hz.2⟩)
        ((hc1.mono (by rw [uIcc_of_le hz.1]; exact Icc_subset_Icc_right hz.2)).intervalIntegrable)]
      push_cast; ring)
    (fun z hz => by rw [← H1.f_sub_eq _ hx.le (hx.le.trans hz.1)]; ring)
    (Complex.continuous_ofReal.comp_continuousOn (by rw [uIcc_of_le hxy]; exact hc1)).intervalIntegrable
    hv
  obtain ⟨iG, eG⟩ := ground_state P k v
  set G : ℝ → ℂ := fun t => H1.d (v:H1) t - P.g t * H1.f (v:H1) t with hG
  have e1 : H1.f (v:H1) y / P.F y - H1.f (v:H1) x / P.F x = ∫ t in x..y, (((P.F t)⁻¹ : ℝ) : ℂ) * G t := by
    have : H1.f (v:H1) y / P.F y - H1.f (v:H1) x / P.F x = (((P.F y)⁻¹ : ℝ) : ℂ) * H1.f (v:H1) y -
      (((P.F x)⁻¹ : ℝ) : ℂ) * H1.f (v:H1) x := by push_cast; ring
    rw [this, key]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hxy] at ht
    have hF : (P.F t : ℂ) ≠ 0 := by exact_mod_cast (P.F_pos (hx.trans_le ht.1)).ne'
    simp only [hG, Prof.g]; push_cast; field_simp; ring
  have hQ : ∫ t in Ioi (0:ℝ), ‖G t‖ ^ 2 ≤ Qr P k v := by
    rw [eG]; have := mul_nonneg (sq_nonneg k) (sq_nonneg ‖H1.toL2 (v:H1)‖); linarith
  have hGm : MemLp G 2 (volume.restrict (Ioc x y)) := by
    have m1 : MemLp (H1.d (v:H1) : ℝ → ℂ) 2 (volume.restrict (Ioc x y)) := memLp_Ioc (L2.memLp _) hx.le
    have hc2 : ContinuousOn (fun t => (P.g t : ℂ) * H1.f (v:H1) t) (Icc x y) :=
      (Complex.continuous_ofReal.comp_continuousOn hgc).mul (H1.f_continuous _).continuousOn
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
    exact m1.sub (MemLp.of_bound ((hc2.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) K
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
        hK t (Ioc_subset_Icc_self ht))))
  have hFm : MemLp (fun t => (P.F t)⁻¹) 2 (volume.restrict (Ioc x y)) := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
    exact MemLp.of_bound ((hFc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) K
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
        hK t (Ioc_subset_Icc_self ht)))
  rw [e1, intervalIntegral.integral_of_le hxy]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioc x y))
      (p := 2) (q := 2) (by constructor <;> norm_num) (f := fun t => (P.F t)⁻¹) (g := fun t => ‖G t‖)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
        (inv_pos.2 (P.F_pos (hx.trans ht.1))).le)) (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa using hFm) (by simpa using hGm.norm)
  have e3 : ∫ t in Ioc x y, ‖(((P.F t)⁻¹ : ℝ) : ℂ) * G t‖ = ∫ t in Ioc x y, (P.F t)⁻¹ * ‖G t‖ := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (P.F_pos (hx.trans ht.1))).le]
  rw [e3]
  refine h2.trans ?_
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  have h4 : √(∫ t in Ioc x y, (P.F t)⁻¹ ^ 2) ≤ B := by
    rw [Real.sqrt_le_left hB, ← intervalIntegral.integral_of_le hxy]
    simpa only [inv_pow] using hBd
  have h5 : √(∫ t in Ioc x y, ‖G t‖ ^ 2) ≤ √(Qr P k v) := by
    apply Real.sqrt_le_sqrt
    refine le_trans ?_ hQ
    exact setIntegral_mono_set iG (Eventually.of_forall fun _ => sq_nonneg _) (sub_ae (Ioc_sub' hx.le))
  exact mul_le_mul h4 h5 (Real.sqrt_nonneg _) hB

/-- constant in the pointwise bound -/
def Kp (c C : ℝ) : ℝ := 10 * C / c ^ 2

theorem Fint1 {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) : ∫ t in x..1, (P.F t ^ 2)⁻¹ ≤ (1 / (c * √x)) ^ 2 := by
  have hc := P.c_pos
  have hcont : ContinuousOn (fun t => (P.F t ^ 2)⁻¹) (Icc x 1) := fun t ht =>
    ((P.F_cont.continuousAt.pow 2).inv₀ (pow_ne_zero 2 (P.F_pos (hx.trans_le ht.1)).ne')).continuousWithinAt
  have hcont2 : ContinuousOn (fun t : ℝ => (1 / c ^ 2) * (t ^ 2)⁻¹) (Icc x 1) := fun t ht =>
    (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hx.trans_le ht.1).ne'))).continuousWithinAt
  have h2 : ∫ t in x..1, (P.F t ^ 2)⁻¹ ≤ ∫ t in x..1, (1 / c ^ 2) * (t ^ 2)⁻¹ := by
    apply intervalIntegral.integral_mono_on h1
    · exact (by rw [uIcc_of_le h1]; exact hcont : ContinuousOn _ (uIcc x 1)).intervalIntegrable
    · exact (by rw [uIcc_of_le h1]; exact hcont2 : ContinuousOn _ (uIcc x 1)).intervalIntegrable
    · intro t ht
      have ht0 := hx.trans_le ht.1
      have := P.F_ge t ht0.le
      rw [min_eq_left ht.2] at this
      rw [one_div, ← mul_inv, ← mul_pow]
      gcongr
  refine h2.trans ?_
  have h3 : ∫ t in x..1, (1 / c ^ 2) * (t ^ 2)⁻¹ = (1 / c ^ 2) * (1 / x - 1) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := 1) (f := fun t : ℝ => -t⁻¹)
      (f' := fun t => (t ^ 2)⁻¹) (fun t ht => by
        rw [uIcc_of_le h1] at ht
        exact ((hasDerivAt_inv (hx.trans_le ht.1).ne').fun_neg).congr_deriv (by ring))
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le h1]
        exact fun t ht => ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hx.trans_le ht.1).ne')).continuousWithinAt)
    rw [this]; ring
  rw [h3, div_pow, mul_pow, Real.sq_sqrt hx.le, one_pow, one_div, one_div, one_div, mul_inv]
  gcongr
  have : 0 ≤ x⁻¹ := (inv_pos.2 hx).le
  linarith

theorem Fint2 {y : ℝ} (hy : 1 ≤ y) : ∫ t in (1:ℝ)..y, (P.F t ^ 2)⁻¹ ≤ (√(y - 1) / c) ^ 2 := by
  have hc := P.c_pos
  have hcont : ContinuousOn (fun t => (P.F t ^ 2)⁻¹) (Icc 1 y) := fun t ht =>
    ((P.F_cont.continuousAt.pow 2).inv₀ (pow_ne_zero 2 (P.F_pos (one_pos.trans_le ht.1)).ne')).continuousWithinAt
  have h2 : ∫ t in (1:ℝ)..y, (P.F t ^ 2)⁻¹ ≤ ∫ t in (1:ℝ)..y, (c ^ 2)⁻¹ := by
    apply intervalIntegral.integral_mono_on hy
    · exact (by rw [uIcc_of_le hy]; exact hcont : ContinuousOn _ (uIcc 1 y)).intervalIntegrable
    · simp
    · intro t ht
      have := P.F_ge t (zero_le_one.trans ht.1)
      rw [min_eq_right ht.1, mul_one] at this
      gcongr
  refine h2.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul, div_pow, Real.sq_sqrt (by linarith)]; ring

/-- pointwise bound when also `v(1)` is controlled -/
theorem H10_pointwise1 {k : ℝ} (v : H10) {x : ℝ} (hx : 0 ≤ x) :
    ‖H1.f (v:H1) x‖ ≤ Kp c C * (√x * √(Qr P k v) + min x 1 * ‖H1.f (v:H1) 1‖) := by
  have hc := P.c_pos; have hC := P.C_ge; have hc1 := P.c_le
  have hKp : 0 < Kp c C := by unfold Kp; positivity
  have hq := Real.sqrt_nonneg (Qr P k v)
  have hv1 := norm_nonneg (H1.f (v:H1) 1)
  have hF1 : c ≤ P.F 1 := by have := P.F_ge 1 zero_le_one; simpa using this
  have hF1p : 0 < P.F 1 := by linarith
  have hu1 : ‖H1.f (v:H1) 1 / P.F 1‖ ≤ ‖H1.f (v:H1) 1‖ / c := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hF1p.le]; gcongr
  have hc2 : c ^ 2 ≤ c := by nlinarith
  have hk1 : C / c ≤ Kp c C := by
    unfold Kp; rw [div_le_div_iff₀ hc (by positivity)]
    calc C * c ^ 2 ≤ C * c := by gcongr
      _ ≤ 10 * C * c := by nlinarith [mul_pos (by linarith : 0 < C) hc]
  rcases hx.eq_or_lt with h | h
  · rw [← h, show H1.f (v:H1) 0 = 0 from v.2]; simp
  have hF := P.F_pos h
  have hFn : ‖(P.F x : ℂ)‖ = P.F x := by rw [Complex.norm_real, Real.norm_of_nonneg hF.le]
  have hFc : (P.F x : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
  have e0 : ‖H1.f (v:H1) x‖ = P.F x * ‖H1.f (v:H1) x / P.F x‖ := by
    rw [norm_div, hFn]; field_simp
  rcases le_total x 1 with h1 | h1
  · have hsx : 0 < √x := Real.sqrt_pos.2 h
    have h2 := quot_diff P (k := k) v h h1 (B := 1 / (c * √x)) (by positivity) (Fint1 P h h1)
    have h3 : ‖H1.f (v:H1) x / P.F x‖ ≤ ‖H1.f (v:H1) 1‖ / c + 1 / (c * √x) * √(Qr P k v) := by
      have := norm_sub_norm_le (H1.f (v:H1) x / P.F x) (H1.f (v:H1) 1 / P.F 1)
      rw [norm_sub_rev] at this
      linarith
    rw [e0, min_eq_left h1]
    have hss : x / √x = √x := Real.div_sqrt
    calc _ ≤ C * x * (‖H1.f (v:H1) 1‖ / c + 1 / (c * √x) * √(Qr P k v)) := by
          gcongr; exact P.F_le_mul hx
      _ = C / c * (x / √x * √(Qr P k v) + x * ‖H1.f (v:H1) 1‖) := by field_simp; ring
      _ = C / c * (√x * √(Qr P k v) + x * ‖H1.f (v:H1) 1‖) := by rw [hss]
      _ ≤ _ := by gcongr
  · have h2 := quot_diff P (k := k) v one_pos h1 (B := √(x - 1) / c) (by positivity) (Fint2 P h1)
    have h3 : ‖H1.f (v:H1) x / P.F x‖ ≤ ‖H1.f (v:H1) 1‖ / c + √x / c * √(Qr P k v) := by
      have h4 := norm_sub_norm_le (H1.f (v:H1) x / P.F x) (H1.f (v:H1) 1 / P.F 1)
      have h5 : √(x - 1) / c * √(Qr P k v) ≤ √x / c * √(Qr P k v) := by
        gcongr; linarith
      linarith
    rw [e0, min_eq_right h1]
    calc _ ≤ C * (‖H1.f (v:H1) 1‖ / c + √x / c * √(Qr P k v)) := by
          gcongr; exact P.F_le x hx
      _ = C / c * (√x * √(Qr P k v) + 1 * ‖H1.f (v:H1) 1‖) := by ring
      _ ≤ _ := by gcongr

/-- `|v(1)| ≤ K k^{-1/2} Q(v)^{1/2}` for `v(0) = 0` -/
theorem H10_at_one {k kb : ℝ} (hk : 0 < k) (hkb : k ≤ kb) (v : H10) :
    ‖H1.f (v:H1) 1‖ ≤ 4 * C / c ^ 1 * (√k)⁻¹ * √(Qr P k v) := by
  have hc := P.c_pos; have hC := P.C_ge
  have hq := Real.sqrt_nonneg (Qr P k v)
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hF1 : c ≤ P.F 1 := by have := P.F_ge 1 zero_le_one; simpa using this
  have hF1p : 0 < P.F 1 := by linarith
  have hQ0 : 0 ≤ Qr P k v := le_trans (by positivity) (Qr_ge P k v)
  set q := √(Qr P k v) with hqd
  set u1 := ‖H1.f (v:H1) 1 / P.F 1‖ with hu1
  -- it suffices to bound `u(1)`
  have hred : u1 ≤ 4 / c * (√k)⁻¹ * q → ‖H1.f (v:H1) 1‖ ≤ 4 * C / c ^ 1 * (√k)⁻¹ * q := by
    intro h
    have : ‖H1.f (v:H1) 1‖ = P.F 1 * u1 := by
      rw [hu1, norm_div, Complex.norm_real, Real.norm_of_nonneg hF1p.le]; field_simp
    rw [this]
    calc _ ≤ C * (4 / c * (√k)⁻¹ * q) := by gcongr; exact P.F_le 1 zero_le_one
      _ = _ := by ring
  apply hred
  by_contra hcon
  push Not at hcon
  have hu1p : 0 < u1 := lt_of_le_of_lt (by positivity) hcon
  -- on `[1, 1+1/k]` one has `|u| ≥ u1/2`
  have hlow : ∀ x ∈ Icc (1:ℝ) (1 + 1 / k), c ^ 2 * (u1 / 2) ^ 2 ≤ ‖H1.f (v:H1) x‖ ^ 2 := by
    intro x hx
    have hx0 : 0 < x := one_pos.trans_le hx.1
    have h2 := quot_diff P (k := k) v one_pos hx.1 (B := √(x - 1) / c) (by positivity) (Fint2 P hx.1)
    have h3 : √(x - 1) ≤ (√k)⁻¹ := by
      rw [← Real.sqrt_inv]; apply Real.sqrt_le_sqrt; have := hx.2; rw [one_div] at this; linarith
    have h4 : √(x - 1) / c * q ≤ u1 / 2 := by
      calc _ ≤ (√k)⁻¹ / c * q := by gcongr
        _ = 1 / 4 * (4 / c * (√k)⁻¹ * q) := by ring
        _ ≤ 1 / 4 * u1 := by gcongr
        _ ≤ _ := by linarith
    have h5 : u1 / 2 ≤ ‖H1.f (v:H1) x / P.F x‖ := by
      have := norm_sub_norm_le (H1.f (v:H1) 1 / P.F 1) (H1.f (v:H1) x / P.F x)
      rw [norm_sub_rev] at this
      linarith
    have hF : c ≤ P.F x := by have := P.F_ge x hx0.le; rwa [min_eq_right hx.1, mul_one] at this
    have hFp : 0 < P.F x := by linarith
    have h6 : c * (u1 / 2) ≤ ‖H1.f (v:H1) x‖ := by
      have : ‖H1.f (v:H1) x‖ = P.F x * ‖H1.f (v:H1) x / P.F x‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hFp.le]; field_simp
      rw [this]; gcongr
    rw [← mul_pow]; gcongr
  have h7 : 1 / k * (c ^ 2 * (u1 / 2) ^ 2) ≤ ‖H1.toL2 (v:H1)‖ ^ 2 := by
    rw [H1.norm_toL2_sq]
    have i1 : IntegrableOn (fun x => ‖H1.f (v:H1) x‖ ^ 2) (Ioi 0) := (H1.f_memLp _).norm.integrable_sq
    have hsub : Ioc (1:ℝ) (1 + 1 / k) ⊆ Ioi 0 := Ioc_sub' zero_le_one
    calc _ = ∫ _ in Ioc (1:ℝ) (1 + 1 / k), c ^ 2 * (u1 / 2) ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (by have : 0 < 1 / k := by positivity
                                                                linarith)]
          rw [smul_eq_mul]; ring
      _ ≤ ∫ x in Ioc (1:ℝ) (1 + 1 / k), ‖H1.f (v:H1) x‖ ^ 2 := by
          apply setIntegral_mono_on (integrableOn_const (by simp)) (i1.mono_set hsub) measurableSet_Ioc
          exact fun x hx => hlow x (Ioc_subset_Icc_self hx)
      _ ≤ _ := setIntegral_mono_set i1 (Eventually.of_forall fun _ => sq_nonneg _) (sub_ae hsub)
  have h8 := Qr_ge P k v
  have h9 : k * (c ^ 2 * (u1 / 2) ^ 2) ≤ q ^ 2 := by
    rw [hqd, Real.sq_sqrt hQ0]
    calc _ = k ^ 2 * (1 / k * (c ^ 2 * (u1 / 2) ^ 2)) := by field_simp
      _ ≤ k ^ 2 * ‖H1.toL2 (v:H1)‖ ^ 2 := by gcongr
      _ ≤ _ := h8
  have h10 : (4 / c * (√k)⁻¹ * q) ^ 2 < u1 ^ 2 := by gcongr
  have h11 : (4 / c * (√k)⁻¹ * q) ^ 2 = 16 * q ^ 2 / (c ^ 2 * k) := by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hk.le]; field_simp; norm_num [mul_comm]
  rw [h11, div_lt_iff₀ (by positivity)] at h10
  nlinarith [sq_nonneg q]

/-- **Pointwise form of Lemma 4.1**: `|v(x)| ≤ K (√x + k^{-1/2} x) Q(v)^{1/2}` for `v(0)=0`. -/
theorem H10_pointwise (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) : ∃ K, 0 < K ∧
    ∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ kb → ∀ v : H10, ∀ x, 0 ≤ x →
      ‖H1.f (v:H1) x‖ ≤ K * (√x + (√k)⁻¹ * min x 1) * √(Qr P k v) := by
  refine ⟨Kp c C * (1 + 4 * C / c), by unfold Kp; positivity, fun P k hk hkb' v x hx => ?_⟩
  have h1 := H10_pointwise1 P (k := k) v hx
  have h2 := H10_at_one P hk hkb' v
  rw [pow_one] at h2
  have hKp : 0 < Kp c C := by unfold Kp; positivity
  have hq := Real.sqrt_nonneg (Qr P k v)
  have hm : 0 ≤ min x 1 := le_min hx zero_le_one
  have hsk : 0 < (√k)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hk)
  have hsx := Real.sqrt_nonneg x
  have hq4 : 0 < 4 * C / c := by positivity
  calc _ ≤ Kp c C * (√x * √(Qr P k v) + min x 1 * (4 * C / c * (√k)⁻¹ * √(Qr P k v))) := by
        refine h1.trans ?_; gcongr
    _ ≤ Kp c C * ((1 + 4 * C / c) * (√x + (√k)⁻¹ * min x 1) * √(Qr P k v)) := by
        refine mul_le_mul_of_nonneg_left ?_ hKp.le
        have p1 : 0 ≤ 4 * C / c * (√x * √(Qr P k v)) := by positivity
        have p2 : 0 ≤ (√k)⁻¹ * min x 1 * √(Qr P k v) := by positivity
        linear_combination p1 + p2
    _ = _ := by ring

end

end Tearing
