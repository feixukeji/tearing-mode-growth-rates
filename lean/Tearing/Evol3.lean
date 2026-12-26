import Tearing.Evol2
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # Existence of classical solutions -/

open MeasureTheory Set Filter Topology BoundedContinuousFunction

namespace Tearing

noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {K : Y →L[ℂ] Y} {η : ℝ}
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]

/-- the first component as a function of the second -/
def evY (K : Y →L[ℂ] Y) (η : ℝ) (A : ℝ → Z →L[ℂ] Y) (w0 : Y) (z : ℝ → Z) (t : ℝ) : Y :=
  Eg K η t w0 + vh K η (fun s => A s (z s)) t

/-- the second component -/
def evZ (K : Y →L[ℂ] Y) (η : ℝ) (A : ℝ → Z →L[ℂ] Y) (B : ℝ → Y →L[ℂ] Z) (w0 : Y) (z0 : Z) (z : ℝ → Z) (t : ℝ) : Z :=
  z0 + ∫ s in (0:ℝ)..t, B s (evY K η A w0 z s)

theorem vexp_int {l : ℝ} (hl : 0 < l) (t : ℝ) : ∫ s in (0:ℝ)..t, Real.exp (l * s) = (Real.exp (l * t) - 1) / l := by
  have h : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => Real.exp (l * s) / l) (Real.exp (l * s)) s := fun s _ => by
    have := (((hasDerivAt_id s).const_mul l).exp).div_const l
    refine this.congr_deriv ?_; simp; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((by fun_prop : Continuous fun s => Real.exp (l * s)).intervalIntegrable _ _)]
  simp; ring

theorem vexp_int_le {l : ℝ} (hl : 0 < l) {t : ℝ} : ∫ s in (0:ℝ)..t, Real.exp (l * s) ≤ Real.exp (l * t) / l := by
  rw [vexp_int hl]; gcongr; linarith

variable (hK : K.IsPositive) (hη : 0 < η) {A : ℝ → Z →L[ℂ] Y} {B : ℝ → Y →L[ℂ] Z} {M : ℝ} (hM : 0 < M)
  (hA : Continuous A) (hB : Continuous B) (hAM : ∀ t, ‖A t‖ ≤ M) (hBM : ∀ t, ‖B t‖ ≤ M)
include hK hη hA

theorem evY_cont (w0 : Y) {z : ℝ → Z} (hz : Continuous z) : Continuous (evY K η A w0 z) :=
  ((Eg_cont hK hη).clm_apply continuous_const).add (vh_cont hK hη (hA.clm_apply hz))

include hAM hM in
theorem vh_bd {z : ℝ → Z} (hz : Continuous z) {N l : ℝ} (hN : 0 ≤ N) (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t) (hb : ∀ s, 0 ≤ s → ‖z s‖ ≤ N * Real.exp (l * s)) :
    ‖vh K η (fun s => A s (z s)) t‖ ≤ M * N / l * Real.exp (l * t) := by
  unfold vh
  have h1 : ‖∫ s in (0:ℝ)..t, Sg K η (t - s) (A s (z s))‖ ≤ ∫ s in (0:ℝ)..t, M * N * Real.exp (l * s) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun s hs => ?_) ((by fun_prop : Continuous fun s => M * N * Real.exp (l * s)).intervalIntegrable _ _)
    have q1 := (Sg K η (t - s)).le_of_opNorm_le (Sg_norm hK hη _) (A s (z s))
    have q2 := (A s).le_of_opNorm_le (hAM s) (z s)
    have q3 := hb s hs.1.le
    calc _ ≤ M * ‖z s‖ := by linarith
      _ ≤ M * (N * Real.exp (l * s)) := by gcongr
      _ = _ := by ring
  rw [intervalIntegral.integral_const_mul] at h1
  refine h1.trans ?_
  calc _ ≤ M * N * (Real.exp (l * t) / l) := by gcongr; exact vexp_int_le hl
    _ = _ := by ring

include hB in
theorem evZ_cont (w0 : Y) (z0 : Z) {z : ℝ → Z} (hz : Continuous z) : Continuous (evZ K η A B w0 z0 z) :=
  continuous_const.add (intervalIntegral.continuous_primitive (fun a b => (hB.clm_apply (evY_cont hK hη hA w0 hz)).intervalIntegrable a b) 0)

theorem evY_sub (w0 : Y) {z z' : ℝ → Z} (hz : Continuous z) (hz' : Continuous z') (t : ℝ) :
    evY K η A w0 z t - evY K η A w0 z' t = vh K η (fun s => A s (z s - z' s)) t := by
  unfold evY vh
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (Sg_int hK hη (hA.clm_apply hz) t 0 t) (Sg_int hK hη (hA.clm_apply hz') t 0 t)]
  simp only [map_sub]

include hB hM hAM hBM in
/-- existence of the fixed point -/
theorem fix_ex (w0 : Y) (z0 : Z) : ∃ z : ℝ → Z, Continuous z ∧ ∀ t, 0 ≤ t → z t = evZ K η A B w0 z0 z t := by
  set l := 2 * M with hl
  have hl0 : 0 < l := by positivity
  let ext : (ℝ →ᵇ Z) → ℝ → Z := fun ζ s => ((Real.exp (l * s) : ℝ) : ℂ) • ζ s
  have ext_c : ∀ ζ, Continuous (ext ζ) := fun ζ => (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun s => Real.exp (l * s))).smul ζ.continuous
  have ext_b : ∀ ζ s, ‖ext ζ s‖ ≤ ‖ζ‖ * Real.exp (l * s) := fun ζ s => by
    simp only [ext]; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    gcongr; exact ζ.norm_coe_le_norm s
  let f : (ℝ →ᵇ Z) → ℝ → Z := fun ζ t => ((Real.exp (-(l * max t 0)) : ℝ) : ℂ) • evZ K η A B w0 z0 (ext ζ) (max t 0)
  have f_c : ∀ ζ, Continuous (f ζ) := fun ζ =>
    (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ => Real.exp (-(l * max t 0)))).smul ((evZ_cont hK hη hA hB w0 z0 (ext_c ζ)).comp (by fun_prop : Continuous fun t : ℝ => max t 0))
  -- integral bound
  have int_b : ∀ (y : ℝ → Y) (a b : ℝ), 0 ≤ a → 0 ≤ b → Continuous y → (∀ s, 0 ≤ s → ‖y s‖ ≤ a * Real.exp (l * s)) → ∀ t, 0 ≤ t →
      ‖∫ s in (0:ℝ)..t, B s (y s)‖ ≤ M * a / l * Real.exp (l * t) := fun y a b ha hb hy hyb t ht => by
    have h1 : ‖∫ s in (0:ℝ)..t, B s (y s)‖ ≤ ∫ s in (0:ℝ)..t, M * a * Real.exp (l * s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun s hs => ?_) ((by fun_prop : Continuous fun s => M * a * Real.exp (l * s)).intervalIntegrable _ _)
      have q2 := (B s).le_of_opNorm_le (hBM s) (y s)
      calc _ ≤ M * (a * Real.exp (l * s)) := q2.trans (by gcongr; exact hyb s hs.1.le)
        _ = _ := by ring
    rw [intervalIntegral.integral_const_mul] at h1
    refine h1.trans ?_
    calc _ ≤ M * a * (Real.exp (l * t) / l) := by gcongr; exact vexp_int_le hl0
      _ = _ := by ring
  have ex1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ Real.exp (l * t) := fun t ht => Real.one_le_exp (by positivity)
  have f_b : ∀ ζ : ℝ →ᵇ Z, ∀ t, ‖f ζ t‖ ≤ ‖z0‖ + M * (‖K‖ * ‖w0‖ + M * ‖ζ‖ / l) / l := fun ζ t => by
    simp only [f]
    set r := max t 0 with hr
    have hr0 : 0 ≤ r := le_max_right _ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have yb : ∀ s, 0 ≤ s → ‖evY K η A w0 (ext ζ) s‖ ≤ (‖K‖ * ‖w0‖ + M * ‖ζ‖ / l) * Real.exp (l * s) := fun s hs => by
      unfold evY
      have q1 := vh_bd hK hη hM hA hAM (ext_c ζ) (norm_nonneg ζ) hl0 hs fun s _ => ext_b ζ s
      have q2 : ‖Eg K η s w0‖ ≤ ‖K‖ * ‖w0‖ := by
        rcases hs.eq_or_lt with h | h
        · rw [← h, Eg_zero hK hη le_rfl]; exact K.le_opNorm _
        · rw [Eg_eq hK hη h]
          refine (K.le_opNorm _).trans ?_
          gcongr; simpa using (Sg K η s).le_of_opNorm_le (Sg_norm hK hη _) w0
      have q3 := mul_le_mul_of_nonneg_left (ex1 s hs) (show 0 ≤ ‖K‖ * ‖w0‖ by positivity)
      refine (norm_add_le _ _).trans ?_
      linarith
    have q := int_b _ _ 0 (by positivity) le_rfl (evY_cont hK hη hA w0 (ext_c ζ)) yb r hr0
    have q' : ‖evZ K η A B w0 z0 (ext ζ) r‖ ≤ (‖z0‖ + M * (‖K‖ * ‖w0‖ + M * ‖ζ‖ / l) / l) * Real.exp (l * r) := by
      unfold evZ
      have q3 := mul_le_mul_of_nonneg_left (ex1 r hr0) (norm_nonneg z0)
      refine (norm_add_le _ _).trans ?_
      linarith
    calc _ ≤ Real.exp (-(l * r)) * ((‖z0‖ + M * (‖K‖ * ‖w0‖ + M * ‖ζ‖ / l) / l) * Real.exp (l * r)) := by gcongr
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; simp
  let Φ : (ℝ →ᵇ Z) → (ℝ →ᵇ Z) := fun ζ => ofNormedAddCommGroup (f ζ) (f_c ζ) _ (f_b ζ)
  have hc : ContractingWith (1 / 4) Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun ζ ζ' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, norm_le (by positivity)]
    intro t
    change ‖f ζ t - f ζ' t‖ ≤ _
    simp only [f]
    set r := max t 0 with hr
    have hr0 : 0 ≤ r := le_max_right _ _
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have e1 : evZ K η A B w0 z0 (ext ζ) r - evZ K η A B w0 z0 (ext ζ') r = ∫ s in (0:ℝ)..r, B s (evY K η A w0 (ext ζ) s - evY K η A w0 (ext ζ') s) := by
      unfold evZ
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub ((hB.clm_apply (evY_cont hK hη hA w0 (ext_c ζ))).intervalIntegrable _ _) ((hB.clm_apply (evY_cont hK hη hA w0 (ext_c ζ'))).intervalIntegrable _ _)]
      simp only [map_sub]
    have yb : ∀ s, 0 ≤ s → ‖evY K η A w0 (ext ζ) s - evY K η A w0 (ext ζ') s‖ ≤ (M * ‖ζ - ζ'‖ / l) * Real.exp (l * s) := fun s hs => by
      rw [evY_sub hK hη hA w0 (ext_c ζ) (ext_c ζ')]
      have : ∀ s, ext ζ s - ext ζ' s = ext (ζ - ζ') s := fun s => by simp [ext, smul_sub]
      simp only [this]
      exact vh_bd hK hη hM hA hAM (ext_c _) (norm_nonneg _) hl0 hs fun s _ => ext_b _ s
    have q := int_b _ _ 0 (by positivity) le_rfl ((evY_cont hK hη hA w0 (ext_c ζ)).sub (evY_cont hK hη hA w0 (ext_c ζ'))) yb r hr0
    have q : ‖evZ K η A B w0 z0 (ext ζ) r - evZ K η A B w0 z0 (ext ζ') r‖ ≤ _ := e1 ▸ q
    calc _ ≤ Real.exp (-(l * r)) * (M * (M * ‖ζ - ζ'‖ / l) / l * Real.exp (l * r)) := by gcongr
      _ = M * (M * ‖ζ - ζ'‖ / l) / l * (Real.exp (-(l * r)) * Real.exp (l * r)) := by ring
      _ = _ := by rw [← Real.exp_add]; simp [hl]; field_simp; norm_num
  obtain ⟨ζ, hζ, -⟩ := hc.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨ext ζ, ext_c ζ, fun t ht => ?_⟩
  have h1 : ζ t = f ζ t := by
    conv_lhs => rw [← hζ]
    rfl
  change ((Real.exp (l * t) : ℝ) : ℂ) • ζ t = _
  rw [h1]; simp only [f]; rw [max_eq_left ht, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]; simp

variable {A' : ℝ → Z →L[ℂ] Y} (hA' : Continuous A') (hd : ∀ t > 0, HasDerivAt A (A' t) t) (hi : Function.Injective K)

include hB hM hAM hBM hA' hd hi in
/-- **Existence of classical solutions** of `y' = -η K⁻¹ y + A(t) z`, `z' = B(t) y`; `w = K⁻¹ y`. -/
theorem evol (w0 : Y) (z0 : Z) : ∃ (y w : ℝ → Y) (z : ℝ → Z), w 0 = w0 ∧ z 0 = z0 ∧ (∀ t, 0 ≤ t → y t = K (w t)) ∧
    ContinuousOn w (Ici 0) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt y (-(η • w t) + A t (z t)) (Ici 0) t) ∧ (∀ t, 0 ≤ t → HasDerivWithinAt z (B t (y t)) (Ici 0) t) := by
  obtain ⟨ζ, hζc, hζ⟩ := fix_ex hK hη hM hA hB hAM hBM w0 z0
  -- the solution
  set y := evY K η A w0 ζ with hy
  set z := evZ K η A B w0 z0 ζ with hz
  have hyc : Continuous y := evY_cont hK hη hA w0 hζc
  have hzc : Continuous z := evZ_cont hK hη hA hB w0 z0 hζc
  have hzd : ∀ t, HasDerivAt z (B t (y t)) t := fun t => by
    have := ((hB.clm_apply hyc).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add z0; exact this
  have hyz : ∀ t, 0 ≤ t → y t = Eg K η t w0 + vh K η (fun s => A s (z s)) t := fun t ht => by
    rw [hy]; unfold evY; congr 1; unfold vh
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only; rw [hζ s hs.1]
  set g : ℝ → Y := fun s => A s (z s) with hg
  set g' : ℝ → Y := fun s => A' s (z s) + A s (B s (y s)) with hg'
  have gc : Continuous g := hA.clm_apply hzc
  have gc' : Continuous g' := (hA'.clm_apply hzc).add (hA.clm_apply (hB.clm_apply hyc))
  have gd : ∀ t > 0, HasDerivAt g (g' t) t := fun t ht => hd_clm (hd t ht) (hzd t)
  -- `w`
  set w : ℝ → Y := fun t => if 0 < t then Sg K η t w0 + η⁻¹ • (g t - Sg K η t (g 0) - vh K η g' t) else w0 with hw
  have w0' : w 0 = w0 := by simp [hw]
  have wp : ∀ t, 0 < t → w t = Sg K η t w0 + η⁻¹ • (g t - Sg K η t (g 0) - vh K η g' t) := fun t ht => by simp only [hw]; rw [if_pos ht]
  have hyw : ∀ t, 0 ≤ t → y t = K (w t) := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · rw [← h, w0', hyz 0 le_rfl, Eg_zero hK hη le_rfl]; unfold vh; simp
    · rw [wp t h, hyz t ht]
      have h1 := duhamel hK hη gc gc' gd ht
      have h2 : vh K η g t = η⁻¹ • (K (g t) - Eg K η t (g 0) - ∫ s in (0:ℝ)..t, Eg K η (t - s) (g' s)) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hη.ne', one_smul]
      have h3 : ∫ s in (0:ℝ)..t, Eg K η (t - s) (g' s) = K (vh K η g' t) := by
        unfold vh
        rw [← K.intervalIntegral_comp_comm (Sg_int hK hη gc' t 0 t)]
        refine intervalIntegral.integral_congr_ae ?_
        have h0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff]
        filter_upwards [h0] with s hs hs'
        rw [uIoc_of_le ht] at hs'
        rw [Eg_eq hK hη (show 0 < t - s from sub_pos.2 (lt_of_le_of_ne hs'.2 hs))]; rfl
      rw [h2, h3, Eg_eq hK hη h, map_add, ContinuousLinearMap.map_smul_of_tower, map_sub, map_sub]; rfl
  have wcont : ContinuousOn w (Ioi 0) := by
    refine ContinuousOn.congr (f := fun t => Sg K η t w0 + η⁻¹ • (g t - Sg K η t (g 0) - vh K η g' t)) (fun t ht => ?_) (fun t ht => wp t ht)
    have s1 := Sg_cont hK hη ht
    exact ((s1.clm_apply continuousAt_const).add (((gc.continuousAt.sub (s1.clm_apply continuousAt_const)).sub (vh_cont hK hη gc').continuousAt).const_smul _)).continuousWithinAt
  have wlim : Tendsto w (𝓝[>] 0) (𝓝 w0) := by
    have h1 := Sg_strong hK hη hi w0
    have h2 := Sg_strong hK hη hi (g 0)
    have h3 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := gc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto (vh K η g') (𝓝[>] 0) (𝓝 (vh K η g' 0)) := (vh_cont hK hη gc').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h5 := h1.add (((h3.sub h2).sub h4).const_smul η⁻¹)
    have e : w0 + η⁻¹ • (g 0 - g 0 - vh K η g' 0) = w0 := by unfold vh; simp
    rw [e] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht; exact (wp t ht).symm
  have wc : ContinuousOn w (Ici 0) := fun t ht => by
    rcases (show (0:ℝ) ≤ t from ht).eq_or_lt with h | h
    · subst h
      rw [← Ioi_insert, continuousWithinAt_insert_self, ContinuousWithinAt, w0']; exact wlim
    · exact (wcont.continuousAt (isOpen_Ioi.mem_nhds h)).continuousWithinAt
  have yd : ∀ t, 0 < t → HasDerivAt y (-(η • w t) + A t (z t)) t := fun t ht => by
    have p1 := hd_clm (Eg_deriv hK hη ht) (hasDerivAt_const t w0)
    have p2 := hd_clm (Eg_deriv hK hη ht) (hasDerivAt_const t (g 0))
    have p3 : HasDerivAt (fun t => K (g t)) (K (g' t)) t := by
      have := hd_clm (hasDerivAt_const t K) (gd t ht); simpa using this
    have p4 := Phi_deriv hK hη gc' t
    have p5 := p1.add (((p3.sub p2).sub p4).const_smul η⁻¹)
    refine (p5.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (0:ℝ) from ht)] with s hs
      have hs : 0 < s := hs
      rw [hyz s hs.le]
      have h1 := duhamel hK hη gc gc' gd hs.le
      have h2 : vh K η g s = η⁻¹ • (K (g s) - Eg K η s (g 0) - ∫ r in (0:ℝ)..s, Eg K η (s - r) (g' r)) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hη.ne', one_smul]
      rw [h2]; rfl
    · rw [wp t ht]
      simp only [map_zero, add_zero, neg_apply, smul_apply]
      have e : η * η⁻¹ = 1 := mul_inv_cancel₀ hη.ne'
      have e' : η⁻¹ * η = 1 := inv_mul_cancel₀ hη.ne'
      simp only [smul_add, smul_sub, smul_smul, smul_neg, e, e', one_smul]
      abel
  refine ⟨y, w, z, w0', by simp [hz, evZ], hyw, wc, fun t ht => ?_, fun t _ => (hzd t).hasDerivWithinAt⟩
  rcases ht.eq_or_lt with h | h
  · subst h
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0) (fun s hs => (yd s hs).differentiableAt.differentiableWithinAt) hyc.continuousWithinAt self_mem_nhdsWithin ?_
    have h1 : Tendsto (fun s => -(η • w s) + A s (z s)) (𝓝[>] 0) (𝓝 (-(η • w 0) + A 0 (z 0))) := by
      rw [w0']
      exact ((wlim.const_smul η).neg).add (gc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs; exact (yd s hs).deriv.symm
  · exact (yd t h).hasDerivWithinAt

end

end Tearing
