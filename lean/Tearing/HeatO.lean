import Tearing.HeatP
import Tearing.OpT

/-! # The time dependent operators of the diffusing background -/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Tearing

noncomputable section

theorem sqrt2_cont : Continuous fun s : ℝ => √(2 * s) := by fun_prop

theorem heat_cx {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (s : ℝ) : Continuous (heat s f) := by
  have h1 : Continuous fun x : ℝ => (s, x) := by fun_prop
  have := (heat_cont hf hM).comp h1
  exact this

theorem heat_C1b {f f1 : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f1 x) x) (hf1 : Continuous f1) {M M1 : ℝ} (hM : ∀ x, |f x| ≤ M) (hM1 : ∀ x, |f1 x| ≤ M1) (s : ℝ) :
    C1b (heat s f) (heat s f1) := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have c0 : Continuous (heat s f) := heat_cx hf hM s
  have c1 : Continuous (heat s f1) := heat_cx hf1 hM1 s
  exact ⟨.of_continuous c0 ⟨M, fun x _ => heat_le hM s x⟩, .of_continuous c1 ⟨M1, fun x _ => heat_le hM1 s x⟩, c0, c1, fun x _ => heat_dx hd hf1 hM hM1 s x⟩

theorem heat_mulL_cont {f : ℝ → ℝ} (hf : UniformContinuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) : Continuous fun s => mulL (heat s f) := by
  have hb : ∀ s, BddM (heat s f) := fun s => .of_continuous (heat_cx hf.continuous hM s) ⟨M, fun x _ => heat_le hM s x⟩
  rw [continuous_iff_continuousAt]; intro a
  rw [Metric.continuousAt_iff']; intro ε hε
  obtain ⟨δ, hδ, h⟩ := heat_unif hf hM (half_pos hε)
  have h1 := Metric.continuousAt_iff'.1 (sqrt2_cont.continuousAt (x := a)) δ hδ
  filter_upwards [h1] with b hb1
  rw [Real.dist_eq] at hb1
  have h2 := h b a hb1.le
  have e : mulL (heat b f) - mulL (heat a f) = mulL (fun x => heat b f x + (-1 : ℝ) * heat a f x) := by
    rw [mulL_lin (hb b) (hb a), Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, sub_eq_add_neg]
  rw [dist_eq_norm, e]
  refine lt_of_le_of_lt (mulL_norm ((hb b).lin (hb a) _) (half_pos hε).le fun x _ => ?_) (half_lt_self hε)
  have := h2 x; rwa [show heat b f x + (-1 : ℝ) * heat a f x = heat b f x - heat a f x by ring]

theorem heat_mH_cont {f f1 : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f1 x) x) (hu : UniformContinuous f) (hu1 : UniformContinuous f1) {M M1 : ℝ} (hM : ∀ x, |f x| ≤ M) (hM1 : ∀ x, |f1 x| ≤ M1) :
    Continuous fun s => mH (heat s f) (heat s f1) := by
  have hb := heat_C1b hd hu1.continuous hM hM1
  rw [continuous_iff_continuousAt]; intro a
  rw [Metric.continuousAt_iff']; intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨δ, hδ, h⟩ := heat_unif hu hM hε4
  obtain ⟨δ1, hδ1, h1⟩ := heat_unif hu1 hM1 hε4
  have h2 := Metric.continuousAt_iff'.1 (sqrt2_cont.continuousAt (x := a)) δ hδ
  have h3 := Metric.continuousAt_iff'.1 (sqrt2_cont.continuousAt (x := a)) δ1 hδ1
  filter_upwards [h2, h3] with b hb1 hb2
  rw [Real.dist_eq] at hb1 hb2
  have e : mH (heat b f) (heat b f1) - mH (heat a f) (heat a f1) = mH (fun x => heat b f x + (-1 : ℝ) * heat a f x) (fun x => heat b f1 x + (-1 : ℝ) * heat a f1 x) := by
    rw [mH_lin (hb b) (hb a), Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, sub_eq_add_neg]
  rw [dist_eq_norm, e]
  refine lt_of_le_of_lt (mH_norm ((hb b).lin (hb a) _) hε4.le hε4.le (fun x _ => ?_) fun x _ => ?_) (by linarith)
  · have := h b a hb1.le x; rwa [show heat b f x + (-1 : ℝ) * heat a f x = heat b f x - heat a f x by ring]
  · have := h1 b a hb2.le x; rwa [show heat b f1 x + (-1 : ℝ) * heat a f1 x = heat b f1 x - heat a f1 x by ring]

/-- derivative in `σ` of multiplication by the diffused profile, in operator norm -/
theorem heat_mH_deriv {f f1 f2 f3 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f1 x) x) (h2 : ∀ x, HasDerivAt f1 (f2 x) x) (h3 : ∀ x, HasDerivAt f2 (f3 x) x)
    (hu2 : UniformContinuous f2) (hu3 : UniformContinuous f3) {M : ℝ} (b0 : ∀ x, |f x| ≤ M) (b1 : ∀ x, |f1 x| ≤ M) (b2 : ∀ x, |f2 x| ≤ M) (b3 : ∀ x, |f3 x| ≤ M) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun s => mH (heat s f) (heat s f1)) (mH (heat a f2) (heat a f3)) a := by
  have f1c : Continuous f1 := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  have hb := heat_C1b h1 f1c b0 b1
  have hb2 := heat_C1b h3 hu3.continuous b2 b3
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨δ, hδ, g2⟩ := heat_unif hu2 b2 hε4
  obtain ⟨δ1, hδ1, g3⟩ := heat_unif hu3 b3 hε4
  obtain ⟨r, hr, k2⟩ := Metric.continuousAt_iff.1 (sqrt2_cont.continuousAt (x := a)) (min δ δ1) (lt_min hδ hδ1)
  filter_upwards [Metric.ball_mem_nhds a hr, isOpen_Ioi.mem_nhds (show a ∈ Ioi (0:ℝ) from ha)] with b hbr hb0
  have hb0 : 0 < b := hb0
  rw [Metric.mem_ball, Real.dist_eq] at hbr
  have near : ∀ s, |s - a| ≤ |b - a| → |√(2 * s) - √(2 * a)| ≤ min δ δ1 := fun s hs => by
    have := k2 (show dist s a < r by rw [Real.dist_eq]; exact hs.trans_lt hbr); rw [Real.dist_eq] at this; exact this.le
  -- pointwise Taylor estimates
  have T : ∀ (g g1 g2 : ℝ → ℝ), (∀ x, HasDerivAt g (g1 x) x) → (∀ x, HasDerivAt g1 (g2 x) x) → Continuous g2 → (∀ x, |g x| ≤ M) → (∀ x, |g1 x| ≤ M) → (∀ x, |g2 x| ≤ M) →
      (∀ s, |s - a| ≤ |b - a| → ∀ x, |heat s g2 x - heat a g2 x| ≤ ε / 4) → ∀ x, |heat b g x - heat a g x - (b - a) * heat a g2 x| ≤ ε / 4 * |b - a| := by
    intro g g1 g2 e1 e2 e3 m0 m1 m2 e4 x
    rcases le_total a b with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact heat_taylor e1 e2 e3 m0 m1 m2 ha.le h x fun s hs => e4 s (by rw [abs_of_pos (by linarith [hs.1]), abs_of_nonneg (by linarith)]; linarith [hs.2]) x
    · have := heat_taylor e1 e2 e3 m0 m1 m2 hb0.le h x (r := a) (E := ε / 4) fun s hs => e4 s (by rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]; linarith [hs.1]) x
      rw [abs_of_nonpos (sub_nonpos.2 h), show heat b g x - heat a g x - (b - a) * heat a g2 x = -(heat a g x - heat b g x - (a - b) * heat a g2 x) by ring, abs_neg]
      refine this.trans (le_of_eq (by ring))
  have t1 := T f f1 f2 h1 h2 hu2.continuous b0 b1 b2 fun s hs => g2 s a ((near s hs).trans (min_le_left _ _))
  have t2 := T f1 f2 f3 h2 h3 hu3.continuous b1 b2 b3 fun s hs => g3 s a ((near s hs).trans (min_le_right _ _))
  have hl := ((hb b).lin (hb a) (-1)).lin (hb2 a) (-(b - a))
  have e : mH (heat b f) (heat b f1) - mH (heat a f) (heat a f1) - (b - a) • mH (heat a f2) (heat a f3) =
      mH (fun x => (heat b f x + (-1 : ℝ) * heat a f x) + (-(b - a)) * heat a f2 x) (fun x => (heat b f1 x + (-1 : ℝ) * heat a f1 x) + (-(b - a)) * heat a f3 x) := by
    rw [mH_lin ((hb b).lin (hb a) (-1)) (hb2 a), mH_lin (hb b) (hb a)]
    have : (((-(b - a) : ℝ)) : ℂ) • mH (heat a f2) (heat a f3) = -((b - a) • mH (heat a f2) (heat a f3)) := by
      rw [Complex.ofReal_neg, neg_smul]; rfl
    rw [this, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, sub_eq_add_neg, sub_eq_add_neg]
  rw [e, Real.norm_eq_abs]
  have hE : 0 ≤ ε / 4 * |b - a| := by positivity
  refine (mH_norm hl hE hE (fun x _ => ?_) fun x _ => ?_).trans (by nlinarith [abs_nonneg (b - a)])
  · rw [show (heat b f x + (-1 : ℝ) * heat a f x) + (-(b - a)) * heat a f2 x = heat b f x - heat a f x - (b - a) * heat a f2 x by ring]; exact t1 x
  · rw [show (heat b f1 x + (-1 : ℝ) * heat a f1 x) + (-(b - a)) * heat a f3 x = heat b f1 x - heat a f1 x - (b - a) * heat a f3 x by ring]; exact t2 x

namespace HypN
variable {F : ℝ → ℝ} {B : ℝ} (h : HypN F B)
include h

/-- existence of the solutions of the linearized equations about `F_{ηt}` -/
theorem evol {k η : ℝ} (hk : 0 < k) (hη : 0 < η) (w0 : H1) (z0 : H10) : ∃ (y w : ℝ → H1) (z : ℝ → H10), w 0 = w0 ∧ z 0 = z0 ∧ (∀ t, 0 ≤ t → y t = LN k (w t)) ∧
    ContinuousOn w (Ici 0) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt y (-((η:ℂ) • w t) + AO k (heat (η * t) F) (heat (η * t) (deriv F)) (z t)) (Ici 0) t) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt z (BO k (heat (η * t) F) (heat (η * t) (deriv F)) (y t)) (Ici 0) t) ∧
    ContinuousOn (fun t => (-((η:ℂ) • w t) + AO k (heat (η * t) F) (heat (η * t) (deriv F)) (z t), BO k (heat (η * t) F) (heat (η * t) (deriv F)) (y t))) (Ici 0) := by
  obtain ⟨c, A, hc, hc1, hA, b0, b1, b2, b3, -, -, -⟩ := h.bounds
  have hA0 : 0 < A := by linarith
  have ex1 : ∀ x : ℝ, Real.exp (-(c * |x|)) ≤ 1 := fun x => Real.exp_le_one_iff.2 (by have := mul_nonneg hc.le (abs_nonneg x); linarith)
  have b1' : ∀ x, |deriv F x| ≤ A := fun x => (b1 x).trans (mul_le_of_le_one_right hA0.le (ex1 x))
  have b2' : ∀ x, |deriv (deriv F) x| ≤ A := fun x => (b2 x).trans (mul_le_of_le_one_right hA0.le (ex1 x))
  have b3' : ∀ x, |deriv (deriv (deriv F)) x| ≤ A := fun x => (b3 x).trans (mul_le_of_le_one_right hA0.le (ex1 x))
  have uc : ∀ g g1 : ℝ → ℝ, (∀ x, HasDerivAt g (g1 x) x) → (∀ x, |g1 x| ≤ A) → UniformContinuous g := fun g g1 e1 e2 =>
    (lipschitzWith_of_nnnorm_deriv_le (C := Real.toNNReal A) (fun x => (e1 x).differentiableAt) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, (e1 x).deriv, Real.coe_toNNReal _ hA0.le]; exact e2 x).uniformContinuous
  have u0 := uc F _ h.d1 b1'
  have u1 := uc _ _ h.d2 b2'
  have u2 := uc _ _ h.d3 b3'
  have u3 : UniformContinuous (deriv (deriv (deriv F))) := by
    refine h.s3.uniformContinuous_of_tendsto_cocompact (x := 0) ?_
    refine squeeze_zero_norm b3 ?_
    have t1 : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
    have t2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_id.const_mul_atTop hc).comp t1)).const_mul A
    rw [mul_zero] at t2; exact t2
  have hcη : Continuous fun t : ℝ => η * t := by fun_prop
  have cAO : ∀ T : ℝ → H1 →L[ℂ] H1, Continuous T → Continuous fun t => (k:ℂ) • (T t).comp H10.subtypeL := fun T hT => by
    have := (hT.clm_comp (continuous_const (y := H10.subtypeL))).const_smul (k:ℂ); exact this
  have hAc : Continuous fun t => AO k (heat (η * t) F) (heat (η * t) (deriv F)) := cAO _ ((heat_mH_cont h.d1 u0 u1 b0 b1').comp hcη)
  have hAc' : Continuous fun t => (η:ℂ) • AO k (heat (η * t) (deriv (deriv F))) (heat (η * t) (deriv (deriv (deriv F)))) :=
    by
      have := (cAO _ ((heat_mH_cont h.d3 u2 u3 b2' b3').comp hcη)).const_smul (η:ℂ); exact this
  have hBc : Continuous fun t => BO k (heat (η * t) F) (heat (η * t) (deriv F)) := by
    have l0 := (heat_mulL_cont u0 b0).comp hcη
    have l1 := (heat_mulL_cont u1 b1').comp hcη
    unfold BO
    have q1 := (continuous_const (y := LDinv k)).clm_comp (l0.clm_comp (continuous_const (y := H1.toL2)))
    have q2 := (continuous_const (y := LDdx k)).clm_comp ((l1.clm_comp (continuous_const (y := H1.toL2))).sub (l0.clm_comp (continuous_const (y := H1.d))))
    have q3 := (q2.add (q1.const_smul ((k:ℂ) ^ 2))).const_smul (-(k:ℂ))
    exact q3
  have hAd : ∀ t > 0, HasDerivAt (fun t => AO k (heat (η * t) F) (heat (η * t) (deriv F))) ((η:ℂ) • AO k (heat (η * t) (deriv (deriv F))) (heat (η * t) (deriv (deriv (deriv F))))) t := fun t ht => by
    have e1 := heat_mH_deriv h.d1 h.d2 h.d3 u2 u3 b0 b1' b2' b3' (show 0 < η * t by positivity)
    have e2 : HasDerivAt (fun t : ℝ => η * t) η t := by simpa using (hasDerivAt_id t).const_mul η
    have e3 := e1.scomp t e2
    let L : (H1 →L[ℂ] H1) →L[ℂ] (H10 →L[ℂ] H1) := (k:ℂ) • (ContinuousLinearMap.compL ℂ H10 H1 H1).flip H10.subtypeL
    have e4 := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t e3
    refine e4.congr_deriv ?_
    change (k:ℂ) • (((η:ℝ) • mH _ _ : H1 →L[ℂ] H1).comp H10.subtypeL) = (η:ℂ) • ((k:ℂ) • (mH _ _).comp H10.subtypeL)
    ext1 v
    simp only [smul_apply, ContinuousLinearMap.comp_apply]
    exact smul_comm (k:ℂ) (η:ℂ) _
  -- bounds
  have nm : ∀ s, ‖mH (heat s F) (heat s (deriv F))‖ ≤ 2 * A + A := fun s => mH_norm (heat_C1b h.d1 h.s1.continuous b0 b1' s) hA0.le hA0.le (fun x _ => heat_le b0 s x) fun x _ => heat_le b1' s x
  have nl0 : ∀ s, ‖mulL (heat s F)‖ ≤ A := fun s => mulL_norm (heat_C1b h.d1 h.s1.continuous b0 b1' s).bm hA0.le fun x _ => heat_le b0 s x
  have nl1 : ∀ s, ‖mulL (heat s (deriv F))‖ ≤ A := fun s => mulL_norm (heat_C1b h.d1 h.s1.continuous b0 b1' s).bm' hA0.le fun x _ => heat_le b1' s x
  set MA := k * ((2 * A + A) * ‖H10.subtypeL‖) with hMA
  set MB := k * (‖LDdx k‖ * (A * ‖H1.toL2‖ + A * ‖H1.d‖) + k ^ 2 * (‖LDinv k‖ * (A * ‖H1.toL2‖))) with hMB
  have hMA0 : 0 ≤ MA := by positivity
  have hMB0 : 0 ≤ MB := by positivity
  have nA : ∀ t, ‖AO k (heat (η * t) F) (heat (η * t) (deriv F))‖ ≤ MA + MB + 1 := fun t => by
    unfold AO
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    have := (ContinuousLinearMap.opNorm_comp_le (mH (heat (η * t) F) (heat (η * t) (deriv F))) H10.subtypeL).trans (mul_le_mul_of_nonneg_right (nm _) (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left this hk.le
    linarith
  have nB : ∀ t, ‖BO k (heat (η * t) F) (heat (η * t) (deriv F))‖ ≤ MA + MB + 1 := fun t => by
    unfold BO
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hk.le]
    have p1 := (ContinuousLinearMap.opNorm_comp_le (mulL (heat (η * t) (deriv F))) H1.toL2).trans (mul_le_mul_of_nonneg_right (nl1 _) (norm_nonneg _))
    have p2 := (ContinuousLinearMap.opNorm_comp_le (mulL (heat (η * t) F)) H1.d).trans (mul_le_mul_of_nonneg_right (nl0 _) (norm_nonneg _))
    have p3 := (ContinuousLinearMap.opNorm_comp_le (mulL (heat (η * t) F)) H1.toL2).trans (mul_le_mul_of_nonneg_right (nl0 _) (norm_nonneg _))
    have p4 := (ContinuousLinearMap.opNorm_comp_le (LDdx k) ((mulL (heat (η * t) (deriv F))).comp H1.toL2 - (mulL (heat (η * t) F)).comp H1.d)).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add p1 p2)) (norm_nonneg _))
    have p5 := (ContinuousLinearMap.opNorm_comp_le (LDinv k) ((mulL (heat (η * t) F)).comp H1.toL2)).trans (mul_le_mul_of_nonneg_left p3 (norm_nonneg _))
    have p6 : ‖(k:ℂ) ^ 2 • (LDinv k).comp ((mulL (heat (η * t) F)).comp H1.toL2)‖ ≤ k ^ 2 * (‖LDinv k‖ * (A * ‖H1.toL2‖)) := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]; gcongr
    have p7 := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add p4 p6)) hk.le
    linarith
  obtain ⟨y, w, z, r1, r2, r3, r4, r5, r6⟩ := Tearing.evol (LN_pos hk) hη (show 0 < MA + MB + 1 by linarith) hAc hBc nA nB hAc' hAd (LN_inj hk) w0 z0
  have cy : ContinuousOn y (Ici 0) := fun t ht => (r5 t ht).continuousWithinAt
  have cz : ContinuousOn z (Ici 0) := fun t ht => (r6 t ht).continuousWithinAt
  exact ⟨y, w, z, r1, r2, r3, r4, fun t ht => by rw [Complex.coe_smul]; exact r5 t ht, r6,
    ((r4.const_smul (η:ℂ)).neg.add (hAc.continuousOn.clm_apply cz)).prodMk (hBc.continuousOn.clm_apply cy)⟩

end HypN

end

end Tearing
