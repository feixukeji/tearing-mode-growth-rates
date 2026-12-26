import Tearing.NB11

/-! # Projection, pressure, and the equations in physical space -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate ContDiff

namespace Tearing

noncomputable section

variable {k : ℝ}

/-! ### the evaluation functional -/

theorem evL_mem (hk : 0 < k) (x y : ℝ) : MemLp (fun p => conj (((La k p ^ (-(3/4):ℝ) : ℝ) : ℂ) * ch k x y p)) 2 μZ := by
  have h := La_memLp hk (s := -(3/4)) le_rfl
  refine h.of_le ?_ (Eventually.of_forall fun p => ?_)
  · exact Complex.continuous_conj.comp_aestronglyMeasurable (h.aestronglyMeasurable.mul (ch_meas x y).aestronglyMeasurable)
  · rw [RCLike.norm_conj, norm_mul, ch_norm, mul_one]

/-- `f ↦ (Λ^{-3/2} f)^∨(x,y)`, bounded on `L²` -/
def evL (hk : 0 < k) (x y : ℝ) : LG →L[ℂ] ℂ := innerSL ℂ ((evL_mem hk x y).toLp _)

theorem evL_eq (hk : 0 < k) (x y : ℝ) (f : LG) : evL hk x y f = ev k (fun p => ((La k p ^ (-(3/4):ℝ) : ℝ) : ℂ) * f p) x y := by
  unfold evL ev
  rw [innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(evL_mem hk x y).coeFn_toLp] with p hp
  rw [hp, RCLike.inner_apply, starRingEnd_self_apply]; ring

/-- the field of a state, in terms of `Λ⁻² w` -/
theorem evL_LamI (hk : 0 < k) (w : H4) (i : Fin 4) (x y : ℝ) : evL hk x y (LamI k w i) = ev k (uh k w i) x y := by
  rw [evL_eq]
  obtain ⟨C, hC, b⟩ := La_Bd (k := k) (s := -1) (by norm_num)
  refine ev_congr ?_ x y
  filter_upwards [mG_ae hC b (w i)] with p hp
  have hL := La_pos k p
  have e : La k p ^ (-(7/4):ℝ) = La k p ^ (-(3/4):ℝ) * La k p ^ (-1:ℝ) := by rw [← Real.rpow_add hL]; norm_num
  change _ * (mG μZ (rc fun p => La k p ^ (-1:ℝ)) (w i)) p = _
  rw [hp]; unfold uh; rw [e]; simp only [rc]; push_cast; ring

variable (hk : 0 < k) {F F1 F2 F3 : ℝ → ℝ} {ν η : ℝ}

theorem evL_Rhs (hν : 0 < ν) (hη : 0 < η) (w : H4) (i : Fin 4) (x y : ℝ) : evL hk x y (Rhs hk F F1 F2 F3 ν η w i) =
    (nu ν η i : ℂ) * (ev k (ix (ix (uh k w i))) x y + ev k (iy k (iy k (uh k w i))) x y) + ph k (P0 k (gg hk F F1 F2 F3 w) i) x y := by
  set G := P0 k (gg hk F F1 F2 F3 w) i with hG
  have e0 : Rhs hk F F1 F2 F3 ν η w i = mG μZ (rc (dm k (nu ν η i))) (w i) + mG μZ (rc fun p => La k p ^ (-(1/4):ℝ)) G := rfl
  obtain ⟨C, hC, b⟩ := La_Bd (k := k) (s := -(1/4)) (by norm_num)
  obtain ⟨C', hC', b'⟩ := dm_Bd (k := k) (nu_pos hν hη i).le
  rw [e0, map_add]
  congr 1
  · rw [evL_eq]
    have h2 := uh2 hk w i
    have e1 := ev_lin (k := k) (nu ν η i : ℂ) (h2.1.add h2.2.2.2) (integrable_zero (ℝ × ℤ) ℂ μZ) x y
    have e2 := ev_lin (k := k) 1 h2.1 h2.2.2.2 x y
    rw [one_mul] at e2
    have e3 : ev k (ix (ix (uh k w i)) + iy k (iy k (uh k w i))) x y = ev k (ix (ix (uh k w i))) x y + ev k (iy k (iy k (uh k w i))) x y := by
      rw [← e2]; refine ev_congr (Eventually.of_forall fun p => ?_) x y
      simp only [Pi.add_apply, one_mul]
    have e4 : ev k (0 : ℝ × ℤ → ℂ) x y = 0 := by unfold ev; simp
    rw [← e3, ← add_zero (_ * _), ← e4]
    refine Eq.trans (ev_congr ?_ x y) e1
    filter_upwards [mG_ae hC' b' (w i)] with p hp
    have hL := La_pos k p
    have e : La k p ^ (-(7/4):ℝ) = La k p ^ (-(3/4):ℝ) * La k p ^ (-1:ℝ) := by rw [← Real.rpow_add hL]; norm_num
    rw [hp]
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, ix, iy, uh, rc, dm]
    rw [e, La_zz]; push_cast
    linear_combination (-(nu ν η i : ℂ) * ((zx p : ℂ) ^ 2 + (zy k p : ℂ) ^ 2) * (((1 + zx p ^ 2 + zy k p ^ 2) ^ (-(3/4):ℝ) : ℝ) : ℂ) * (((1 + zx p ^ 2 + zy k p ^ 2) ^ (-1:ℝ) : ℝ) : ℂ) * w i p) * Complex.I_sq
  · rw [evL_eq]
    refine ev_congr ?_ x y
    filter_upwards [mG_ae hC b G] with p hp
    have hL := La_pos k p
    have e : La k p ^ (-1:ℝ) = La k p ^ (-(3/4):ℝ) * La k p ^ (-(1/4):ℝ) := by rw [← Real.rpow_add hL]; norm_num
    rw [hp]; unfold wf; rw [e]; simp only [rc]; push_cast; ring

/-! ### the magnetic components need no projection -/

theorem P0_h {g : H4} (h : ∀ᵐ p ∂μZ, (zx p : ℂ) * g 2 p + (zy k p : ℂ) * g 3 p = 0) : P0 k g 2 = g 2 ∧ P0 k g 3 = g 3 := by
  obtain ⟨C1, hC1, b1⟩ := pxx_Bd k; obtain ⟨C2, hC2, b2⟩ := pxy_Bd k; obtain ⟨C3, hC3, b3⟩ := pyy_Bd k
  constructor
  · rw [P0_2]; apply Lp.ext
    filter_upwards [h, mG_ae hC1 b1 (g 2), mG_ae hC2 b2 (g 3), Lp.coeFn_add (mG μZ (rc (pxx k)) (g 2)) (mG μZ (rc (pxy k)) (g 3))] with p a0 a1 a2 a3
    rw [a3, Pi.add_apply, a1, a2]
    simp only [rc, pxx, pxy]; push_cast
    linear_combination (-(zx p : ℂ) / ((zx p : ℂ) ^ 2 + (zy k p : ℂ) ^ 2)) * a0
  · rw [P0_3]; apply Lp.ext
    filter_upwards [h, mG_ae hC2 b2 (g 2), mG_ae hC3 b3 (g 3), Lp.coeFn_add (mG μZ (rc (pxy k)) (g 2)) (mG μZ (rc (pyy k)) (g 3))] with p a0 a1 a2 a3
    rw [a3, Pi.add_apply, a1, a2]
    simp only [rc, pyy, pxy]; push_cast
    linear_combination (-(zy k p : ℂ) / ((zx p : ℂ) ^ 2 + (zy k p : ℂ) ^ 2)) * a0

theorem Zx (w : H4) (i : Fin 4) : (cX k i w : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => ((zx p : ℂ) * Complex.I) * cS0 k i w p := by
  obtain ⟨C, hC, b⟩ := dx_Bd k; obtain ⟨C', hC', b'⟩ := sg_Bd k
  filter_upwards [mG_ae hC b (w i), mG_ae hC' b' (w i)] with p h1 h2
  change (mG μZ (dx k) (w i)) p = _ * (mG μZ (sg k) (w i)) p
  rw [h1, h2]; unfold dx sg; simp only [rc]; ring
theorem Zy (w : H4) (i : Fin 4) : (cY k i w : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => ((zy k p : ℂ) * Complex.I) * cS0 k i w p := by
  obtain ⟨C, hC, b⟩ := dy_Bd k; obtain ⟨C', hC', b'⟩ := sg_Bd k
  filter_upwards [mG_ae hC b (w i), mG_ae hC' b' (w i)] with p h1 h2
  change (mG μZ (dy k) (w i)) p = _ * (mG μZ (sg k) (w i)) p
  rw [h1, h2]; unfold dy sg; simp only [rc]; ring

theorem zx_add (p q : ℝ × ℤ) : (zx p : ℂ) * Complex.I = (zx q : ℂ) * Complex.I + (zx (p - q) : ℂ) * Complex.I := by
  unfold zx; simp only [Prod.fst_sub]; push_cast; ring
theorem zy_add (p q : ℝ × ℤ) : (zy k p : ℂ) * Complex.I = (zy k q : ℂ) * Complex.I + (zy k (p - q) : ℂ) * Complex.I := by
  unfold zy; simp only [Prod.snd_sub]; push_cast; ring

/-- the magnetic part of `g` is `∇^⊥` of a scalar, hence divergence free -/
theorem gg_div (h1 : C2b F F1 F2) (h2 : C2b F1 F2 F3) (w : H4) :
    ∀ᵐ p ∂μZ, (zx p : ℂ) * gg hk F F1 F2 F3 w 2 p + (zy k p : ℂ) * gg hk F F1 F2 F3 w 3 p = 0 := by
  set u1 := cS0 k 0 w; set u2 := cS0 k 1 w; set b1 := cS0 k 2 w; set b2 := cS0 k 3 w
  have e2 : gg hk F F1 F2 F3 w 2 = TH k F F1 F2 (cY k 0 w) + ((cv hk (cY k 0 w) b2 + cv hk u1 (cY k 3 w)) - (cv hk (cY k 1 w) b1 + cv hk u2 (cY k 2 w))) := by
    have : gg hk F F1 F2 F3 w 2 = LL k F F1 F2 F3 w 2 + BB hk w w 2 := rfl
    rw [this, BB_apply, Bi_2, show LL k F F1 F2 F3 w 2 = TH k F F1 F2 (cY k 0 w) from rfl]; abel
  have e3 : gg hk F F1 F2 F3 w 3 = -(TH k F1 F2 F3 (cS0 k 0 w) + TH k F F1 F2 (cX k 0 w)) - ((cv hk (cX k 0 w) b2 + cv hk u1 (cX k 3 w)) - (cv hk (cX k 1 w) b1 + cv hk u2 (cX k 2 w))) := by
    have : gg hk F F1 F2 F3 w 3 = LL k F F1 F2 F3 w 3 + BB hk w w 3 := rfl
    rw [this, BB_apply, Bi_3, show LL k F F1 F2 F3 w 3 = -(TH k F1 F2 F3 (cS0 k 0 w)) - TH k F F1 F2 (cX k 0 w) from rfl]; abel
  rw [e2, e3]
  have t1 := TH_dy (k := k) (F := F) (F' := F1) (F'' := F2) (w 0)
  have t2 := TH_dx (k := k) h1 h2 (w 0)
  have q1 := cv_leib hk (zy_add (k := k)) (Zy (k := k) w 0) (Zy w 3)
  have q2 := cv_leib hk (zy_add (k := k)) (Zy (k := k) w 1) (Zy w 2)
  have q3 := cv_leib hk zx_add (Zx (k := k) w 0) (Zx (k := k) w 3)
  have q4 := cv_leib hk zx_add (Zx (k := k) w 1) (Zx (k := k) w 2)
  set A1 := cv hk (cY k 0 w) b2 + cv hk u1 (cY k 3 w)
  set A2 := cv hk (cY k 1 w) b1 + cv hk u2 (cY k 2 w)
  set A3 := cv hk (cX k 0 w) b2 + cv hk u1 (cX k 3 w)
  set A4 := cv hk (cX k 1 w) b1 + cv hk u2 (cX k 2 w)
  set T1 := TH k F F1 F2 (cY k 0 w)
  set T2 := TH k F1 F2 F3 (cS0 k 0 w) + TH k F F1 F2 (cX k 0 w)
  have t1' : (T1 : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => (zy k p : ℂ) * Complex.I * TH k F F1 F2 u1 p := t1
  have t2' : (T2 : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => (zx p : ℂ) * Complex.I * TH k F F1 F2 u1 p := t2
  filter_upwards [t1', t2', q1, q2, q3, q4, Lp.coeFn_add T1 (A1 - A2), Lp.coeFn_sub A1 A2, Lp.coeFn_sub (-T2) (A3 - A4), Lp.coeFn_neg T2, Lp.coeFn_sub A3 A4] with p r1 r2 r3 r4 r5 r6 s1 s2 s3 s4 s5
  rw [s1, Pi.add_apply, s2, Pi.sub_apply, s3, Pi.sub_apply, s4, Pi.neg_apply, s5, Pi.sub_apply, r1, r2, r3, r4, r5, r6]
  ring

/-! ### the pressure -/

/-- the oscillating part of the pressure, on the Fourier side -/
def qh (k : ℝ) (a b : LG) (p : ℝ × ℤ) : ℂ := if p.2 = 0 then 0 else
  -Complex.I * ((zx p : ℂ) * a p + (zy k p : ℂ) * b p) / ((zx p ^ 2 + zy k p ^ 2 : ℝ) : ℂ) * ((La k p ^ (-1:ℝ) : ℝ) : ℂ)
/-- the mean part of the first component -/
def mh (k : ℝ) (a : LG) (p : ℝ × ℤ) : ℂ := if p.2 = 0 then wf k a p else 0

theorem set0 : MeasurableSet {p : ℝ × ℤ | p.2 = 0} := measurable_snd (measurableSet_singleton 0)

include hk in
theorem mh_int (a : LG) : Integrable (mh k a) μZ := by
  refine ((wf_L1 hk (Lp.memLp a)).indicator set0).congr (Eventually.of_forall fun p => ?_)
  unfold mh; simp only [indicator, mem_setOf_eq]

theorem zy_sq {p : ℝ × ℤ} (h : p.2 ≠ 0) : k ^ 2 ≤ zx p ^ 2 + zy k p ^ 2 := by
  have h1 : (1:ℝ) ≤ (p.2:ℝ) ^ 2 := by
    have : (1:ℤ) ≤ p.2 ^ 2 := Int.one_le_abs (pow_ne_zero 2 h) |>.trans (le_of_eq (abs_of_nonneg (sq_nonneg _)))
    exact_mod_cast this
  unfold zy; nlinarith [sq_nonneg (zx p), sq_nonneg k]

include hk in
/-- `(z a + z' b)/|ζ|²` multiplied by `m` with `|m| ≤ 1 + |ζ|` -/
theorem qh_aux (a b : LG) {m : ℝ × ℤ → ℂ} (hm : Measurable m) (h : ∀ p, ‖m p‖ ^ 2 ≤ 1 + zx p ^ 2 + zy k p ^ 2) : Integrable (fun p => m p * qh k a b p) μZ := by
  have ha := (wf_L1 hk (Lp.memLp a)).norm
  have hb := (wf_L1 hk (Lp.memLp b)).norm
  have hzx := zx_meas; have hzy := zy_meas k; have hLm := La_rpow_meas k (-1)
  have hma : AEStronglyMeasurable (qh k a b) μZ := by
    unfold qh
    refine AEStronglyMeasurable.congr (f := {p : ℝ × ℤ | p.2 = 0}ᶜ.indicator fun p => -Complex.I * ((zx p : ℂ) * a p + (zy k p : ℂ) * b p) / ((zx p ^ 2 + zy k p ^ 2 : ℝ) : ℂ) * ((La k p ^ (-1:ℝ) : ℝ) : ℂ)) ?_ (Eventually.of_forall fun p => ?_)
    · refine AEStronglyMeasurable.indicator ?_ set0.compl
      have h1 := (Lp.stronglyMeasurable a).measurable; have h2 := (Lp.stronglyMeasurable b).measurable
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · simp only [indicator, mem_compl_iff, mem_setOf_eq]; split_ifs <;> simp_all
  refine ((ha.add hb).const_mul (1 + 1 / k)).mono' (hm.aestronglyMeasurable.mul hma) (Eventually.of_forall fun p => ?_)
  unfold qh
  have hk' : 0 < 1 / k := by positivity
  split_ifs with h0
  · rw [mul_zero, norm_zero]; simp only [Pi.add_apply]; positivity
  have hD := zy_sq (k := k) h0
  set D := zx p ^ 2 + zy k p ^ 2 with hDd
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hz1 : |zx p| ≤ √D := Real.abs_le_sqrt (by rw [hDd]; nlinarith [sq_nonneg (zy k p)])
  have hz2 : |zy k p| ≤ √D := Real.abs_le_sqrt (by rw [hDd]; nlinarith [sq_nonneg (zx p)])
  have hsk : k ≤ √D := Real.le_sqrt_of_sq_le hD
  have hs0 : 0 < √D := Real.sqrt_pos.2 hD0
  have hsD : √D * √D = D := Real.mul_self_sqrt hD0.le
  have hm1 : ‖m p‖ ≤ 1 + √D := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := h p; nlinarith
  have hL := La_pos k p
  have hw : ∀ f : LG, ‖wf k f p‖ = La k p ^ (-1:ℝ) * ‖f p‖ := fun f => by
    unfold wf; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn : ‖(zx p : ℂ) * a p + (zy k p : ℂ) * b p‖ ≤ √D * (‖a p‖ + ‖b p‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
    gcongr
  rw [norm_mul, norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hD0.le, Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  rw [hw a, hw b]
  have hc : (1 + √D) * √D / D ≤ 1 + 1 / k := by
    have e : (1 + √D) * √D / D = 1 + 1 / √D := by
      nth_rw 3 [← hsD]; field_simp; ring
    rw [e]; gcongr
  calc _ ≤ (1 + √D) * (√D * (‖a p‖ + ‖b p‖) / D * La k p ^ (-1:ℝ)) := by gcongr
    _ = ((1 + √D) * √D / D) * (La k p ^ (-1:ℝ) * (‖a p‖ + ‖b p‖)) := by ring
    _ ≤ (1 + 1 / k) * (La k p ^ (-1:ℝ) * (‖a p‖ + ‖b p‖)) := by gcongr
    _ = _ := by ring

include hk in
theorem qh_I1 (a b : LG) : I1 k (qh k a b) := by
  refine ⟨?_, qh_aux hk a b mzx fun p => ?_, qh_aux hk a b mzy fun p => ?_⟩
  · have := qh_aux hk a b (m := fun _ => 1) measurable_const (fun p => by rw [norm_one]; nlinarith [sq_nonneg (zx p), sq_nonneg (zy k p)])
    simpa using this
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (zy k p)]
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (zx p)]

/-- a.e. point has `ξ ≠ 0` -/
theorem ae_ne : ∀ᵐ p : ℝ × ℤ ∂μZ, p.1 ≠ 0 := by
  rw [ae_G]; intro n
  exact Measure.ae_ne volume 0

include hk in
theorem proj_x (g : H4) (x y : ℝ) : ph k (P0 k g 0) x y = ph k (g 0) x y - ev k (ix (qh k (g 0) (g 1))) x y - ev k (mh k (g 0)) x y := by
  obtain ⟨C1, hC1, b1⟩ := pxx_Bd k; obtain ⟨C2, hC2, b2⟩ := pxy_Bd k
  have hq := (qh_I1 hk (g 0) (g 1)).2.1
  have hm := mh_int hk (g 0)
  have hg := wf_L1 hk (Lp.memLp (g 0))
  have h1 := ev_lin (k := k) (-1) hq hg x y
  have h2 := ev_lin (k := k) (-1) hm ((hq.const_mul (-1)).add hg) x y
  have h3 : ph k (P0 k g 0) x y = ev k (fun p => (-1:ℂ) * mh k (g 0) p + ((fun p => (-1:ℂ) * ix (qh k (g 0) (g 1)) p) + wf k (g 0)) p) x y := by
    refine ev_congr ?_ x y
    filter_upwards [ae_ne, mG_ae hC1 b1 (g 0), mG_ae hC2 b2 (g 1), Lp.coeFn_add (mG μZ (rc (pxx k)) (g 0)) (mG μZ (rc (pxy k)) (g 1))] with p a0 a1 a2 a3
    unfold wf
    rw [P0_0, a3, Pi.add_apply, a1, a2]
    simp only [rc, pxx, pxy, mh, ix, qh, wf, Pi.add_apply]
    have hzx : zx p ≠ 0 := by unfold zx; have := Real.pi_pos; positivity
    split_ifs with h0
    · have hzy : zy k p = 0 := by unfold zy; rw [h0]; simp
      rw [hzy]
      have : zx p ^ 2 / (zx p ^ 2 + 0 ^ 2) = 1 := by field_simp; ring
      rw [this]; simp
    · push_cast
      linear_combination (-((zx p : ℂ) * ((zx p : ℂ) * g 0 p + (zy k p : ℂ) * g 1 p) / ((zx p : ℂ) ^ 2 + (zy k p : ℂ) ^ 2) * ((La k p ^ (-1:ℝ) : ℝ) : ℂ))) * Complex.I_sq
  rw [h3, h2]
  change _ + ev k (fun p => (-1:ℂ) * ix (qh k (g 0) (g 1)) p + wf k (g 0) p) x y = _
  rw [h1]; unfold ph; ring

include hk in
theorem proj_y (g : H4) (x y : ℝ) : ph k (P0 k g 1) x y = ph k (g 1) x y - ev k (iy k (qh k (g 0) (g 1))) x y := by
  obtain ⟨C1, hC1, b1⟩ := pyy_Bd k; obtain ⟨C2, hC2, b2⟩ := pxy_Bd k
  have hq := (qh_I1 hk (g 0) (g 1)).2.2
  have hg := wf_L1 hk (Lp.memLp (g 1))
  have h1 := ev_lin (k := k) (-1) hq hg x y
  have h3 : ph k (P0 k g 1) x y = ev k (fun p => (-1:ℂ) * iy k (qh k (g 0) (g 1)) p + wf k (g 1) p) x y := by
    refine ev_congr ?_ x y
    filter_upwards [mG_ae hC1 b1 (g 1), mG_ae hC2 b2 (g 0), Lp.coeFn_add (mG μZ (rc (pxy k)) (g 0)) (mG μZ (rc (pyy k)) (g 1))] with p a1 a2 a3
    unfold wf
    rw [P0_1, a3, Pi.add_apply, a1, a2]
    simp only [rc, pyy, pxy, iy, qh]
    split_ifs with h0
    · have hzy : zy k p = 0 := by unfold zy; rw [h0]; simp
      rw [hzy]; simp
    · push_cast
      linear_combination (-((zy k p : ℂ) * ((zx p : ℂ) * g 0 p + (zy k p : ℂ) * g 1 p) / ((zx p : ℂ) ^ 2 + (zy k p : ℂ) ^ 2) * ((La k p ^ (-1:ℝ) : ℝ) : ℂ))) * Complex.I_sq
  rw [h3, h1]; unfold ph; ring

/-- the mean part does not depend on `y` -/
theorem mh_y (a : LG) (x y : ℝ) : ev k (mh k a) x y = ev k (mh k a) x 0 := by
  unfold ev; congr 1; funext p
  unfold mh; split_ifs with h0
  · congr 1; unfold ch; rw [h0]; simp
  · simp

/-- the pressure of a right-hand side `g` (real part taken) -/
def prs (k : ℝ) (g : H4) (x y : ℝ) : ℝ := (ev k (qh k (g 0) (g 1)) x y).re + ∫ s in (0:ℝ)..x, (ev k (mh k (g 0)) s 0).re

include hk in
theorem mh_cont (a : LG) : Continuous fun s => (ev k (mh k a) s 0).re := by
  have h : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := continuous_id.prodMk continuous_const
  have h1 := (ev_cont (k := k) (mh_int hk a)).comp h
  exact Complex.continuous_re.comp h1

include hk in
theorem prs_dx (g : H4) (x y : ℝ) : HasDerivAt (fun x => prs k g x y) ((ph k (g 0) x y).re - (ph k (P0 k g 0) x y).re) x := by
  have h1 := hd_re (ev_dx (qh_I1 hk (g 0) (g 1)) x y)
  have h2 := intervalIntegral.integral_hasDerivAt_right ((mh_cont hk (g 0)).intervalIntegrable 0 x) ((mh_cont hk (g 0)).stronglyMeasurableAtFilter _ _) (mh_cont hk (g 0)).continuousAt
  refine (h1.add h2).congr_deriv ?_
  rw [proj_x hk, mh_y (g 0) x y, Complex.sub_re, Complex.sub_re]; ring
include hk in
theorem prs_dy (g : H4) (x y : ℝ) : HasDerivAt (fun y => prs k g x y) ((ph k (g 1) x y).re - (ph k (P0 k g 1) x y).re) y := by
  have h1 := hd_re (ev_dy (qh_I1 hk (g 0) (g 1)) x y)
  refine (h1.add_const _).congr_deriv ?_
  rw [proj_y hk, Complex.sub_re]; ring

include hk in
theorem prs_C1 (g : H4) : ContDiff ℝ 1 fun z : ℝ × ℝ => prs k g z.1 z.2 := by
  refine (Complex.reCLM.contDiff.comp (ev_C1 (qh_I1 hk (g 0) (g 1)))).add ?_
  have h2 : ContDiff ℝ 1 fun x : ℝ => ∫ s in (0:ℝ)..x, (ev k (mh k (g 0)) s 0).re := by
    rw [contDiff_one_iff_deriv]
    have hd : ∀ x, HasDerivAt (fun x : ℝ => ∫ s in (0:ℝ)..x, (ev k (mh k (g 0)) s 0).re) (ev k (mh k (g 0)) x 0).re x := fun x =>
      intervalIntegral.integral_hasDerivAt_right ((mh_cont hk (g 0)).intervalIntegrable 0 x) ((mh_cont hk (g 0)).stronglyMeasurableAtFilter _ _) (mh_cont hk (g 0)).continuousAt
    exact ⟨fun x => (hd x).differentiableAt, by rw [show deriv _ = _ from funext fun x => (hd x).deriv]; exact mh_cont hk (g 0)⟩
  exact h2.comp contDiff_fst

include hk in
theorem prs_per (g : H4) (x y : ℝ) : prs k g x (y + 2 * Real.pi / k) = prs k g x y := by unfold prs; rw [ev_per hk]

/-! ### the right-hand sides in physical space -/

theorem gg_ph (h1 : C2b F F1 F2) (h2 : C2b F1 F2 F3) {w : H4} (hw : cH w = w) (x y : ℝ) :
    (ph k (gg hk F F1 F2 F3 w 0) x y).re = -(F1 x * fd k w 3 x y) - (F x + fd k w 3 x y) * (fx k w 3 x y - fy k w 2 x y) - fd k w 0 x y * fx k w 0 x y - fd k w 1 x y * fy k w 0 x y ∧
    (ph k (gg hk F F1 F2 F3 w 1) x y).re = F1 x * fd k w 2 x y + (fx k w 3 x y - fy k w 2 x y) * fd k w 2 x y - fd k w 0 x y * fx k w 1 x y - fd k w 1 x y * fy k w 1 x y ∧
    (ph k (gg hk F F1 F2 F3 w 2) x y).re = (F x + fd k w 3 x y) * fy k w 0 x y + fd k w 0 x y * fy k w 3 x y - fy k w 1 x y * fd k w 2 x y - fd k w 1 x y * fy k w 2 x y ∧
    (ph k (gg hk F F1 F2 F3 w 3) x y).re = -(F1 x * fd k w 0 x y) - (F x + fd k w 3 x y) * fx k w 0 x y - fd k w 0 x y * fx k w 3 x y + fx k w 1 x y * fd k w 2 x y + fd k w 1 x y * fx k w 2 x y := by
  have hS : ∀ i, ph k (cS0 k i w) x y = (fd k w i x y : ℂ) := fun i => by rw [ph_S, fd_c hw]
  have hX : ∀ i, ph k (cX k i w) x y = (fx k w i x y : ℂ) := fun i => by rw [ph_X, fx_c hw]
  have hY : ∀ i, ph k (cY k i w) x y = (fy k w i x y : ℂ) := fun i => by rw [ph_Y, fy_c hw]
  have hJ : ph k (cJ k w) x y = ((fx k w 3 x y - fy k w 2 x y : ℝ) : ℂ) := by
    rw [show cJ k w = cX k 3 w - cY k 2 w from rfl, ph_sub hk, hX, hY]; push_cast; rfl
  have hg : ∀ i, gg hk F F1 F2 F3 w i = LL k F F1 F2 F3 w i + Bi hk i w w := fun i => by rw [← BB_apply]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hg, Bi_0, show LL k F F1 F2 F3 w 0 = -(TH k F1 F2 F3 (cS0 k 3 w)) - TH k F F1 F2 (cJ k w) from rfl]
    simp only [ph_add hk, ph_sub hk, ph_neg, ph_cv, ph_TH hk h1, ph_TH hk h2, hS, hX, hY, hJ]
    norm_cast; ring
  · rw [hg, Bi_1, show LL k F F1 F2 F3 w 1 = TH k F1 F2 F3 (cS0 k 2 w) from rfl]
    simp only [ph_add hk, ph_sub hk, ph_neg, ph_cv, ph_TH hk h1, ph_TH hk h2, hS, hX, hY, hJ]
    norm_cast; ring
  · rw [hg, Bi_2, show LL k F F1 F2 F3 w 2 = TH k F F1 F2 (cY k 0 w) from rfl]
    simp only [ph_add hk, ph_sub hk, ph_neg, ph_cv, ph_TH hk h1, ph_TH hk h2, hS, hX, hY, hJ]
    norm_cast; ring
  · rw [hg, Bi_3, show LL k F F1 F2 F3 w 3 = -(TH k F1 F2 F3 (cS0 k 0 w)) - TH k F F1 F2 (cX k 0 w) from rfl]
    simp only [ph_add hk, ph_sub hk, ph_neg, ph_cv, ph_TH hk h1, ph_TH hk h2, hS, hX, hY, hJ]
    norm_cast; ring

end

end Tearing
