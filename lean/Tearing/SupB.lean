import Tearing.SupA
import Tearing.VLd

/-! # Lemma 9.1: the variational characterization of the viscous layer constant, with cut-off -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace Tearing

noncomputable section

def sT2 (t : ℝ) : ℝ := deriv sT' t
theorem sT'_deriv (t : ℝ) : HasDerivAt sT' (sT2 t) t := by
  have h : ContDiff ℝ 1 (deriv Real.smoothTransition) := ((contDiff_succ_iff_deriv (n := 1)).1 (Real.smoothTransition.contDiff (n := 1 + 1))).2.2
  exact (h.differentiable (by norm_num) t).hasDerivAt
theorem sT2_cont : Continuous sT2 := by
  have h : ContDiff ℝ 1 (deriv Real.smoothTransition) := ((contDiff_succ_iff_deriv (n := 1)).1 (Real.smoothTransition.contDiff (n := 1 + 1))).2.2
  exact h.continuous_deriv le_rfl

theorem sT2_out {t : ℝ} (h : t < 0 ∨ 1 < t) : sT2 t = 0 := by
  have : sT' =ᶠ[𝓝 t] fun _ => 0 := by
    rcases h with h | h
    · filter_upwards [Iio_mem_nhds h] with y hy using sT'_out (Or.inl hy)
    · filter_upwards [Ioi_mem_nhds h] with y hy using sT'_out (Or.inr hy)
  unfold sT2; rw [this.deriv_eq, deriv_const]

theorem sT2_bdd : ∃ M, 0 < M ∧ ∀ t, |sT2 t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn sT2_cont.continuousOn
  refine ⟨max M 1, lt_max_of_lt_right one_pos, fun t => ?_⟩
  by_cases h : t ∈ Icc (0:ℝ) 1
  · exact (hM t h).trans (le_max_left _ _)
  · rw [sT2_out (by by_contra hh; push Not at hh; exact h ⟨hh.1, hh.2⟩), abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

def thR2 (R X : ℝ) : ℝ := sT2 (2 - X / R) / R ^ 2
theorem thR'_deriv (R X : ℝ) : HasDerivAt (thR' R) (thR2 R X) X := by
  have h1 : HasDerivAt (fun X : ℝ => 2 - X / R) (-(1 / R)) X := ((hasDerivAt_id X).div_const R).const_sub 2
  have := (((sT'_deriv (2 - X / R)).comp X h1).div_const R).fun_neg
  exact this.congr_deriv (by unfold thR2; ring)
theorem thR2_cont (R : ℝ) : Continuous (thR2 R) := (sT2_cont.comp (continuous_const.sub (continuous_id.div_const R))).div_const _
theorem thR2_out {R X : ℝ} (hR : 0 < R) (h : X < R) : thR2 R X = 0 := by
  unfold thR2; rw [sT2_out (Or.inr (by have : X / R < 1 := (div_lt_one hR).2 h
                                       linarith))]; simp
theorem thR2_le {M R X : ℝ} (hM : ∀ t, |sT2 t| ≤ M) (hR : 0 < R) (hX : 0 < X) : |thR2 R X| ≤ 4 * M / X ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  by_cases h : X ≤ 2 * R
  · unfold thR2; rw [abs_div, abs_of_pos (by positivity : 0 < R ^ 2), div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := hM (2 - X / R)
    have h2 : X ^ 2 ≤ 4 * R ^ 2 := by nlinarith
    calc _ ≤ M * (4 * R ^ 2) := by gcongr
      _ = _ := by ring
  · push Not at h
    unfold thR2; rw [sT2_out (Or.inl (by have : 2 < X / R := (lt_div_iff₀ hR).2 h
                                         linarith))]
    simp; positivity

/-! ### The variational problem -/

/-- a function `v ∈ H²_loc[0,∞)`, `v(0) = 0`, given by `v'(0) = a` and `v'' = h`, with `∫(|v''|² + |1 - Xv|²) < ∞` -/
structure LayW where
  a : ℂ
  h : ℝ → ℂ
  hh : MemLp h 2 μp
  hw : MemLp (fun X : ℝ => (1 : ℂ) - X * ∫ t in (0:ℝ)..X, (a + ∫ s in (0:ℝ)..t, h s)) 2 μp

def LayW.v (U : LayW) (X : ℝ) : ℂ := ∫ t in (0:ℝ)..X, (U.a + ∫ s in (0:ℝ)..t, U.h s)

/-- `∫(|v''|² + |1 - Xv|²) dX` -/
def JCv (U : LayW) : ℝ := ∫ X in Ioi (0:ℝ), (‖U.h X‖ ^ 2 + ‖(1 : ℂ) - X * U.v X‖ ^ 2)

theorem vv_mem : MemLp (fun X => (vv2 X : ℂ)) 2 μp ∧ MemLp (fun X => (vq X : ℂ)) 2 μp := by
  have h : ∀ (f : ℝ → ℝ) (K : ℝ) (n : ℕ), 1 ≤ n → 0 < K → (∀ X, 0 ≤ X → |f X| ≤ K / (1 + X) ^ n) → ∀ X, 0 ≤ X → (1 + X) * |f X| ≤ K := fun f K n hn hK hf X hX => by
    have h1 := hf X hX
    have h2 : 1 + X ≤ (1 + X) ^ n := le_self_pow₀ (by linarith) (by omega)
    rw [le_div_iff₀ (by positivity)] at h1
    calc _ ≤ (1 + X) ^ n * |f X| := by gcongr
      _ ≤ _ := by linarith
  obtain ⟨K1, k1, h1⟩ := vv2_decay
  obtain ⟨K2, k2, h2⟩ := vq_decay
  exact ⟨memLp_of_bound vv2_cont (h _ _ 3 (by norm_num) k1 h1), memLp_of_bound vq_cont (h _ _ 6 (by norm_num) k2 h2)⟩

theorem vv1_cast (X : ℝ) : (vv1 X : ℂ) = vv1 0 + ∫ t in (0:ℝ)..X, (vv2 t : ℂ) := prim_cast vv_d1 vv2_cont X
theorem vv_cast (X : ℝ) : (vv X : ℂ) = ∫ t in (0:ℝ)..X, (vv1 t : ℂ) := by
  have := prim_cast vv_d0 vv1_cont X; rwa [vv_zero, Complex.ofReal_zero, zero_add] at this

theorem prim_cont {b : ℝ → ℂ} (hb : MemLp b 2 μp) (a : ℂ) {R : ℝ} (hR : 0 ≤ R) : ContinuousOn (fun t => a + ∫ s in (0:ℝ)..t, b s) (uIcc 0 R) :=
  continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' (intInt_of_memLp hb le_rfl hR) left_mem_uIcc)

theorem layv_cross {b : ℝ → ℂ} (hb : MemLp b 2 μp) (a : ℂ) (hw : MemLp (fun X : ℝ => (X : ℂ) * ∫ t in (0:ℝ)..X, (a + ∫ s in (0:ℝ)..t, b s)) 2 μp) :
    IntegrableOn (fun X : ℝ => (vv2 X : ℂ) * b X - vq X * (X * ∫ t in (0:ℝ)..X, (a + ∫ s in (0:ℝ)..t, b s))) (Ioi 0) ∧
    ∫ X in Ioi (0:ℝ), ((vv2 X : ℂ) * b X - vq X * (X * ∫ t in (0:ℝ)..X, (a + ∫ s in (0:ℝ)..t, b s))) = 0 := by
  obtain ⟨m1, m2⟩ := vv_mem
  have hi : IntegrableOn (fun X : ℝ => (vv2 X : ℂ) * b X - vq X * (X * ∫ t in (0:ℝ)..X, (a + ∫ s in (0:ℝ)..t, b s))) (Ioi 0) :=
    (m1.integrable_mul hb).sub (m2.integrable_mul hw)
  refine ⟨hi, tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id) ?_⟩
  have cq : Continuous fun X => X * vq X := continuous_id.mul vq_cont
  have hR : ∀ R, 0 ≤ R → ∫ X in (0:ℝ)..R, ((vv2 X : ℂ) * b X - vq X * (X * ∫ t in (0:ℝ)..X, (a + ∫ s in (0:ℝ)..t, b s))) =
      vv2 R * (a + ∫ s in (0:ℝ)..R, b s) - vv3 R * ∫ t in (0:ℝ)..R, (a + ∫ s in (0:ℝ)..t, b s) := by
    intro R hR
    have ib := intInt_of_memLp hb le_rfl hR
    have cd := prim_cont hb a hR
    have id' : IntervalIntegrable (fun t => a + ∫ s in (0:ℝ)..t, b s) volume 0 R := cd.intervalIntegrable
    have e2 := prim_cast vv_d2 vv3_cont
    have e3 := prim_cast vv_d3 cq
    have p1 := prim_mul hR ((Complex.continuous_ofReal.comp vv3_cont).intervalIntegrable 0 R) ib (vv2 0 : ℂ) a
    have p2 := prim_mul hR ((Complex.continuous_ofReal.comp cq).intervalIntegrable 0 R) id' (vv3 0 : ℂ) 0
    simp only [Function.comp] at p1 p2
    simp_rw [← e2] at p1
    simp_rw [← e3] at p2
    simp only [zero_add, mul_zero, vv2_zero, Complex.ofReal_zero, zero_mul] at p1 p2
    have cdd : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, (a + ∫ s in (0:ℝ)..t, b s)) (uIcc 0 R) :=
      intervalIntegral.continuousOn_primitive_interval' id' left_mem_uIcc
    have c3 : Continuous fun X => (vv3 X : ℂ) := Complex.continuous_ofReal.comp vv3_cont
    have c2 : Continuous fun X => (vv2 X : ℂ) := Complex.continuous_ofReal.comp vv2_cont
    have q1 : IntervalIntegrable (fun x => (vv3 x : ℂ) * (a + ∫ t in (0:ℝ)..x, b t) + vv2 x * b x) volume 0 R :=
      (c3.continuousOn.mul cd).intervalIntegrable.add (ib.continuousOn_mul c2.continuousOn)
    have q2 : IntervalIntegrable (fun x => ((x * vq x : ℝ) : ℂ) * (∫ t in (0:ℝ)..x, (a + ∫ s in (0:ℝ)..t, b s)) + vv3 x * (a + ∫ s in (0:ℝ)..x, b s)) volume 0 R :=
      ((Complex.continuous_ofReal.comp cq).continuousOn.mul cdd).intervalIntegrable.add (c3.continuousOn.mul cd).intervalIntegrable
    rw [p1, p2, ← intervalIntegral.integral_sub q1 q2]
    apply intervalIntegral.integral_congr
    intro X _
    simp only; push_cast; ring
  obtain ⟨K2, k2, h2⟩ := vv2_decay
  obtain ⟨K3, k3, h3⟩ := vv3_decay
  set N := ‖a‖ + √(∫ x in Ioi (0:ℝ), ‖b x‖ ^ 2) with hN
  have hN0 : 0 ≤ N := by positivity
  have t0 : Tendsto (fun R : ℝ => ((K2 + K3) * N) / (1 + R)) atTop (𝓝 0) :=
    (tendsto_const_nhds).div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  refine squeeze_zero_norm' ?_ t0
  filter_upwards [eventually_ge_atTop 0] with R hR0
  have hR1 : 1 ≤ 1 + R := by linarith
  simp only [id]
  rw [hR R hR0]
  have g1 := prim_growth hb a hR0
  have g2 : ‖∫ t in (0:ℝ)..R, (a + ∫ s in (0:ℝ)..t, b s)‖ ≤ N * (1 + R) * R := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := R) (f := fun t => a + ∫ s in (0:ℝ)..t, b s) (C := N * (1 + R)) (fun t ht => by
      rw [uIoc_of_le hR0] at ht
      exact (prim_growth hb a ht.1.le).trans (by rw [← hN]; gcongr; exact ht.2))
    rwa [sub_zero, abs_of_nonneg hR0] at this
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ K2 / (1 + R) ^ 3 * (N * (1 + R)) + K3 / (1 + R) ^ 4 * (N * (1 + R) * (1 + R)) := by
        gcongr
        · exact h2 R hR0
        · exact h3 R hR0
        · exact g2.trans (by gcongr; linarith)
    _ = (K2 + K3) * N / (1 + R) ^ 2 := by field_simp
    _ ≤ _ := by gcongr; exact le_self_pow₀ hR1 (by norm_num)

/-- `∫(v''² + q²) = C_v` -/
theorem layv_self : ∫ X in Ioi (0:ℝ), (vv2 X ^ 2 + vq X ^ 2) = Cv := by
  obtain ⟨m1, m2⟩ := vv_mem
  have hX : Tendsto (fun R : ℝ => ∫ X in (0:ℝ)..R, (vv2 X ^ 2 - vq X * (X * vv X))) atTop (𝓝 0) := by
    have hR : ∀ R, ∫ X in (0:ℝ)..R, (vv2 X ^ 2 - vq X * (X * vv X)) = vv2 R * vv1 R - vv3 R * vv R := fun R => by
      have hd : ∀ X ∈ uIcc 0 R, HasDerivAt (fun X => vv2 X * vv1 X - vv3 X * vv X) (vv2 X ^ 2 - vq X * (X * vv X)) X := fun X _ =>
        (((vv_d2 X).fun_mul (vv_d1 X)).fun_sub ((vv_d3 X).fun_mul (vv_d0 X))).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd, vv_zero, vv2_zero, mul_zero, zero_mul, sub_zero, sub_zero]
      exact ((vv2_cont.pow 2).sub (vq_cont.mul (continuous_id.mul vv_cont))).intervalIntegrable _ _
    simp_rw [hR]
    obtain ⟨K0, k0, h0⟩ := vv_decay
    obtain ⟨K1, k1, h1⟩ := vv1_decay
    obtain ⟨K2, k2, h2⟩ := vv2_decay
    obtain ⟨K3, k3, h3⟩ := vv3_decay
    have t0 : Tendsto (fun R : ℝ => (K2 * K1 + K3 * K0) / (1 + R)) atTop (𝓝 0) :=
      (tendsto_const_nhds).div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    refine squeeze_zero_norm' ?_ t0
    filter_upwards [eventually_ge_atTop 0] with R hR0
    have hR1 : 1 ≤ 1 + R := by linarith
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    calc _ ≤ K2 / (1 + R) ^ 3 * (K1 / (1 + R) ^ 2) + K3 / (1 + R) ^ 4 * (K0 / (1 + R) ^ 1) :=
          add_le_add (mul_le_mul (h2 R hR0) (h1 R hR0) (abs_nonneg _) (by positivity)) (mul_le_mul (h3 R hR0) (h0 R hR0) (abs_nonneg _) (by positivity))
      _ = (K2 * K1 + K3 * K0) / (1 + R) ^ 5 := by field_simp
      _ ≤ _ := by gcongr; exact le_self_pow₀ hR1 (by norm_num)
  have i0 : IntegrableOn (fun X => vv2 X ^ 2 + vq X ^ 2) (Ioi 0) := by
    refine ((sq_intA m1).add (sq_intA m2)).congr (Eventually.of_forall fun X => ?_)
    simp only [Pi.add_apply]; rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have i2 : IntegrableOn vq (Ioi 0) := vq_int.integrableOn
  have i1 : IntegrableOn (fun X => vv2 X ^ 2 - vq X * (X * vv X)) (Ioi 0) := by
    refine (i0.sub i2).congr (Eventually.of_forall fun X => ?_)
    simp only [Pi.sub_apply]; rw [vq_eq]; ring
  have h1 := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 i1 tendsto_id) hX
  have h2 : ∫ X in Ioi (0:ℝ), (vv2 X ^ 2 - vq X * (X * vv X)) = (∫ X in Ioi (0:ℝ), (vv2 X ^ 2 + vq X ^ 2)) - ∫ X in Ioi (0:ℝ), vq X := by
    rw [← integral_sub i0 i2]
    apply integral_congr_ae; refine Eventually.of_forall fun X => ?_
    simp only; rw [vq_eq]; ring
  rw [h1, vq_integral] at h2; linarith

/-- exact expansion about the minimiser -/
theorem JCv_eq (U : LayW) : JCv U = Cv + ∫ X in Ioi (0:ℝ), (‖U.h X - vv2 X‖ ^ 2 + ‖(X : ℂ) * (U.v X - vv X)‖ ^ 2) := by
  obtain ⟨m1, m2⟩ := vv_mem
  have mb : MemLp (fun X => U.h X - vv2 X) 2 μp := U.hh.sub m1
  have ev : ∀ X, 0 ≤ X → ∫ t in (0:ℝ)..X, ((U.a - vv1 0) + ∫ s in (0:ℝ)..t, (U.h s - vv2 s)) = U.v X - vv X := fun X hX => by
    have e1 : ∀ t ∈ uIcc 0 X, (U.a - vv1 0) + ∫ s in (0:ℝ)..t, (U.h s - vv2 s) = (U.a + ∫ s in (0:ℝ)..t, U.h s) - vv1 t := fun t ht => by
      rw [uIcc_of_le hX] at ht
      rw [vv1_cast t, intervalIntegral.integral_sub (intInt_of_memLp U.hh le_rfl ht.1) (intInt_of_memLp m1 le_rfl ht.1)]; ring
    rw [intervalIntegral.integral_congr e1, vv_cast]
    exact intervalIntegral.integral_sub (prim_cont U.hh U.a hX).intervalIntegrable (Complex.continuous_ofReal.comp vv1_cont).continuousOn.intervalIntegrable
  have mw : MemLp (fun X : ℝ => (X : ℂ) * ∫ t in (0:ℝ)..X, ((U.a - vv1 0) + ∫ s in (0:ℝ)..t, (U.h s - vv2 s))) 2 μp := by
    refine (memLp_congr_ae (ae_μp fun X hX => ?_)).1 (m2.sub U.hw)
    simp only [Pi.sub_apply]
    rw [ev X hX.le, vq_eq]; unfold LayW.v; push_cast; ring
  obtain ⟨c1, c2⟩ := layv_cross mb _ mw
  have mw' : MemLp (fun X : ℝ => (X : ℂ) * (U.v X - vv X)) 2 μp := (memLp_congr_ae (ae_μp fun X hX => by rw [ev X hX.le])).1 mw
  have i1 : IntegrableOn (fun X => vv2 X ^ 2 + vq X ^ 2) (Ioi 0) := by
    refine ((sq_intA m1).add (sq_intA m2)).congr (Eventually.of_forall fun X => ?_)
    simp only [Pi.add_apply]; rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have i3 := (sq_intA mb).add (sq_intA mw')
  have key : ∀ X > 0, ‖U.h X‖ ^ 2 + ‖(1 : ℂ) - X * U.v X‖ ^ 2 = (vv2 X ^ 2 + vq X ^ 2) +
      (2 * ((vv2 X : ℂ) * (U.h X - vv2 X) - vq X * (X * ∫ t in (0:ℝ)..X, ((U.a - vv1 0) + ∫ s in (0:ℝ)..t, (U.h s - vv2 s)))).re) +
      (‖U.h X - vv2 X‖ ^ 2 + ‖(X : ℂ) * (U.v X - vv X)‖ ^ 2) := fun X hX => by
    rw [ev X hX.le, vq_eq]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.one_re, Complex.one_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  unfold JCv
  rw [setIntegral_congr_fun measurableSet_Ioi (fun X (hX : X ∈ Ioi (0:ℝ)) => key X hX)]
  refine (integral_add (i1.add (c1.re.const_mul 2)) i3).trans ?_
  congr 1
  refine (integral_add i1 (c1.re.const_mul 2)).trans ?_
  rw [layv_self, integral_const_mul]
  have := integral_re c1
  rw [c2] at this
  simp only [RCLike.re_to_complex, Complex.zero_re] at this
  simp only [RCLike.re_to_complex]
  rw [this, mul_zero, add_zero]

/-! ### The cut-off function `v + (1-θ_R) q/X` -/

def vq1 (X : ℝ) : ℝ := -vv X - X * vv1 X
def vq2 (X : ℝ) : ℝ := -2 * vv1 X - X * vv2 X
theorem vq_d (X : ℝ) : HasDerivAt vq (vq1 X) X := by
  have e : vq = fun x => 1 - x * vv x := funext vq_eq
  rw [e]; exact (((hasDerivAt_id' X).fun_mul (vv_d0 X)).const_sub 1).congr_deriv (by unfold vq1; ring)
theorem vq1_d (X : ℝ) : HasDerivAt vq1 (vq2 X) X :=
  ((vv_d0 X).fun_neg.fun_sub ((hasDerivAt_id' X).fun_mul (vv_d1 X))).congr_deriv (by unfold vq2; ring)

def wc (R X : ℝ) : ℝ := vv X + (1 - thR R X) * (vq X / X)
def wc1 (R X : ℝ) : ℝ := vv1 X + (-thR' R X * (vq X / X) + (1 - thR R X) * (vq1 X / X - vq X / X ^ 2))
def wc2 (R X : ℝ) : ℝ := vv2 X + (-thR2 R X * (vq X / X) - 2 * thR' R X * (vq1 X / X - vq X / X ^ 2) +
  (1 - thR R X) * (vq2 X / X - 2 * vq1 X / X ^ 2 + 2 * vq X / X ^ 3))

theorem wc_near {R X : ℝ} (hR : 0 < R) (h : X < R) : wc R X = vv X ∧ wc1 R X = vv1 X ∧ wc2 R X = vv2 X := by
  unfold wc wc1 wc2; rw [thR_one hR h.le, thR'_out hR h, thR2_out hR h]; refine ⟨by ring, by ring, by ring⟩

theorem wc_deriv {R : ℝ} (hR : 0 < R) (X : ℝ) : HasDerivAt (wc R) (wc1 R X) X ∧ HasDerivAt (wc1 R) (wc2 R X) X := by
  rcases lt_or_ge X R with h | h
  · rw [(wc_near hR h).2.1, (wc_near hR h).2.2]
    exact ⟨(vv_d0 X).congr_of_eventuallyEq (by filter_upwards [Iio_mem_nhds h] with Y hY using (wc_near hR hY).1),
      (vv_d1 X).congr_of_eventuallyEq (by filter_upwards [Iio_mem_nhds h] with Y hY using (wc_near hR hY).2.1)⟩
  · have hX : 0 < X := hR.trans_le h
    have hX2 : X ^ 2 ≠ 0 := by positivity
    have g0 := (vq_d X).fun_div (hasDerivAt_id' X) hX.ne'
    have g1 := (vq1_d X).fun_div (hasDerivAt_id' X) hX.ne'
    have g2 := (vq_d X).fun_div (hasDerivAt_pow 2 X) hX2
    have t0 := (thR_deriv R X).const_sub 1
    have t1 := (thR'_deriv R X).fun_neg
    constructor
    · exact ((vv_d0 X).fun_add (t0.fun_mul g0)).congr_deriv (by unfold wc1; field_simp)
    · refine ((vv_d1 X).fun_add ((t1.fun_mul g0).fun_add (t0.fun_mul (g1.fun_sub g2)))).congr_deriv ?_
      unfold wc2; push_cast; field_simp; ring

theorem wc_eq {R X : ℝ} (hX : 0 < X) : 1 - X * wc R X = thR R X * vq X := by
  have := vq_eq X
  unfold wc; field_simp; rw [this]; ring

theorem wc2_dev : ∃ K, 0 < K ∧ ∀ R ≥ 1, ∀ X > 0, |wc2 R X - vv2 X| ≤ (Ici R).indicator (fun _ => K / X ^ 2) X := by
  obtain ⟨M, hM, hM'⟩ := sT'_bdd
  obtain ⟨N, hN, hN'⟩ := sT2_bdd
  obtain ⟨A0, k0, h0⟩ := vv_decay
  obtain ⟨A1, k1, h1⟩ := vv1_decay
  obtain ⟨A2, k2, h2⟩ := vv2_decay
  obtain ⟨A3, k3, h3⟩ := vq_decay
  refine ⟨4 * N * A3 + 4 * M * (A0 + A1 + A3) + (2 * A1 + A2 + 2 * (A0 + A1) + 2 * A3), by positivity, fun R hR X hX => ?_⟩
  have hR0 : 0 < R := by linarith
  by_cases h : R ≤ X
  · rw [indicator_of_mem (mem_Ici.2 h)]
    have hX1 : 1 ≤ X := hR.trans h
    have pw : ∀ (n : ℕ) (A : ℝ), 0 < A → A / (1 + X) ^ n ≤ A / X ^ n := fun n A hA => by gcongr; linarith
    have a0 : |vv X| ≤ A0 / X := by have := (h0 X hX.le).trans (pw 1 A0 k0); rwa [pow_one] at this
    have a1 : |vv1 X| ≤ A1 / X ^ 2 := (h1 X hX.le).trans (pw 2 A1 k1)
    have a2 : |vv2 X| ≤ A2 / X ^ 3 := (h2 X hX.le).trans (pw 3 A2 k2)
    have a3 : |vq X| ≤ A3 := (h3 X hX.le).trans (div_le_self k3.le (one_le_pow₀ (by linarith)))
    have a3' : |vq X| ≤ A3 / X := by
      refine (h3 X hX.le).trans ((pw 6 A3 k3).trans ?_)
      gcongr; exact le_self_pow₀ hX1 (by norm_num)
    have b1 : |vq1 X| ≤ (A0 + A1) / X := by
      unfold vq1
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos hX]
      calc _ ≤ A0 / X + X * (A1 / X ^ 2) := by gcongr
        _ = _ := by field_simp
    have b2 : |vq2 X| ≤ (2 * A1 + A2) / X ^ 2 := by
      unfold vq2
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hX, abs_neg, abs_two]
      calc _ ≤ 2 * (A1 / X ^ 2) + X * (A2 / X ^ 3) := by gcongr
        _ = _ := by field_simp
    have d1 := thR'_le hM' hR0 hX
    have d2 := thR2_le hN' hR0 hX
    obtain ⟨c1, c2⟩ := thR_mem R X
    have c3 : |1 - thR R X| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have x1 : ∀ (n : ℕ) (A : ℝ), 2 ≤ n → 0 ≤ A → A / X ^ n ≤ A / X ^ 2 := fun n A hn hA => by gcongr
    have f1 : |thR2 R X * (vq X / X)| ≤ 4 * N * A3 / X ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos hX]
      calc _ ≤ 4 * N / X ^ 2 * (A3 / X) := by gcongr
        _ ≤ 4 * N / X ^ 2 * A3 := by gcongr; exact div_le_self k3.le hX1
        _ = _ := by ring
    have f2 : |vq1 X / X - vq X / X ^ 2| ≤ (A0 + A1 + A3) / X ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_div, abs_of_pos hX, abs_of_pos (by positivity : 0 < X ^ 2)]
      calc _ ≤ (A0 + A1) / X / X + A3 / X ^ 2 := by gcongr
        _ = _ := by field_simp
    have f3 : |2 * thR' R X * (vq1 X / X - vq X / X ^ 2)| ≤ 4 * M * (A0 + A1 + A3) / X ^ 2 := by
      rw [abs_mul, abs_mul, abs_two]
      calc _ ≤ 2 * (2 * M / X) * ((A0 + A1 + A3) / X ^ 2) := by gcongr
        _ ≤ 2 * (2 * M) * ((A0 + A1 + A3) / X ^ 2) := by gcongr; exact div_le_self (by positivity) hX1
        _ = _ := by ring
    have f4 : |vq2 X / X - 2 * vq1 X / X ^ 2 + 2 * vq X / X ^ 3| ≤ (2 * A1 + A2 + 2 * (A0 + A1) + 2 * A3) / X ^ 2 := by
      refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
      rw [abs_div, abs_div, abs_div, abs_mul, abs_mul, abs_two, abs_of_pos hX, abs_of_pos (by positivity : 0 < X ^ 2), abs_of_pos (by positivity : 0 < X ^ 3)]
      calc _ ≤ (2 * A1 + A2) / X ^ 2 / X + 2 * ((A0 + A1) / X) / X ^ 2 + 2 * A3 / X ^ 3 := by gcongr
        _ = (2 * A1 + A2 + 2 * (A0 + A1) + 2 * A3) / X ^ 3 := by field_simp
        _ ≤ _ := x1 3 _ (by norm_num) (by positivity)
    have e : wc2 R X - vv2 X = -(thR2 R X * (vq X / X)) - 2 * thR' R X * (vq1 X / X - vq X / X ^ 2) +
      (1 - thR R X) * (vq2 X / X - 2 * vq1 X / X ^ 2 + 2 * vq X / X ^ 3) := by unfold wc2; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    rw [abs_neg, abs_mul (1 - thR R X)]
    calc _ ≤ 4 * N * A3 / X ^ 2 + 4 * M * (A0 + A1 + A3) / X ^ 2 + 1 * ((2 * A1 + A2 + 2 * (A0 + A1) + 2 * A3) / X ^ 2) := by gcongr
      _ = _ := by ring
  · rw [indicator_of_notMem (by simpa using h)]
    push Not at h
    rw [(wc_near hR0 h).2.2]; simp

theorem wc2_cont {R : ℝ} (hR : 0 < R) : Continuous (wc2 R) := by
  have c1 : Continuous vq1 := vv_cont.neg.sub (continuous_id.mul vv1_cont)
  have c2 : Continuous vq2 := (continuous_const.mul vv1_cont).sub (continuous_id.mul vv2_cont)
  rw [continuous_iff_continuousAt]
  intro X
  rcases lt_or_ge X R with h | h
  · refine vv2_cont.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds h] with Y hY using ((wc_near hR hY).2.2).symm
  · have hX : X ≠ 0 := (hR.trans_le h).ne'
    have i1 : ContinuousAt (fun X : ℝ => X) X := continuousAt_id
    have q0' : ContinuousAt (fun X => vq X / X) X := vq_cont.continuousAt.div i1 hX
    have q1' : ContinuousAt (fun X => vq1 X / X) X := c1.continuousAt.div i1 hX
    have q2' : ContinuousAt (fun X => vq2 X / X) X := c2.continuousAt.div i1 hX
    have r1 : ContinuousAt (fun X => vq X / X ^ 2) X := vq_cont.continuousAt.div (i1.pow 2) (pow_ne_zero 2 hX)
    have r2 : ContinuousAt (fun X => 2 * vq1 X / X ^ 2) X := (continuous_const.mul c1).continuousAt.div (i1.pow 2) (pow_ne_zero 2 hX)
    have r3 : ContinuousAt (fun X => 2 * vq X / X ^ 3) X := (continuous_const.mul vq_cont).continuousAt.div (i1.pow 3) (pow_ne_zero 3 hX)
    unfold wc2
    exact vv2_cont.continuousAt.add ((((thR2_cont R).neg.continuousAt.mul q0').sub ((continuous_const.mul (thR'_cont R)).continuousAt.mul (q1'.sub r1))).add
      ((continuous_const.sub (thR_cont R)).continuousAt.mul ((q2'.sub r2).add r3)))

theorem wc_cast {R : ℝ} (hR : 0 < R) (X : ℝ) : (wc R X : ℂ) = ∫ t in (0:ℝ)..X, ((vv1 0 : ℂ) + ∫ s in (0:ℝ)..t, (wc2 R s : ℂ)) := by
  have c1 : Continuous (wc1 R) := continuous_iff_continuousAt.2 fun X => (wc_deriv hR X).2.continuousAt
  have h1 : ∀ t, (wc1 R t : ℂ) = vv1 0 + ∫ s in (0:ℝ)..t, (wc2 R s : ℂ) := fun t => by
    have := prim_cast (fun x => (wc_deriv hR x).2) (wc2_cont hR) t
    rwa [(wc_near hR hR).2.1] at this
  have := prim_cast (fun x => (wc_deriv hR x).1) c1 X
  rw [(wc_near hR hR).1, vv_zero, Complex.ofReal_zero, zero_add] at this
  simp_rw [h1] at this; exact this

/-- **Lemma 9.1**: `I_v/2 = π 6^{2/3} Γ(5/6)/(2Γ(1/6))` is the minimum of `∫(|v''|² + |1-Xv|²)` over `v ∈ H²_loc[0,∞)`, `v(0) = 0`, and the
limit of the values on functions with `Xv = 1` for large `X`. -/
theorem Lem91 : IsLeast (range JCv) (Real.pi * 6 ^ (2/3:ℝ) * Real.Gamma (5/6) / Real.Gamma (1/6) / 2) ∧
    ∀ ε > 0, ∃ U : LayW, (∃ X0, ∀ X ≥ X0, X * U.v X = 1) ∧ JCv U ≤ Real.pi * 6 ^ (2/3:ℝ) * Real.Gamma (5/6) / Real.Gamma (1/6) / 2 + ε := by
  change IsLeast (range JCv) Cv ∧ ∀ ε > 0, ∃ U : LayW, (∃ X0, ∀ X ≥ X0, X * U.v X = 1) ∧ JCv U ≤ Cv + ε
  obtain ⟨m1, m2⟩ := vv_mem
  refine ⟨⟨?_, ?_⟩, fun ε hε => ?_⟩
  · have e0 : ∀ X : ℝ, (∫ t in (0:ℝ)..X, ((vv1 0 : ℂ) + ∫ s in (0:ℝ)..t, (vv2 s : ℂ))) = vv X := fun X => by
      rw [vv_cast]; simp_rw [← vv1_cast]
    have e : ∀ X : ℝ, (1 : ℂ) - X * ∫ t in (0:ℝ)..X, ((vv1 0 : ℂ) + ∫ s in (0:ℝ)..t, (vv2 s : ℂ)) = vq X := fun X => by rw [e0, vq_eq]; push_cast; ring
    refine ⟨⟨vv1 0, fun X => vv2 X, m1, by simp_rw [e]; exact m2⟩, ?_⟩
    rw [JCv_eq]
    have : ∀ X : ℝ, LayW.v ⟨vv1 0, fun X => vv2 X, m1, by simp_rw [e]; exact m2⟩ X = vv X := e0
    simp [this]
  · rintro _ ⟨U, rfl⟩
    rw [JCv_eq]
    have : 0 ≤ ∫ X in Ioi (0:ℝ), (‖U.h X - vv2 X‖ ^ 2 + ‖(X : ℂ) * (U.v X - vv X)‖ ^ 2) := integral_nonneg fun X => by positivity
    linarith
  · obtain ⟨K1, hK1, h1⟩ := wc2_dev
    obtain ⟨K2, hK2, h2'⟩ := vq_decay
    have h2 : ∀ X > 0, |vq X| ≤ K2 / X ^ 2 := fun X hX => (h2' X hX.le).trans (by
      gcongr
      calc X ^ 2 ≤ (1 + X) ^ 2 := by gcongr; linarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num))
    set R := max 1 ((K1 ^ 2 + K2 ^ 2) / ε) with hR
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR0 : 0 < R := by linarith
    have hRε : (K1 ^ 2 + K2 ^ 2) ≤ ε * R := by have := le_max_right 1 ((K1 ^ 2 + K2 ^ 2) / ε); rw [← hR, div_le_iff₀ hε] at this; linarith
    obtain ⟨i1, j1⟩ := tail_sq K1 hR0
    obtain ⟨i2, j2⟩ := tail_sq K2 hR0
    have d1 : ∀ X : ℝ, X > 0 → ‖(wc2 R X : ℂ) - vv2 X‖ ^ 2 ≤ (Ici R).indicator (fun X : ℝ => (K1 / X ^ 2) ^ 2) X := fun X hX => by
      have := h1 R hR1 X hX
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      by_cases h : X ∈ Ici R
      · rw [indicator_of_mem h] at this ⊢; gcongr
      · rw [indicator_of_notMem h] at this ⊢
        have := le_antisymm this (abs_nonneg _); rw [this]; norm_num
    have d2 : ∀ X : ℝ, X > 0 → ‖(X : ℂ) * (wc R X - vv X)‖ ^ 2 ≤ (Ici R).indicator (fun X : ℝ => (K2 / X ^ 2) ^ 2) X := fun X hX => by
      have e : (X : ℂ) * (wc R X - vv X) = (((1 - thR R X) * vq X : ℝ) : ℂ) := by
        have : X * (wc R X - vv X) = (1 - thR R X) * vq X := by unfold wc; field_simp; ring
        rw [← this]; push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      by_cases h : X ∈ Ici R
      · rw [indicator_of_mem h]
        obtain ⟨b1, b2⟩ := thR_mem R X
        have : |(1 - thR R X) * vq X| ≤ 1 * (K2 / X ^ 2) := by
          rw [abs_mul]; gcongr
          · rw [abs_le]; constructor <;> linarith
          · exact h2 X hX
        rw [one_mul] at this; gcongr
      · rw [indicator_of_notMem h, thR_one hR0 (le_of_lt (by simpa using h))]; simp
    have cc := (Complex.continuous_ofReal.comp (wc2_cont hR0)).sub (Complex.continuous_ofReal.comp vv2_cont)
    have mdev : MemLp (fun X => (wc2 R X : ℂ) - vv2 X) 2 μp := by
      refine (memLp_two_iff_integrable_sq_norm cc.aestronglyMeasurable).2 ?_
      refine Integrable.mono' i1 (cc.norm.pow 2).aestronglyMeasurable (ae_μp fun X hX => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact d1 X hX
    have mq : MemLp (fun X => (wc2 R X : ℂ)) 2 μp := by
      refine (memLp_congr_ae (Eventually.of_forall fun X => ?_)).1 (mdev.add m1)
      simp
    have mw : MemLp (fun X : ℝ => (1 : ℂ) - X * ∫ t in (0:ℝ)..X, ((vv1 0 : ℂ) + ∫ s in (0:ℝ)..t, (wc2 R s : ℂ))) 2 μp := by
      have : MemLp (fun X : ℝ => ((thR R X * vq X : ℝ) : ℂ)) 2 μp := by
        refine memLp_of_bound (K := K2) ((thR_cont R).mul vq_cont) fun X hX => ?_
        obtain ⟨b1, b2⟩ := thR_mem R X
        have h3 := h2' X hX
        rw [le_div_iff₀ (by positivity)] at h3
        have h4 : 1 + X ≤ (1 + X) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
        rw [abs_mul, abs_of_nonneg b1]
        calc _ ≤ (1 + X) ^ 6 * (1 * |vq X|) := by gcongr
          _ ≤ _ := by linarith
      refine (memLp_congr_ae (ae_μp fun X hX => ?_)).1 this
      rw [← wc_cast hR0, ← wc_eq hX]; push_cast; ring
    refine ⟨⟨vv1 0, fun X => wc2 R X, mq, mw⟩, ⟨2 * R, fun X hX => ?_⟩, ?_⟩
    · unfold LayW.v; rw [← wc_cast hR0]
      have h5 := wc_eq (R := R) (X := X) (by linarith [hX.le])
      rw [thR_zero hR0 hX] at h5
      have : X * wc R X = 1 := by linarith
      exact_mod_cast this
    · rw [JCv_eq]
      have hv : ∀ X, LayW.v ⟨vv1 0, fun X => wc2 R X, mq, mw⟩ X = wc R X := fun X => (wc_cast hR0 X).symm
      simp only [hv]
      have : ∫ X in Ioi (0:ℝ), (‖(wc2 R X : ℂ) - vv2 X‖ ^ 2 + ‖(X : ℂ) * (wc R X - vv X)‖ ^ 2) ≤ K1 ^ 2 / (3 * R ^ 3) + K2 ^ 2 / (3 * R ^ 3) := by
        rw [← j1, ← j2, ← integral_add i1 i2]
        refine integral_mono_of_nonneg (Eventually.of_forall fun X => by positivity) (i1.add i2) (ae_μp fun X hX => ?_)
        exact add_le_add (d1 X hX) (d2 X hX)
      have h3 : K1 ^ 2 / (3 * R ^ 3) + K2 ^ 2 / (3 * R ^ 3) ≤ ε := by
        rw [← add_div, div_le_iff₀ (by positivity)]
        have : R ≤ 3 * R ^ 3 := by nlinarith [mul_le_mul hR1 hR1 zero_le_one hR0.le, mul_pos hR0 hR0, pow_pos hR0 3]
        exact hRε.trans (by gcongr)
      linarith

end

end Tearing
