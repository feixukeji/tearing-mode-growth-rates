import Tearing.NB17

/-! # Regularity of the unstable mode and the instability -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate ContDiff

namespace Tearing

noncomputable section

variable {k : ℝ} {F F1 F2 F3 : ℝ → ℝ} {ν η : ℝ} {n : ℤ} {lam0 : ℂ} {f f' f'' : Fin 4 → ℝ → ℂ} {q q' : ℝ → ℂ}

/-- from an estimate `|m U| ≤ r Z / L`, `|m| ≥ c₀ L` -/
theorem gain {L c0 r Z : ℝ} {m U : ℂ} (hL : 1 ≤ L) (hc : 0 < c0) (h : c0 * L ≤ ‖m‖) (h1 : ‖m * U‖ ≤ r * Z / L) (hr : 0 ≤ r) (hZ : 0 ≤ Z) : L ^ 2 * ‖U‖ ≤ r * Z / c0 := by
  have hL0 : 0 < L := by linarith
  rw [norm_mul] at h1
  have h2 : c0 * L * ‖U‖ ≤ r * Z / L := (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans h1
  rw [le_div_iff₀ hL0] at h2
  rw [le_div_iff₀ hc]; nlinarith

theorem mem_of_bd {g : ℝ × ℤ → ℂ} (hg : AEStronglyMeasurable g μZ) {A B C D : LG} {a : ℝ} (h : ∀ᵐ p ∂μZ, ‖g p‖ ≤ a * (‖A p‖ + ‖B p‖ + ‖C p‖ + ‖D p‖)) : MemLp g 2 μZ := by
  have h1 : MemLp (fun p => a * (‖A p‖ + ‖B p‖ + ‖C p‖ + ‖D p‖)) 2 μZ :=
    ((((Lp.memLp A).norm.add (Lp.memLp B).norm).add (Lp.memLp C).norm).add (Lp.memLp D).norm).const_mul a
  refine h1.of_le hg ?_
  filter_upwards [h] with p hp
  exact hp.trans (le_abs_self _)

/-- `Λ² Û` for a mode -/
theorem ModeSys.V_ae (M : ModeSys F F1 ν η (((k * n : ℝ) : ℂ) * Complex.I) lam0 f f' f'' q q') (i : Fin 4) :
    ∃ V : LG, ∀ᵐ p ∂μZ, V p = (La k p : ℂ) * emF n (f i) p := by
  have h := emF_two (k := k) (n := n) (M.d1 i) (M.d2 i) (M.m0 i) (M.m1 i) (M.m2 i) (-1)
  set c := ((k * n : ℝ) : ℂ) * Complex.I
  refine ⟨emF n (f i) + (((-1:ℂ) • emF n (f'' i)) + (-1 * c ^ 2) • emF n (f i)), ?_⟩
  filter_upwards [h, Lp.coeFn_add (emF n (f i)) (((-1:ℂ) • emF n (f'' i)) + (-1 * c ^ 2) • emF n (f i)), Lp.coeFn_add ((-1:ℂ) • emF n (f'' i)) ((-1 * c ^ 2) • emF n (f i)),
    Lp.coeFn_smul (-1:ℂ) (emF n (f'' i)), Lp.coeFn_smul (-1 * c ^ 2) (emF n (f i))] with p b1 b2 b3 b4 b5
  rw [b2, Pi.add_apply, b3, Pi.add_apply, b4, b5, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  linear_combination b1

theorem X_ae (h1 : C2b F F1 F2) {g : ℝ → ℂ} (hg : MemLp g 2 volume) {V : LG} (hV : ∀ᵐ p ∂μZ, V p = (La k p : ℂ) * emF n g p) :
    ∀ᵐ p ∂μZ, TH k F F1 F2 V p = (La k p : ℂ) * emF n (fun x => (F x : ℂ) * g x) p := by
  have e : mG μZ (fun p => ((La k p ^ (-1:ℝ) : ℝ) : ℂ)) V = emF n g := by
    apply Lp.ext
    filter_upwards [mG_ae zero_le_one wf_BM V, hV] with p a1 a2
    have hL : (La k p : ℂ) ≠ 0 := by exact_mod_cast (La_pos k p).ne'
    rw [a1, a2, La_inv]; push_cast; field_simp
  have h := TH_wf (k := k) h1 V
  rw [e, emF_mul h1.h0 hg] at h
  filter_upwards [mG_ae zero_le_one wf_BM (TH k F F1 F2 V)] with p a1
  have hL : (La k p : ℂ) ≠ 0 := by exact_mod_cast (La_pos k p).ne'
  rw [h, La_inv] at a1
  rw [a1]; push_cast; field_simp

theorem n_le (n : ℤ) (g : ℝ → ℂ) : ∀ᵐ p ∂μZ, |zy k p| * ‖emF n g p‖ ≤ |k * n| * ‖emF n g p‖ := by
  filter_upwards [emF_zy (n := n) g] with p h
  by_cases h0 : emF n g p = 0
  · rw [h0]; simp
  · rw [show zy k p = k * n by unfold zy; rw [h h0]]

/-- regularity: `Λ⁴ Û ∈ L²` -/
theorem ModeSys.reg (h1 : C2b F F1 F2) (h2 : C2b F1 F2 F3) (hν : 0 < ν) (hη : 0 < η) (hl : 0 < lam0.re)
    (M : ModeSys F F1 ν η (((k * n : ℝ) : ℂ) * Complex.I) lam0 f f' f'' q q') :
    ∀ i, MemLp (fun p => ((La k p ^ 2 : ℝ) : ℂ) * emF n (f i) p) 2 μZ := by
  obtain ⟨Q1, Q2, hS⟩ := M.fourier h1
  choose V hV using M.V_ae
  have X := fun i => X_ae h1 (M.m0 i) (hV i)
  have Y := X_ae h2 (M.m0 2) (hV 2)
  set c0 := min lam0.re (min ν η) with hc0
  have hc : 0 < c0 := lt_min hl (lt_min hν hη)
  have b1 : ∀ p, c0 * La k p ≤ ‖lam0 + ν * (La k p - 1)‖ := fun p => res_lb (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) (La_one k p) hc.le
  have b2 : ∀ p, c0 * La k p ≤ ‖lam0 + η * (La k p - 1)‖ := fun p => res_lb (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)) (La_one k p) hc.le
  -- the projected equations with norms
  have key : ∀ᵐ p ∂μZ, ∀ z0 z2 z3 : ℝ, |zx p| * ‖TH k F F1 F2 (V 3) p‖ ≤ z3 → |zy k p| * ‖TH k F F1 F2 (V 2) p‖ ≤ z2 → |zx p| * ‖TH k F F1 F2 (V 0) p‖ ≤ z0 → |zy k p| * ‖TH k F F1 F2 (V 0) p‖ ≤ z0 →
      ∀ i, La k p ^ 2 * ‖emF n (f i) p‖ ≤ 1 * (z0 + z2 + z3 + ‖TH k F1 F2 F3 (V 2) p‖) / c0 := by
    filter_upwards [hS, X 0, X 2, X 3, Y, ae_ne] with p hp x0 x2 x3 y2 hne z0 z2 z3 l3 l2 l0 l0'
    obtain ⟨e0, e1, eq, dv, -, e2, e3⟩ := hp
    have hL := La_pos k p
    have hL1 := La_one k p
    have hLn : ‖(La k p : ℂ)‖ = La k p := by rw [Complex.norm_real]; exact Real.norm_of_nonneg hL.le
    have hz : zx p ^ 2 + zy k p ^ 2 ≠ 0 := by
      have : zx p ≠ 0 := by unfold zx; have := Real.pi_pos; positivity
      positivity
    obtain ⟨p1, p2, p3⟩ := frac_le (zx p) (zy k p)
    obtain ⟨q0, q1⟩ := proj_alg hz e0 e1 eq dv
    have nn : ∀ (r : ℝ) (Z : ℂ) (G : ℂ), Z = (La k p : ℂ) * G → ‖(r : ℂ) * Complex.I * G‖ = |r| * ‖Z‖ / La k p := fun r Z G h => by
      rw [h, norm_mul, norm_mul, norm_mul, hLn, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; field_simp
    have g0 : ‖-((zx p : ℂ) * Complex.I * emF n (fun x => F x * f 3 x) p) + (zy k p : ℂ) * Complex.I * emF n (fun x => F x * f 2 x) p‖ ≤ (z3 + z2) / La k p := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, nn _ _ _ x3, nn _ _ _ x2, ← add_div]; gcongr
    have g1 : ‖emF n (fun x => (F1 x : ℂ) * f 2 x) p‖ = ‖TH k F1 F2 F3 (V 2) p‖ / La k p := by rw [y2, norm_mul, hLn]; field_simp
    have hz0 : 0 ≤ z0 := le_trans (by positivity) l0
    have hz2 : 0 ≤ z2 := le_trans (by positivity) l2
    have hz3 : 0 ≤ z3 := le_trans (by positivity) l3
    have pxx1 : |1 - zx p ^ 2 / (zx p ^ 2 + zy k p ^ 2)| ≤ 1 := by
      have : 1 - zx p ^ 2 / (zx p ^ 2 + zy k p ^ 2) = zy k p ^ 2 / (zx p ^ 2 + zy k p ^ 2) := by field_simp; ring
      rw [this]; exact p2
    have pyy1 : |1 - zy k p ^ 2 / (zx p ^ 2 + zy k p ^ 2)| ≤ 1 := by
      have : 1 - zy k p ^ 2 / (zx p ^ 2 + zy k p ^ 2) = zx p ^ 2 / (zx p ^ 2 + zy k p ^ 2) := by field_simp; ring
      rw [this]; exact p1
    have comb : ∀ (a b : ℝ) (G0 G1 : ℂ), |a| ≤ 1 → |b| ≤ 1 → ‖(a:ℂ) * G0 + (b:ℂ) * G1‖ ≤ ‖G0‖ + ‖G1‖ := fun a b G0 G1 ha hb => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [norm_nonneg G0, norm_nonneg G1]
    have pxy1 : |(-(zx p * zy k p / (zx p ^ 2 + zy k p ^ 2)))| ≤ 1 := by rw [abs_neg]; exact p3
    have fin1 : ∀ S, S ≤ (z3 + z2) / La k p + ‖TH k F1 F2 F3 (V 2) p‖ / La k p → S ≤ 1 * (z0 + z2 + z3 + ‖TH k F1 F2 F3 (V 2) p‖) / La k p := fun S hS => by
      refine hS.trans ?_; rw [← add_div]; gcongr; linarith
    have fin2 : ∀ S, S ≤ z0 / La k p → S ≤ 1 * (z0 + z2 + z3 + ‖TH k F1 F2 F3 (V 2) p‖) / La k p := fun S hS => by
      refine hS.trans ?_; gcongr; linarith [norm_nonneg (TH k F1 F2 F3 (V 2) p)]
    intro i
    fin_cases i
    · refine gain hL1 hc (b1 p) (fin1 _ ?_) zero_le_one (by positivity)
      change ‖_ * emF n (f 0) p‖ ≤ _
      rw [q0]; refine (comb _ _ _ _ pxx1 pxy1).trans ?_; rw [g1]; gcongr
    · refine gain hL1 hc (b1 p) (fin1 _ ?_) zero_le_one (by positivity)
      change ‖_ * emF n (f 1) p‖ ≤ _
      rw [q1]; refine (comb _ _ _ _ pxy1 pyy1).trans ?_; rw [g1]; gcongr
    · refine gain hL1 hc (b2 p) (fin2 _ ?_) zero_le_one (by positivity)
      change ‖_ * emF n (f 2) p‖ ≤ _
      rw [e2, nn _ _ _ x0]; gcongr
    · refine gain hL1 hc (b2 p) (fin2 _ ?_) zero_le_one (by positivity)
      change ‖_ * emF n (f 3) p‖ ≤ _
      rw [e3, norm_neg, nn _ _ _ x0]; gcongr
  -- first pass
  have rb : ∀ p, |zx p| ≤ √(La k p) ∧ |zy k p| ≤ √(La k p) := fun p =>
    ⟨Real.abs_le_sqrt (by rw [La_zz]; nlinarith [sq_nonneg (zy k p)]), Real.abs_le_sqrt (by rw [La_zz]; nlinarith [sq_nonneg (zx p)])⟩
  have pass1 : ∀ i, ∀ᵐ p ∂μZ, ‖(zx p : ℂ) * Complex.I * V i p‖ ≤ (1 / c0) * (‖TH k F F1 F2 (V 0) p‖ + ‖TH k F F1 F2 (V 2) p‖ + ‖TH k F F1 F2 (V 3) p‖ + ‖TH k F1 F2 F3 (V 2) p‖) := fun i => by
    filter_upwards [key, hV i] with p hp hVi
    have hL := La_pos k p
    have hs : √(La k p) * √(La k p) = La k p := Real.mul_self_sqrt hL.le
    have hs0 : 0 < √(La k p) := Real.sqrt_pos.2 hL
    have hs1 : 1 ≤ √(La k p) := Real.one_le_sqrt.2 (La_one k p)
    obtain ⟨r1, r2⟩ := rb p
    have h := hp (√(La k p) * ‖TH k F F1 F2 (V 0) p‖) (√(La k p) * ‖TH k F F1 F2 (V 2) p‖) (√(La k p) * ‖TH k F F1 F2 (V 3) p‖)
      (by gcongr) (by gcongr) (by gcongr) (by gcongr) i
    set Z := ‖TH k F F1 F2 (V 0) p‖ + ‖TH k F F1 F2 (V 2) p‖ + ‖TH k F F1 F2 (V 3) p‖ + ‖TH k F1 F2 F3 (V 2) p‖ with hZ
    have h3 : La k p ^ 2 * ‖emF n (f i) p‖ ≤ √(La k p) * (1 / c0 * Z) := by
      refine h.trans ?_
      rw [one_mul, div_le_iff₀ hc]
      have : √(La k p) * (1 / c0 * Z) * c0 = √(La k p) * Z := by field_simp
      rw [this, hZ]; nlinarith [norm_nonneg (TH k F1 F2 F3 (V 2) p)]
    rw [hVi, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hL.le, Real.norm_eq_abs]
    have h4 : √(La k p) * (La k p * ‖emF n (f i) p‖) * √(La k p) ≤ (1 / c0 * Z) * √(La k p) := by
      calc _ = La k p ^ 2 * ‖emF n (f i) p‖ := by rw [mul_right_comm, hs]; ring
        _ ≤ _ := by rw [mul_comm (1 / c0 * Z)]; exact h3
    calc _ ≤ √(La k p) * (La k p * ‖emF n (f i) p‖) := by gcongr
      _ ≤ _ := le_of_mul_le_mul_right h4 hs0
  have hzxm := zx_meas
  have mV' : ∀ i, MemLp (fun p => (zx p : ℂ) * Complex.I * V i p) 2 μZ := fun i =>
    mem_of_bd ((by fun_prop : Measurable fun p => (zx p : ℂ) * Complex.I).aestronglyMeasurable.mul (Lp.memLp (V i)).aestronglyMeasurable) (pass1 i)
  -- second pass
  have X' := fun i => TH_dx' (k := k) h1 h2 (a := V i) (a' := (mV' i).toLp _) (mV' i).coeFn_toLp
  set A0 := TH k F1 F2 F3 (V 0) + TH k F F1 F2 ((mV' 0).toLp _)
  set A3 := TH k F1 F2 F3 (V 3) + TH k F F1 F2 ((mV' 3).toLp _)
  have eA0 : ∀ᵐ p ∂μZ, |zx p| * ‖TH k F F1 F2 (V 0) p‖ = ‖A0 p‖ := by
    filter_upwards [X' 0] with p hp
    rw [hp, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have eA3 : ∀ᵐ p ∂μZ, |zx p| * ‖TH k F F1 F2 (V 3) p‖ = ‖A3 p‖ := by
    filter_upwards [X' 3] with p hp
    rw [hp, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have nX : ∀ i, ∀ᵐ p ∂μZ, |zy k p| * ‖TH k F F1 F2 (V i) p‖ ≤ |k * n| * ‖TH k F F1 F2 (V i) p‖ := fun i => by
    filter_upwards [X i, n_le (k := k) n (fun x => (F x : ℂ) * f i x)] with p hp h
    rw [hp, norm_mul]
    calc _ = ‖(La k p : ℂ)‖ * (|zy k p| * ‖emF n (fun x => (F x : ℂ) * f i x) p‖) := by ring
      _ ≤ ‖(La k p : ℂ)‖ * (|k * n| * ‖emF n (fun x => (F x : ℂ) * f i x) p‖) := by gcongr
      _ = _ := by ring
  set b := (|k * n| : ℝ) with hb
  have hb0 : 0 ≤ b := abs_nonneg _
  intro i
  have h5 : MemLp (fun p => 1 / c0 * ((‖A0 p‖ + b * ‖TH k F F1 F2 (V 0) p‖) + b * ‖TH k F F1 F2 (V 2) p‖ + ‖A3 p‖ + ‖TH k F1 F2 F3 (V 2) p‖)) 2 μZ :=
    (((((Lp.memLp A0).norm.add ((Lp.memLp _).norm.const_mul b)).add ((Lp.memLp _).norm.const_mul b)).add (Lp.memLp A3).norm).add (Lp.memLp _).norm).const_mul _
  refine h5.of_le (((Complex.measurable_ofReal.comp ((La_meas k).pow_const 2)).aestronglyMeasurable).mul (Lp.memLp _).aestronglyMeasurable) ?_
  filter_upwards [key, eA0, eA3, nX 0, nX 2] with p hp a0 a3 n0 n2
  have h := hp (‖A0 p‖ + b * ‖TH k F F1 F2 (V 0) p‖) (b * ‖TH k F F1 F2 (V 2) p‖) (‖A3 p‖) a3.le n2 (by rw [a0]; linarith [mul_nonneg hb0 (norm_nonneg (TH k F F1 F2 (V 0) p))])
    (n0.trans (by linarith [norm_nonneg (A0 p)])) i
  refine le_trans ?_ (le_abs_self _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  refine h.trans (le_of_eq ?_)
  rw [one_mul, div_eq_mul_inv, one_div, mul_comm]

/-- **an unstable mode gives nonlinear instability** -/
theorem ModeSys.instab (hk : 0 < k) (h1 : C2b F F1 F2) (h2 : C2b F1 F2 F3) (hν : 0 < ν) (hη : 0 < η) (hl : 0 < lam0.re)
    (M : ModeSys F F1 ν η (((k * n : ℝ) : ℂ) * Complex.I) lam0 f f' f'' q q') (hne : ∃ i, f i ≠ 0) : NonlinearInstability F k ν η := by
  obtain ⟨Q1, Q2, hS⟩ := M.fourier h1
  choose V hV using M.V_ae
  have X := fun i => X_ae h1 (M.m0 i) (hV i)
  have Y := X_ae h2 (M.m0 2) (hV 2)
  have hreg := M.reg h1 h2 hν hη hl
  -- the state
  have hWm : ∀ i, MemLp (fun p => ((La k p ^ (7/4:ℝ) : ℝ) : ℂ) * emF n (f i) p) 2 μZ := fun i => by
    refine (hreg i).of_le (((Complex.measurable_ofReal.comp (La_rpow_meas k _)).aestronglyMeasurable).mul (Lp.memLp _).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    have hL := La_pos k p
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    gcongr
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (La_one k p) (by norm_num)
  set W : H4 := fun i => (hWm i).toLp _ with hW
  have Wa : ∀ i, ∀ᵐ p ∂μZ, W i p = ((La k p ^ (7/4:ℝ) : ℝ) : ℂ) * emF n (f i) p := fun i => (hWm i).coeFn_toLp
  have W0 : W ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    intro h; apply hi
    refine emF_ne (n := n) (M.m0 i) (continuous_iff_continuousAt.2 fun x => (M.d1 i x).continuousAt) ?_
    apply Lp.ext
    have h0 : W i = 0 := congrFun h i
    filter_upwards [Wa i, Lp.coeFn_zero ℂ 2 μZ] with p a1 a2
    rw [h0, a2] at a1; rw [a2]
    exact (mul_eq_zero.1 a1.symm).resolve_left (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (La_pos k p) _).ne')
  have WP : P0 k W = W := by
    refine P0_fix ?_ ?_
    · filter_upwards [hS, Wa 0, Wa 1] with p hp a0 a1
      rw [a0, a1]; linear_combination ((La k p ^ (7/4:ℝ) : ℝ) : ℂ) * hp.2.2.2.1
    · filter_upwards [hS, Wa 2, Wa 3] with p hp a0 a1
      rw [a0, a1]; linear_combination ((La k p ^ (7/4:ℝ) : ℝ) : ℂ) * hp.2.2.2.2.1
  have WV : ∀ i, cS0 k i W = V i := fun i => by
    obtain ⟨C, hC, b⟩ := sg_Bd k
    apply Lp.ext
    filter_upwards [mG_ae hC b (W i), Wa i, hV i] with p a1 a2 a3
    change (mG μZ (sg k) (W i)) p = _
    have hL := La_pos k p
    have e : La k p ^ (-(3/4):ℝ) * La k p ^ (7/4:ℝ) = La k p := by rw [← Real.rpow_add hL]; norm_num
    rw [a1, a2, a3]; unfold sg; simp only [rc]
    rw [← mul_assoc, ← Complex.ofReal_mul, e]
  -- the linear right-hand side
  set G := LL k F F1 F2 F3 W with hG
  have G0 : ∀ᵐ p ∂μZ, G 0 p = (La k p : ℂ) * (-((zx p : ℂ) * Complex.I * emF n (fun x => F x * f 3 x) p) + (zy k p : ℂ) * Complex.I * emF n (fun x => F x * f 2 x) p) := by
    have e : G 0 = -(TH k F1 F2 F3 (cS0 k 3 W) + TH k F F1 F2 (cX k 3 W)) + TH k F F1 F2 (cY k 2 W) := by
      change -(TH k F1 F2 F3 (cS0 k 3 W)) - TH k F F1 F2 (cX k 3 W - cY k 2 W) = _
      rw [map_sub]; abel
    have t1 := TH_dx' (k := k) h1 h2 (Zx (k := k) W 3)
    have t2 : (TH k F F1 F2 (cY k 2 W) : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => (zy k p : ℂ) * Complex.I * TH k F F1 F2 (cS0 k 2 W) p := TH_dy (W 2)
    rw [e]
    set A := TH k F1 F2 F3 (cS0 k 3 W) + TH k F F1 F2 (cX k 3 W)
    set B := TH k F F1 F2 (cY k 2 W)
    filter_upwards [t1, t2, X 2, X 3, Lp.coeFn_add (-A) B, Lp.coeFn_neg A] with p a1 a2 a3 a4 a5 a6
    rw [a5, Pi.add_apply, a6, Pi.neg_apply, a1, a2, WV, WV, a3, a4]; ring
  have G1 : ∀ᵐ p ∂μZ, G 1 p = (La k p : ℂ) * emF n (fun x => F1 x * f 2 x) p := by
    have e : G 1 = TH k F1 F2 F3 (V 2) := by rw [← WV 2]; rfl
    rw [e]; exact Y
  have G2 : ∀ᵐ p ∂μZ, G 2 p = (La k p : ℂ) * ((zy k p : ℂ) * Complex.I * emF n (fun x => F x * f 0 x) p) := by
    have t2 : (TH k F F1 F2 (cY k 0 W) : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => (zy k p : ℂ) * Complex.I * TH k F F1 F2 (cS0 k 0 W) p := TH_dy (W 0)
    filter_upwards [t2, X 0] with p a1 a2
    refine Eq.trans a1 ?_; rw [WV, a2]; ring
  have G3 : ∀ᵐ p ∂μZ, G 3 p = (La k p : ℂ) * -((zx p : ℂ) * Complex.I * emF n (fun x => F x * f 0 x) p) := by
    have e : G 3 = -(TH k F1 F2 F3 (cS0 k 0 W) + TH k F F1 F2 (cX k 0 W)) := by
      change -(TH k F1 F2 F3 (cS0 k 0 W)) - TH k F F1 F2 (cX k 0 W) = _; abel
    have t1 := TH_dx' (k := k) h1 h2 (Zx (k := k) W 0)
    rw [e]
    set A := TH k F1 F2 F3 (cS0 k 0 W) + TH k F F1 F2 (cX k 0 W)
    filter_upwards [t1, X 0, Lp.coeFn_neg A] with p a1 a2 a3
    rw [a3, Pi.neg_apply, a1, WV, a2]; ring
  -- its projection
  have hPh := P0_h (k := k) (g := G) (by filter_upwards [G2, G3] with p a2 a3; rw [a2, a3]; ring)
  have eqn : ∀ i, ∀ᵐ p ∂μZ, P0 k G i p = (La k p : ℂ) * ((lam0 + nu ν η i * (La k p - 1)) * emF n (f i) p) := by
    obtain ⟨C1, hC1, b1⟩ := pxx_Bd k; obtain ⟨C2, hC2, b2⟩ := pxy_Bd k; obtain ⟨C3, hC3, b3⟩ := pyy_Bd k
    have hz : ∀ p : ℝ × ℤ, p.1 ≠ 0 → zx p ^ 2 + zy k p ^ 2 ≠ 0 := fun p hp => by
      have : zx p ≠ 0 := by unfold zx; have := Real.pi_pos; positivity
      positivity
    intro i
    fin_cases i
    · change ∀ᵐ p ∂μZ, P0 k G 0 p = (La k p : ℂ) * ((lam0 + ν * (La k p - 1)) * emF n (f 0) p)
      rw [P0_0]
      filter_upwards [hS, ae_ne, G0, G1, mG_ae hC1 b1 (G 0), mG_ae hC2 b2 (G 1), Lp.coeFn_add (mG μZ (rc (pxx k)) (G 0)) (mG μZ (rc (pxy k)) (G 1))] with p hp hne g0 g1 c1 c2 c3
      rw [c3, Pi.add_apply, c1, c2, g0, g1, (proj_alg (hz p hne) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1).1]
      simp only [rc, pxx, pxy]; ring
    · change ∀ᵐ p ∂μZ, P0 k G 1 p = (La k p : ℂ) * ((lam0 + ν * (La k p - 1)) * emF n (f 1) p)
      rw [P0_1]
      filter_upwards [hS, ae_ne, G0, G1, mG_ae hC2 b2 (G 0), mG_ae hC3 b3 (G 1), Lp.coeFn_add (mG μZ (rc (pxy k)) (G 0)) (mG μZ (rc (pyy k)) (G 1))] with p hp hne g0 g1 c1 c2 c3
      rw [c3, Pi.add_apply, c1, c2, g0, g1, (proj_alg (hz p hne) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1).2]
      simp only [rc, pyy, pxy]; ring
    · change ∀ᵐ p ∂μZ, P0 k G 2 p = (La k p : ℂ) * ((lam0 + η * (La k p - 1)) * emF n (f 2) p)
      rw [hPh.1]
      filter_upwards [hS, G2] with p hp g2; rw [g2, hp.2.2.2.2.2.1]
    · change ∀ᵐ p ∂μZ, P0 k G 3 p = (La k p : ℂ) * ((lam0 + η * (La k p - 1)) * emF n (f 3) p)
      rw [hPh.2]
      filter_upwards [hS, G3] with p hp g3; rw [g3, hp.2.2.2.2.2.2]
  refine instab_of_state hk hν hη h1 h2 hl W0 (fun t ht ht1 => ?_) WP
  have cE : Continuous fun s : ℝ => Complex.exp (lam0 * s) := by fun_prop
  -- integrability
  have hI : IntervalIntegrable (fun s => (mhd hk F F1 F2 F3 hν hη).K (t - s) (Complex.exp (lam0 * s) • G)) volume 0 t := by
    set g : Par.Cc 1 H4 := ⟨fun s => Complex.exp (lam0 * (s:ℝ)) • G, (cE.comp continuous_subtype_val).smul continuous_const⟩ with hg
    have := (mhd hk F F1 F2 F3 hν hη).V_int one_pos g (t := t) ⟨ht.le, ht1⟩
    refine this.congr_ae ?_
    rw [uIoc_of_le ht.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Par.ext_eq one_pos _ ⟨hs.1.le, hs.2.trans ht1⟩]; rfl
  have hLs : ∀ s : ℝ, (mhd hk F F1 F2 F3 hν hη).L (Complex.exp (lam0 * s) • W) = Complex.exp (lam0 * s) • G := fun s => by rw [mhd_L, map_smul]
  simp only [hLs]
  funext i
  have hKi : ∀ s : ℝ, pr i ((mhd hk F F1 F2 F3 hν hη).K (t - s) (Complex.exp (lam0 * s) • G)) = mG μZ (rc (kh k (nu ν η i) (t - s))) (Complex.exp (lam0 * s) • P0 k G i) := fun s => by
    rw [mhd_K, map_smul]; rfl
  have hint := (pr i).intervalIntegral_comp_comm hI
  simp only [hKi] at hint
  have hi' : IntervalIntegrable (fun s => mG μZ (rc (kh k (nu ν η i) (t - s))) (Complex.exp (lam0 * s) • P0 k G i)) volume 0 t := by
    simp only [← hKi]; exact ⟨(pr i).integrable_comp hI.1, (pr i).integrable_comp hI.2⟩
  have key := mild_lin (k := k) (nu_pos hν hη i) lam0 (a := W i) (G := P0 k G i) (by
    filter_upwards [eqn i, Wa i] with p a1 a2
    have hL := La_pos k p
    have e1 : ((La k p ^ (-(1/4):ℝ) : ℝ) : ℂ) * (La k p : ℂ) = ((La k p ^ (3/4:ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; nth_rw 2 [← Real.rpow_one (La k p)]; rw [← Real.rpow_add hL]; norm_num
    have e2 : ((La k p ^ (-1:ℝ) : ℝ) : ℂ) * ((La k p ^ (7/4:ℝ) : ℝ) : ℂ) = ((La k p ^ (3/4:ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; rw [← Real.rpow_add hL]; norm_num
    rw [a1, a2, ← mul_assoc _ (La k p : ℂ), e1, ← e2]; ring) ht ht1 hi'
  rw [hint] at key
  have hEi : (mhd hk F F1 F2 F3 hν hη).E t W i = mG μZ (rc (he k (nu ν η i) t)) (W i) := by rw [mhd_E, WP]; rfl
  rw [← hEi] at key
  exact key

end

end Tearing
