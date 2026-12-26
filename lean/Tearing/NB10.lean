import Tearing.NB9
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Regularity in physical space, time derivative, and concatenation of mild solutions -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate ContDiff

namespace Tearing

noncomputable section

variable {k : ℝ}

/-! ### space regularity -/

/-- the multipliers of `∂_x`, `∂_y` -/
def ix (f : ℝ × ℤ → ℂ) (p : ℝ × ℤ) : ℂ := (zx p : ℂ) * Complex.I * f p
variable (k) in
def iy (f : ℝ × ℤ → ℂ) (p : ℝ × ℤ) : ℂ := (zy k p : ℂ) * Complex.I * f p

variable (k) in
/-- `f` and its first `x`- and `y`-derivatives are integrable on the Fourier side -/
def I1 (f : ℝ × ℤ → ℂ) : Prop := Integrable f μZ ∧ Integrable (ix f) μZ ∧ Integrable (iy k f) μZ

abbrev fstC : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
abbrev sndC : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem ch_fderiv (p : ℝ × ℤ) (z : ℝ × ℝ) : HasFDerivAt (fun z : ℝ × ℝ => ch k z.1 z.2 p) (((zx p : ℂ) * Complex.I * ch k z.1 z.2 p) • fstC + ((zy k p : ℂ) * Complex.I * ch k z.1 z.2 p) • sndC) z := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => ((2 * Real.pi * p.1 * z.1 + k * p.2 * z.2 : ℝ) : ℂ) * Complex.I) (((zx p : ℂ) * Complex.I) • fstC + ((zy k p : ℂ) * Complex.I) • sndC) z := by
    have e : (fun z : ℝ × ℝ => ((2 * Real.pi * p.1 * z.1 + k * p.2 * z.2 : ℝ) : ℂ) * Complex.I) = fun z => (((zx p : ℂ) * Complex.I) • fstC + ((zy k p : ℂ) * Complex.I) • sndC) z := by
      funext z
      change _ = ((zx p : ℂ) * Complex.I) * (z.1 : ℂ) + ((zy k p : ℂ) * Complex.I) * (z.2 : ℂ)
      simp only [zx, zy]
      push_cast; ring
    rw [e]; exact ContinuousLinearMap.hasFDerivAt _
  have h2 := h1.cexp
  unfold ch
  refine h2.congr_fderiv ?_
  rw [smul_add, smul_smul, smul_smul]
  congr 2 <;> ring

theorem ev_fderiv {f : ℝ × ℤ → ℂ} (hf : I1 k f) (z : ℝ × ℝ) : HasFDerivAt (fun z : ℝ × ℝ => ev k f z.1 z.2) (ev k (ix f) z.1 z.2 • fstC + ev k (iy k f) z.1 z.2 • sndC) z := by
  obtain ⟨h0, h1, h2⟩ := hf
  have hN : ∀ L : ℝ × ℝ →L[ℝ] ℂ, ‖L‖ ≤ ‖L‖ := fun _ => le_rfl
  set F' : ℝ × ℝ → ℝ × ℤ → ℝ × ℝ →L[ℝ] ℂ := fun z p => (ix f p * ch k z.1 z.2 p) • fstC + (iy k f p * ch k z.1 z.2 p) • sndC with hF'
  have i1 := fun z : ℝ × ℝ => (ch_int (k := k) z.1 z.2 h1).smul_const fstC
  have i2 := fun z : ℝ × ℝ => (ch_int (k := k) z.1 z.2 h2).smul_const sndC
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μZ) (F := fun (z : ℝ × ℝ) p => f p * ch k z.1 z.2 p) (F' := F') (x₀ := z)
    (bound := fun p => ‖ix f p‖ * ‖fstC‖ + ‖iy k f p‖ * ‖sndC‖) (s := univ) univ_mem
    (Eventually.of_forall fun z => (ch_int z.1 z.2 h0).aestronglyMeasurable) (ch_int z.1 z.2 h0) ((i1 z).add (i2 z)).aestronglyMeasurable
    (Eventually.of_forall fun p z _ => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_mul, norm_mul, ch_norm, mul_one, mul_one])
    ((h1.norm.mul_const _).add (h2.norm.mul_const _))
    (Eventually.of_forall fun p z _ => by
      have := (ch_fderiv (k := k) p z).const_mul (f p)
      refine this.congr_fderiv ?_
      rw [smul_add, smul_smul, smul_smul]
      simp only [hF', ix, iy]
      congr 2 <;> ring)
  refine key.congr_fderiv ?_
  have e1 : ∫ p, F' z p ∂μZ = (∫ p, (ix f p * ch k z.1 z.2 p) • fstC ∂μZ) + ∫ p, (iy k f p * ch k z.1 z.2 p) • sndC ∂μZ := integral_add (i1 z) (i2 z)
  rw [e1, integral_smul_const, integral_smul_const]; rfl

theorem ev_cont {f : ℝ × ℤ → ℂ} (hf : Integrable f μZ) : Continuous fun z : ℝ × ℝ => ev k f z.1 z.2 := by
  unfold ev
  refine continuous_of_dominated (bound := fun p => ‖f p‖) (fun z => (ch_int z.1 z.2 hf).aestronglyMeasurable)
    (fun z => Eventually.of_forall fun p => by rw [norm_mul, ch_norm, mul_one]) hf.norm (Eventually.of_forall fun p => ?_)
  unfold ch; fun_prop

theorem ev_C1 {f : ℝ × ℤ → ℂ} (hf : I1 k f) : ContDiff ℝ 1 fun z : ℝ × ℝ => ev k f z.1 z.2 := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (ev_fderiv hf z).differentiableAt, ?_⟩
  have e : fderiv ℝ (fun z : ℝ × ℝ => ev k f z.1 z.2) = fun z => ev k (ix f) z.1 z.2 • fstC + ev k (iy k f) z.1 z.2 • sndC := funext fun z => (ev_fderiv hf z).fderiv
  rw [e]
  exact ((ev_cont hf.2.1).smul continuous_const).add ((ev_cont hf.2.2).smul continuous_const)

theorem smul_C1 {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 1 g) (L : ℝ × ℝ →L[ℝ] ℂ) : ContDiff ℝ 1 fun z => g z • L := by
  have h := (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℂ ℂ).flip L).comp (ContinuousLinearMap.mul ℝ ℂ)).contDiff.comp hg
  have e : (fun z => g z • L) = fun z => (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℂ ℂ).flip L).comp (ContinuousLinearMap.mul ℝ ℂ)) (g z) :=
    funext fun z => ContinuousLinearMap.ext fun v => rfl
  rw [e]; exact h

theorem ev_C2 {f : ℝ × ℤ → ℂ} (hf : I1 k f) (hx : I1 k (ix f)) (hy : I1 k (iy k f)) : ContDiff ℝ 2 fun z : ℝ × ℝ => ev k f z.1 z.2 := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun z => (ev_fderiv hf z).differentiableAt, by simp, ?_⟩
  have e : fderiv ℝ (fun z : ℝ × ℝ => ev k f z.1 z.2) = fun z => ev k (ix f) z.1 z.2 • fstC + ev k (iy k f) z.1 z.2 • sndC := funext fun z => (ev_fderiv hf z).fderiv
  rw [e]
  exact (smul_C1 (ev_C1 hx) fstC).add (smul_C1 (ev_C1 hy) sndC)

theorem ev_dx {f : ℝ × ℤ → ℂ} (hf : I1 k f) (x y : ℝ) : HasDerivAt (fun x => ev k f x y) (ev k (ix f) x y) x := by
  have h := (ev_fderiv hf (x, y)).comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  refine h.congr_deriv ?_
  simp
theorem ev_dy {f : ℝ × ℤ → ℂ} (hf : I1 k f) (x y : ℝ) : HasDerivAt (fun y => ev k f x y) (ev k (iy k f) x y) y := by
  have h := (ev_fderiv hf (x, y)).comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  refine h.congr_deriv ?_
  simp

theorem ev_per (hk : 0 < k) (f : ℝ × ℤ → ℂ) (x y : ℝ) : ev k f x (y + 2 * Real.pi / k) = ev k f x y := by
  have e : ∀ p, ch k x (y + 2 * Real.pi / k) p = ch k x y p := fun p => by
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have e1 : ((2 * Real.pi * p.1 * x + k * p.2 * (y + 2 * Real.pi / k) : ℝ) : ℂ) * Complex.I = ((2 * Real.pi * p.1 * x + k * p.2 * y : ℝ) : ℂ) * Complex.I + p.2 * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp; ring
    unfold ch
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold ev; simp only [e]

/-! ### time derivative of a mild solution -/

namespace Par
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (Q : Par H) {τ : ℝ} (hτ : 0 < τ)

theorem V_int (g : Cc τ H) {t : ℝ} (ht : t ∈ Icc 0 τ) : IntervalIntegrable (fun s => Q.K (t - s) (ext hτ g s)) volume 0 t := by
  have h1 : IntervalIntegrable (fun s => Q.K s (ext hτ g (t - s))) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
    have hsub : Ioo 0 t ⊆ Ioc 0 τ := fun s hs => ⟨hs.1, hs.2.le.trans ht.2⟩
    refine ((Q.ig_int hτ g t).mono_set hsub).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    unfold ig; rw [if_pos hs.2]
  have h2 := (h1.comp_sub_left t).symm
  simpa using h2
end Par

variable (hk : 0 < k) {F F1 F2 F3 : ℝ → ℝ} {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η)

local notation "𝒬" => mhd hk F F1 F2 F3 hν hη

/-- the right-hand side `g = L w + B(w,w)` before projection -/
def gg (F F1 F2 F3 : ℝ → ℝ) (w : H4) : H4 := LL k F F1 F2 F3 w + BB hk w w

/-- the state in `L²` representation, `Λ⁻² w` -/
def LamI (k : ℝ) : H4 →L[ℂ] H4 := Dg fun _ => rc fun p => La k p ^ (-1:ℝ)

/-- right-hand side of the equation for `Λ⁻² w` -/
def Rhs (F F1 F2 F3 : ℝ → ℝ) (ν η : ℝ) (w : H4) : H4 :=
  Dg (fun i => rc (dm k (nu ν η i))) w + Dg (fun _ => rc fun p => La k p ^ (-(1/4):ℝ)) (P0 k (gg hk F F1 F2 F3 w))

theorem sol_deriv {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) {v : H4} {w : Par.Cc τ H4} (h : (𝒬).Sol hτ v w) :
    ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun t => LamI k (Par.ext hτ w t)) (Rhs hk F F1 F2 F3 ν η (Par.ext hτ w t)) (Icc 0 τ) t := by
  intro t ht
  rw [hasDerivWithinAt_pi]
  intro i
  set G : Par.Cc τ H4 := Par.Lc (𝒬).L w + Par.Bc (𝒬).B w w with hG
  have hGe : ∀ s ∈ Icc 0 τ, Par.ext hτ G s = gg hk F F1 F2 F3 (Par.ext hτ w s) := fun s hs => by
    rw [Par.ext_eq hτ _ hs, Par.ext_eq hτ _ hs]; rfl
  have hW : ∀ s ∈ Icc 0 τ, Par.ext hτ w s = (𝒬).E s v + ∫ r in (0:ℝ)..s, (𝒬).K (s - r) (Par.ext hτ G r) := fun s hs => by
    have e : w ⟨s, hs⟩ = (𝒬).E s v + (𝒬).V0 hτ G s := congrArg (fun f : Par.Cc τ H4 => f ⟨s, hs⟩) h
    rw [(𝒬).V0_eq hτ G hs] at e
    rw [Par.ext_eq hτ _ hs]; exact e
  have hii := fun s hs => (𝒬).V_int hτ G (t := s) hs
  have key := mild_deriv (k := k) (nu_pos hν hη i) hτ1 (P0 k v i) (G := fun s => P0 k (Par.ext hτ G s) i) (W := fun s => Par.ext hτ w s i)
    (((continuous_apply i).comp (P0 k).continuous).comp (Par.ext_cont hτ G)) ((continuous_apply i).comp (Par.ext_cont hτ w))
    (fun s hs => by
      exact ⟨(pr i).integrable_comp (hii s hs).1, (pr i).integrable_comp (hii s hs).2⟩)
    (fun s hs => by
      have h1 := congrArg (pr i) (hW s hs)
      rw [map_add, ← (pr i).intervalIntegral_comp_comm (hii s hs)] at h1
      exact h1) t ht
  rw [hGe t ht] at key
  exact key

/-! ### concatenation -/

theorem deriv_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {D : ℝ → E} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h1 : ∀ t ∈ Icc 0 a, HasDerivWithinAt f (D t) (Icc 0 a) t) (h2 : ∀ t ∈ Icc a b, HasDerivWithinAt f (D t) (Icc a b) t) :
    ∀ t ∈ Icc 0 b, HasDerivWithinAt f (D t) (Icc 0 b) t := by
  intro t ht
  have hU : Icc 0 b = Icc 0 a ∪ Icc a b := (Icc_union_Icc_eq_Icc ha hab).symm
  rcases lt_trichotomy t a with h | h | h
  · refine (h1 t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin ?_
    rw [hU]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h)] with s hs hs'
    rcases hs with hs | hs
    · exact hs
    · exact absurd hs.1 (not_le.2 hs')
  · rw [hU]; exact (h1 t ⟨ht.1, h.le⟩).union (h2 t ⟨h.ge, ht.2⟩)
  · refine (h2 t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    rw [hU]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h)] with s hs hs'
    rcases hs with hs | hs
    · exact absurd hs.2 (not_le.2 hs')
    · exact hs

theorem deriv_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {D : E} {a τ t : ℝ} (h : HasDerivWithinAt f D (Icc 0 τ) (t - a)) :
    HasDerivWithinAt (fun t => f (t - a)) D (Icc a (a + τ)) t := by
  have hm : MapsTo (fun s => s - a) (Icc a (a + τ)) (Icc 0 τ) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h2 : HasDerivWithinAt (fun s : ℝ => s - a) 1 (Icc a (a + τ)) t := ((hasDerivAt_id t).sub_const a).hasDerivWithinAt
  have h3 := HasDerivWithinAt.scomp (h := fun s : ℝ => s - a) (g₁ := f) (g₁' := D) t h h2 hm
  rw [one_smul] at h3; exact h3

/-- a chain of mild solutions gives one solution on `[0, nτ]` -/
theorem chain {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) {n : ℕ} {u : ℕ → H4} {w : ℕ → Par.Cc τ H4} (hu : ∀ j ≤ n, cH (u j) = u j ∧ P0 k (u j) = u j)
    (hw : ∀ j < n, (𝒬).Sol hτ (u j) (w j) ∧ Par.evE hτ (w j) = u (j + 1) ∧ ∀ t, cH (w j t) = w j t) :
    ∃ W : ℝ → H4, W 0 = u 0 ∧ W (n * τ) = u n ∧ ContinuousOn W (Icc 0 (n * τ)) ∧ (∀ t ∈ Icc 0 (n * τ), cH (W t) = W t ∧ P0 k (W t) = W t) ∧
      ∀ t ∈ Icc 0 (n * τ), HasDerivWithinAt (fun t => LamI k (W t)) (Rhs hk F F1 F2 F3 ν η (W t)) (Icc 0 (n * τ)) t := by
  -- facts on each piece
  have w0 : ∀ j < n, Par.ext hτ (w j) 0 = u j := fun j hj => by
    have h0 : (0:ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.le⟩
    rw [Par.ext_eq hτ _ h0]
    have h1 : w j ⟨0, h0⟩ = (𝒬).E 0 (u j) + (𝒬).V0 hτ _ 0 := congrArg (fun f : Par.Cc τ H4 => f ⟨0, h0⟩) (hw j hj).1
    rw [h1, (𝒬).V0_eq hτ _ h0, intervalIntegral.integral_same, add_zero, mhd_E0, (hu j hj.le).2]
  have wP : ∀ j < n, ∀ t, P0 k (Par.ext hτ (w j) t) = Par.ext hτ (w j) t := fun j hj t => by
    obtain ⟨s, hs, e⟩ : ∃ s, ∃ hs : s ∈ Icc 0 τ, Par.ext hτ (w j) t = w j ⟨s, hs⟩ := ⟨_, (projIcc 0 τ hτ.le t).2, rfl⟩
    rw [e]
    have h1 : w j ⟨s, hs⟩ = (𝒬).E s (u j) + (𝒬).V0 hτ _ s := congrArg (fun f : Par.Cc τ H4 => f ⟨s, hs⟩) (hw j hj).1
    rw [h1, map_add, ← mhd_E0 hk (F := F) (F1 := F1) (F2 := F2) (F3 := F3) hν hη, mhd_E0E hk hν hη s hs.1]
    congr 1
    unfold Par.V0
    refine Eq.trans (ContinuousLinearMap.integral_comp_comm _ ((𝒬).ig_int hτ _ s)).symm ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    simp only [Par.ig]; split_ifs
    · rw [← mhd_E0 hk (F := F) (F1 := F1) (F2 := F2) (F3 := F3) hν hη]; exact mhd_E0K hk hν hη r hr.1 _
    · exact map_zero _
  have wc : ∀ j < n, ∀ t, cH (Par.ext hτ (w j) t) = Par.ext hτ (w j) t := fun j hj t => (hw j hj).2.2 _
  have wτ : ∀ j < n, Par.ext hτ (w j) τ = u (j + 1) := fun j hj => by
    rw [Par.ext_eq hτ _ ⟨hτ.le, le_rfl⟩]; exact (hw j hj).2.1
  suffices H : ∀ m ≤ n, ∃ W : ℝ → H4, W 0 = u 0 ∧ W (m * τ) = u m ∧ ContinuousOn W (Icc 0 (m * τ)) ∧ (∀ t ∈ Icc 0 (m * τ), cH (W t) = W t ∧ P0 k (W t) = W t) ∧
      ∀ t ∈ Icc 0 (m * τ), HasDerivWithinAt (fun t => LamI k (W t)) (Rhs hk F F1 F2 F3 ν η (W t)) (Icc 0 (m * τ)) t from H n le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ => u 0, rfl, rfl, continuousOn_const, fun t _ => hu 0 (Nat.zero_le _), fun t ht => ?_⟩
    have : Icc (0:ℝ) ((0:ℕ) * τ) = {0} := by simp
    rw [this] at ht ⊢
    rw [ht, hasDerivWithinAt_iff_tendsto_slope]; simp
  | succ m ih =>
    intro hm
    obtain ⟨W, a1, a2, a3, a4, a5⟩ := ih (by omega)
    have hmn : m < n := by omega
    set a := (m:ℝ) * τ with ha
    have ha0 : 0 ≤ a := by positivity
    have hb : ((m + 1 : ℕ) : ℝ) * τ = a + τ := by push_cast; rw [ha]; ring
    set W' : ℝ → H4 := fun t => if t ≤ a then W t else Par.ext hτ (w m) (t - a) with hW'
    have e1 : ∀ t ∈ Icc 0 a, W' t = W t := fun t ht => if_pos ht.2
    have e2 : ∀ t ∈ Icc a (a + τ), W' t = Par.ext hτ (w m) (t - a) := fun t ht => by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, hW']; simp only [le_refl, if_true]; rw [a2, sub_self, w0 m hmn]
      · exact if_neg (not_le.2 h)
    have shift : ∀ t ∈ Icc a (a + τ), t - a ∈ Icc 0 τ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hb]
    refine ⟨W', ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1 0 ⟨le_rfl, ha0⟩, a1]
    · rw [e2 _ ⟨by linarith, le_rfl⟩, add_sub_cancel_left, wτ m hmn]
    · rw [← Icc_union_Icc_eq_Icc ha0 (by linarith : a ≤ a + τ)]
      refine ContinuousOn.union_of_isClosed (a3.congr e1) ?_ isClosed_Icc isClosed_Icc
      exact (((Par.ext_cont hτ (w m)).comp (continuous_id.sub continuous_const)).continuousOn).congr e2
    · intro t ht
      rcases le_total t a with h | h
      · rw [e1 t ⟨ht.1, h⟩]; exact a4 t ⟨ht.1, h⟩
      · rw [e2 t ⟨h, ht.2⟩]; exact ⟨wc m hmn _, wP m hmn _⟩
    · refine deriv_glue ha0 (by linarith) (fun t ht => ?_) (fun t ht => ?_)
      · rw [e1 t ht]
        exact (a5 t ht).congr (fun s hs => by rw [e1 s hs]) (by rw [e1 t ht])
      · rw [e2 t ht]
        have h1 := sol_deriv hk hν hη hτ hτ1 (hw m hmn).1 (t - a) (shift t ht)
        have h2 := deriv_shift h1
        exact h2.congr (fun s hs => by rw [e2 s hs]) (by rw [e2 t ht])

end

end Tearing
