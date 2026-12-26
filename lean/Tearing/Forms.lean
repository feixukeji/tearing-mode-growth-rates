import Tearing.Prof
import Tearing.Hilb
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Forms, inverse Laplacian and regularity -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `H¹₀(0,∞)` -/
def H10 : Submodule ℂ H1 := (H1.ev 0).ker

theorem mem_H10 {u : H1} : u ∈ H10 ↔ H1.f u 0 = 0 := Iff.rfl

instance : CompleteSpace H10 := (H1.ev 0).isClosed_ker.completeSpace_coe

/-- `⟨u,v⟩_k = ∫ (u' v̄' + k² u v̄)` -/
def ipk (k : ℝ) (u v : H1) : ℂ := ⟪H1.d v, H1.d u⟫ + (k:ℂ) ^ 2 * ⟪H1.toL2 v, H1.toL2 u⟫

/-- `‖v‖_k²` -/
def nk2 (k : ℝ) (v : H1) : ℝ := ‖H1.d v‖ ^ 2 + k ^ 2 * ‖H1.toL2 v‖ ^ 2

theorem ipk_self (k : ℝ) (v : H1) : ipk k v v = (nk2 k v : ℂ) := by
  unfold ipk nk2
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; push_cast; rfl

theorem nk2_nonneg (k : ℝ) (v : H1) : 0 ≤ nk2 k v := by unfold nk2; positivity

/-- the operator on `H¹` representing `⟨·,·⟩_k` -/
def LapOp (k : ℝ) : H1 →L[ℂ] H1 :=
  (H1.d).adjoint.comp H1.d + ((k:ℂ) ^ 2) • (H1.toL2).adjoint.comp H1.toL2

theorem inner_LapOp (k : ℝ) (u v : H1) : ⟪v, LapOp k u⟫ = ipk k u v := by
  simp only [LapOp, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, inner_add_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, ipk]

theorem nk2_ge {k : ℝ} (v : H1) : min 1 (k ^ 2) * ‖v‖ ^ 2 ≤ nk2 k v := by
  rw [H1.norm_sq]; unfold nk2
  have h1 : min 1 (k ^ 2) ≤ 1 := min_le_left _ _
  have h2 : min 1 (k ^ 2) ≤ k ^ 2 := min_le_right _ _
  nlinarith [sq_nonneg ‖H1.toL2 v‖, sq_nonneg ‖H1.d v‖,
    mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖H1.d v‖),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖H1.toL2 v‖)]

/-- restriction of `LapOp` to `H¹₀` -/
def LapOp0 (k : ℝ) : H10 →L[ℂ] H10 := (H10.subtypeL).adjoint.comp ((LapOp k).comp H10.subtypeL)

theorem inner_LapOp0 (k : ℝ) (u v : H10) : ⟪v, LapOp0 k u⟫ = ipk k u v := by
  simp only [LapOp0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact inner_LapOp k u v

theorem LapOp0_bij {k : ℝ} (hk : 0 < k) : Function.Bijective (LapOp0 k) := by
  apply bijective_of_coercive _ (c := min 1 (k ^ 2)) (lt_min one_pos (by positivity))
  intro v
  rw [inner_LapOp0, ipk_self, Complex.norm_real, Real.norm_of_nonneg (nk2_nonneg _ _)]
  exact nk2_ge (v : H1)

theorem LapOp_bij {k : ℝ} (hk : 0 < k) : Function.Bijective (LapOp k) := by
  apply bijective_of_coercive _ (c := min 1 (k ^ 2)) (lt_min one_pos (by positivity))
  intro v
  rw [inner_LapOp, ipk_self, Complex.norm_real, Real.norm_of_nonneg (nk2_nonneg _ _)]
  exact nk2_ge v

/-- `L_D^{-1} : L² → H¹₀`, the solution operator of `-u'' + k² u = g`, `u(0) = 0`. -/
def LDinv (k : ℝ) : L2 →L[ℂ] H10 :=
  (ContinuousLinearMap.inverse (LapOp0 k)).comp
    ((H10.subtypeL).adjoint.comp (H1.toL2).adjoint)

theorem LapOp0_inverse {k : ℝ} (hk : 0 < k) (y : H10) :
    LapOp0 k (ContinuousLinearMap.inverse (LapOp0 k) y) = y := by
  let e : H10 ≃L[ℂ] H10 := ContinuousLinearEquiv.ofBijective (LapOp0 k)
    (LinearMap.ker_eq_bot.2 (LapOp0_bij hk).1) (LinearMap.range_eq_top.2 (LapOp0_bij hk).2)
  have h : ((e : H10 →L[ℂ] H10)) = LapOp0 k := by ext x; rfl
  rw [← h, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply y

/-- weak characterisation of `L_D^{-1}` -/
theorem ipk_LDinv {k : ℝ} (hk : 0 < k) (g : L2) (v : H10) :
    ipk k (LDinv k g : H1) v = ⟪H1.toL2 (v : H1), g⟫ := by
  rw [← inner_LapOp0]
  simp only [LDinv, ContinuousLinearMap.comp_apply]
  rw [LapOp0_inverse hk, ContinuousLinearMap.adjoint_inner_right]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

theorem LDinv_unique {k : ℝ} (hk : 0 < k) {g : L2} {u : H10}
    (h : ∀ v : H10, ipk k (u : H1) v = ⟪H1.toL2 (v : H1), g⟫) : u = LDinv k g := by
  apply (LapOp0_bij hk).1
  apply ext_inner_left ℂ
  intro v
  rw [inner_LapOp0, inner_LapOp0, h, ipk_LDinv hk]

/-! ### Conjugation and exponentials -/

namespace H1

theorem memLp_conj {g : ℝ → ℂ} (hg : MemLp g 2 μp) : MemLp (fun x => conj (g x)) 2 μp := hg.star

theorem f_eq_int (u : H1) {x : ℝ} (hx : 0 ≤ x) : f u x = f u 0 + ∫ t in (0:ℝ)..x, d u t := by
  rw [← f_sub_eq u le_rfl hx]; ring

/-- complex conjugation on `H¹` -/
def J (u : H1) : H1 :=
  mk (fun x => conj (f u x)) (fun x => conj (d u x)) (memLp_conj (f_memLp u)) (memLp_conj (L2.memLp _))
    (fun x hx => by
      rw [f_eq_int u hx.le, map_add, intervalIntegral.integral_of_le hx.le,
        intervalIntegral.integral_of_le hx.le, integral_conj])

theorem J_f (u : H1) {x : ℝ} (hx : 0 ≤ x) : f (J u) x = conj (f u x) :=
  mk_f (Complex.continuous_conj.comp (f_continuous u)).continuousOn hx

theorem J_d (u : H1) : (d (J u) : ℝ → ℂ) =ᵐ[μp] fun x => conj (d u x) := mk_d

/-- integration by parts in inner product form -/
theorem ibp_inner (u v : H1) : ⟪d v, toL2 u⟫ + ⟪toL2 v, d u⟫ = -(conj (f v 0) * f u 0) := by
  have h := ibp (J v) u
  rw [J_f v le_rfl] at h
  rw [← h, L2.inner_eq, L2.inner_eq, ← integral_add]
  · apply integral_congr_ae
    filter_upwards [J_d v, ae_eq u, ae_eq v, ae_μp_pos] with x h1 h2 h3 h4
    rw [h1, h2, h3, J_f v h4.le]; ring
  · exact (L2.memLp _).integrable_mul (memLp_conj (L2.memLp _))
  · exact (L2.memLp _).integrable_mul (memLp_conj (L2.memLp _))

/-- `e^{-κx}` as an element of `H¹` -/
def expE {κ : ℝ} (hκ : 0 < κ) : H1 :=
  mk (fun x => (Real.exp (-(κ * x)) : ℂ)) (fun x => ((-κ * Real.exp (-(κ * x)) : ℝ) : ℂ))
    (by
      have : MemLp (fun x : ℝ => Real.exp (-(κ * x))) 2 μp := by
        rw [memLp_two_iff_integrable_sq (by fun_prop)]
        have h := integrableOn_exp_mul_Ioi (a := -(2 * κ)) (by linarith) 0
        refine h.congr (Eventually.of_forall fun x => ?_)
        simp only; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      exact this.ofReal)
    (by
      have : MemLp (fun x : ℝ => Real.exp (-(κ * x))) 2 μp := by
        rw [memLp_two_iff_integrable_sq (by fun_prop)]
        have h := integrableOn_exp_mul_Ioi (a := -(2 * κ)) (by linarith) 0
        refine h.congr (Eventually.of_forall fun x => ?_)
        simp only; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      exact (this.const_mul (-κ)).ofReal)
    (fun x _ => by
      have h1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-(κ * x))) (-κ * Real.exp (-(κ * t))) t := by
        intro t
        have := hd_negmul κ t
        refine this.exp.congr_deriv (by ring)
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun t _ => h1 t)
        ((by fun_prop : Continuous fun t : ℝ => -κ * Real.exp (-(κ * t))).intervalIntegrable _ _)
      rw [intervalIntegral.integral_ofReal, h2]; push_cast; simp)

theorem expE_f {κ : ℝ} (hκ : 0 < κ) {x : ℝ} (hx : 0 ≤ x) :
    f (expE hκ) x = (Real.exp (-(κ * x)) : ℂ) :=
  mk_f (by fun_prop) hx

end H1

/-! ### Regularity: weak solutions are strong solutions -/

theorem memLp_indicator_of_bdd {v : ℝ → ℂ} {X K : ℝ} (hv : AEStronglyMeasurable v μp)
    (hb : ∀ x ∈ Ioc (0:ℝ) X, ‖v x‖ ≤ K) : MemLp ((Ioc (0:ℝ) X).indicator v) 2 μp := by
  have h1 : MemLp ((Ioc (0:ℝ) X).indicator fun _ => (K : ℂ)) 2 μp :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _ (Or.inr (by
      refine ne_of_lt ((Measure.restrict_apply_le _ _).trans_lt ?_); simp))
  refine h1.mono (hv.indicator measurableSet_Ioc) (Eventually.of_forall fun x => ?_)
  by_cases h : x ∈ Ioc (0:ℝ) X
  · rw [indicator_of_mem h, indicator_of_mem h, Complex.norm_real]
    exact (hb x h).trans (le_abs_self K)
  · rw [indicator_of_notMem h, indicator_of_notMem h]

/-- If `∫ u' v̄' = ∫ g v̄` for all `v ∈ H¹₀` then `u' ∈ H¹` and `(u')' = -g`. -/
theorem regularity {u : H1} {g : L2} (h : ∀ v : H10, ⟪H1.d (v:H1), H1.d u⟫ = ⟪H1.toL2 (v:H1), g⟫) :
    ∃ u1 : H1, H1.toL2 u1 = H1.d u ∧ H1.d u1 = -g := by
  set p : ℝ → ℂ := fun x => H1.d u x + prim g x with hp
  -- on each interval `p` is constant
  have key : ∀ X : ℝ, 0 < X → ∃ m : ℂ, ∀ᵐ x ∂μp, x ≤ X → p x = m := by
    intro X hX
    have hcont : ContinuousOn (prim g) (Icc 0 X) := (prim_continuous (L2.memLp g)).continuousOn
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hpI : MemLp ((Ioc (0:ℝ) X).indicator p) 2 μp := by
      have h1 := (L2.memLp (H1.d u)).indicator (s := Ioc (0:ℝ) X) measurableSet_Ioc.nullMeasurableSet
      have h2 := memLp_indicator_of_bdd (X := X) (K := K) (v := prim g)
        (prim_continuous (L2.memLp g)).aestronglyMeasurable
        (fun x hx => hK x (Ioc_subset_Icc_self hx))
      refine (h1.add h2).ae_eq (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Ioc (0:ℝ) X <;> simp [hx, hp]
    set m : ℂ := (X:ℂ)⁻¹ * ∫ t in (0:ℝ)..X, p t with hm
    have hc : MemLp ((Ioc (0:ℝ) X).indicator fun _ => m) 2 μp :=
      memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _ (Or.inr (by
        refine ne_of_lt ((Measure.restrict_apply_le _ _).trans_lt ?_); simp))
    set q : ℝ → ℂ := (Ioc (0:ℝ) X).indicator fun x => p x - m with hq
    have hqL : MemLp q 2 μp := by
      refine (hpI.sub hc).ae_eq (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Ioc (0:ℝ) X <;> simp [hx, hq]
    have hpi : IntervalIntegrable p volume 0 X := by
      have := (intInt_of_memLp hpI le_rfl hX.le)
      refine this.congr_ae ?_
      rw [uIoc_of_le hX.le]
      exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => indicator_of_mem hx _)
    have hq0 : ∀ x, X ≤ x → prim q x = 0 := by
      intro x hx
      have hx0 := hX.le.trans hx
      rw [prim_of_nonneg _ hx0, ← intervalIntegral.integral_add_adjacent_intervals
        (intInt_of_memLp hqL le_rfl hX.le) (intInt_of_memLp hqL hX.le hx0)]
      have e1 : ∫ t in (0:ℝ)..X, q t = 0 := by
        have : ∫ t in (0:ℝ)..X, q t = ∫ t in (0:ℝ)..X, (p t - m) := by
          rw [intervalIntegral.integral_of_le hX.le, intervalIntegral.integral_of_le hX.le]
          exact setIntegral_congr_fun measurableSet_Ioc fun t ht => indicator_of_mem ht _
        rw [this, intervalIntegral.integral_sub hpi (by simp), intervalIntegral.integral_const, hm]
        simp only [sub_zero, Complex.real_smul]
        have : (X:ℂ) ≠ 0 := by exact_mod_cast hX.ne'
        field_simp; ring
      have e2 : ∫ t in X..x, q t = 0 := by
        rw [intervalIntegral.integral_of_le hx]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        exact indicator_of_notMem (notMem_Ioc ht.1) _
      rw [e1, e2, add_zero]
    obtain ⟨K', hK'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((prim_continuous hqL).continuousOn (s := Icc 0 X))
    have hvL : MemLp (prim q) 2 μp := by
      refine (memLp_indicator_of_bdd (X := X) (K := K') (v := prim q)
        (prim_continuous hqL).aestronglyMeasurable
        (fun x hx => hK' x (Ioc_subset_Icc_self hx))).ae_eq ?_
      refine ae_μp fun x hx => ?_
      by_cases h1 : x ≤ X
      · exact indicator_of_mem (show x ∈ Ioc (0:ℝ) X from ⟨hx, h1⟩) _
      · rw [indicator_of_notMem (notMem_Ioc (not_le.1 h1)), hq0 x (not_le.1 h1).le]
    let v : H1 := H1.mk (prim q) q hvL hqL (fun x hx => by
      rw [prim_zero_right, zero_add, prim_of_nonneg _ hx.le])
    have hvf : ∀ x, 0 ≤ x → H1.f v x = prim q x := fun x hx =>
      H1.mk_f (prim_continuous hqL).continuousOn hx
    have hv0 : v ∈ H10 := by rw [mem_H10, hvf 0 le_rfl, prim_zero_right]
    have h1 := h ⟨v, hv0⟩
    rw [L2.inner_eq, L2.inner_eq] at h1
    have e1 : ∫ x in Ioi (0:ℝ), H1.d u x * conj (H1.d v x) = ∫ x in (0:ℝ)..X, H1.d u x * conj (p x - m) := by
      rw [intervalIntegral.integral_of_le hX.le]
      have : ∫ x in Ioi (0:ℝ), H1.d u x * conj (H1.d v x) =
          ∫ x in Ioi (0:ℝ), (Ioc (0:ℝ) X).indicator (fun x => H1.d u x * conj (p x - m)) x := by
        apply integral_congr_ae
        filter_upwards [(H1.mk_d : (H1.d v : ℝ → ℂ) =ᵐ[μp] q)] with x hx
        rw [hx]
        by_cases h' : x ∈ Ioc (0:ℝ) X <;> simp [hq, h']
      rw [this, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.2 Ioc_sub]
    have e2 : ∫ x in Ioi (0:ℝ), g x * conj (H1.toL2 v x) = -∫ x in (0:ℝ)..X, prim g x * conj (p x - m) := by
      have hqi := intInt_of_memLp (H1.memLp_conj hqL) le_rfl hX.le
      have h2 := prim_mul hX.le hqi (L2.intInt g le_rfl hX.le) 0 0
      have cq : ∀ x, 0 ≤ x → ∫ t in (0:ℝ)..x, conj (q t) = conj (prim q x) := by
        intro x hx
        rw [prim_of_nonneg _ hx, intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx,
          integral_conj]
      simp only [zero_add, mul_zero] at h2
      rw [cq X hX.le, hq0 X le_rfl, map_zero, zero_mul] at h2
      have i1 : IntervalIntegrable (fun x => conj (q x) * ∫ t in (0:ℝ)..x, g t) volume 0 X :=
        hqi.mul_continuousOn (intervalIntegral.continuousOn_primitive_interval' (L2.intInt g le_rfl hX.le) (by simp))
      have i2 : IntervalIntegrable (fun x => (∫ t in (0:ℝ)..x, conj (q t)) * g x) volume 0 X :=
        (L2.intInt g le_rfl hX.le).continuousOn_mul (intervalIntegral.continuousOn_primitive_interval' hqi (by simp))
      rw [intervalIntegral.integral_add i1 i2] at h2
      have e3 : ∫ x in Ioi (0:ℝ), g x * conj (H1.toL2 v x) = ∫ x in (0:ℝ)..X, (∫ t in (0:ℝ)..x, conj (q t)) * g x := by
        rw [intervalIntegral.integral_of_le hX.le]
        have : ∫ x in Ioi (0:ℝ), g x * conj (H1.toL2 v x) =
            ∫ x in Ioi (0:ℝ), (Ioc (0:ℝ) X).indicator (fun x => (∫ t in (0:ℝ)..x, conj (q t)) * g x) x := by
          apply integral_congr_ae
          filter_upwards [H1.ae_eq v, ae_μp_pos] with x hx h0
          rw [hx, hvf x h0.le]
          by_cases h' : x ≤ X
          · rw [indicator_of_mem (⟨h0, h'⟩ : x ∈ Ioc (0:ℝ) X), cq x h0.le]; ring
          · rw [indicator_of_notMem (notMem_Ioc (not_le.1 h')), hq0 x (not_le.1 h').le]; simp
        rw [this, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.2 Ioc_sub]
      have e4 : ∫ x in (0:ℝ)..X, conj (q x) * ∫ t in (0:ℝ)..x, g t =
          ∫ x in (0:ℝ)..X, prim g x * conj (p x - m) := by
        rw [intervalIntegral.integral_of_le hX.le, intervalIntegral.integral_of_le hX.le]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro x hx
        simp only [hq]
        rw [indicator_of_mem hx, prim_of_nonneg _ hx.1.le]; ring
      rw [e3, ← e4]
      linear_combination -h2
    rw [e1, e2] at h1
    -- `∫ p conj(p - m) = 0`
    have hpm : IntervalIntegrable (fun x => conj (p x - m)) volume 0 X := by
      have := hpi.sub (intervalIntegrable_const (c := m))
      exact intInt_conj this
    have hsq : IntegrableOn (fun x => ‖p x - m‖ ^ 2) (Ioc 0 X) := by
      have h3 := (memLp_Ioc hqL le_rfl (b := X)).norm.integrable_sq
      refine h3.congr ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_))
      simp only [hq]; rw [indicator_of_mem hx]
    have h4 : ∫ x in Ioc (0:ℝ) X, ‖p x - m‖ ^ 2 = 0 := by
      have i1 : IntervalIntegrable (fun x => H1.d u x * conj (p x - m)) volume 0 X := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hX.le]
        have h3 : Integrable (fun x => H1.d u x * conj (q x)) μp :=
          (L2.memLp _).integrable_mul (H1.memLp_conj hqL)
        have h3' : IntegrableOn (fun x => H1.d u x * conj (q x)) (Ioc 0 X) :=
          h3.mono_measure (Measure.restrict_mono Ioc_sub le_rfl)
        refine h3'.congr ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_))
        simp only [hq]; rw [indicator_of_mem hx]
      have i2 : IntervalIntegrable (fun x => prim g x * conj (p x - m)) volume 0 X :=
        hpm.continuousOn_mul (prim_continuous (L2.memLp g)).continuousOn
      have h5 : ∫ x in (0:ℝ)..X, p x * conj (p x - m) = 0 := by
        have : ∀ x, p x * conj (p x - m) = H1.d u x * conj (p x - m) + prim g x * conj (p x - m) := by
          intro x; simp only [hp]; ring
        simp_rw [this]
        rw [intervalIntegral.integral_add i1 i2, h1]; ring
      have hpX : ∫ x in (0:ℝ)..X, (p x - m) = 0 := by
        have h8 := hq0 X le_rfl
        rw [prim_of_nonneg _ hX.le] at h8
        rw [← h8, intervalIntegral.integral_of_le hX.le, intervalIntegral.integral_of_le hX.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht => (indicator_of_mem ht (fun x => p x - m)).symm
      have h6 : ∫ x in (0:ℝ)..X, m * conj (p x - m) = 0 := by
        rw [intervalIntegral.integral_const_mul]
        have : ∫ x in (0:ℝ)..X, conj (p x - m) = conj (∫ x in (0:ℝ)..X, (p x - m)) := by
          rw [intervalIntegral.integral_of_le hX.le, intervalIntegral.integral_of_le hX.le, integral_conj]
        rw [this, hpX, map_zero, mul_zero]
      have i3 : IntervalIntegrable (fun x => p x * conj (p x - m)) volume 0 X := by
        refine (i1.add i2).congr (fun x _ => ?_)
        simp only [hp, Pi.add_apply]; ring
      have h7 : ((∫ x in Ioc (0:ℝ) X, ‖p x - m‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [← integral_complex_ofReal, ← intervalIntegral.integral_of_le hX.le]
        have : ∀ x, ((‖p x - m‖ ^ 2 : ℝ) : ℂ) = p x * conj (p x - m) - m * conj (p x - m) := by
          intro x; rw [← sub_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [this]
        rw [intervalIntegral.integral_sub i3 (hpm.const_mul m), h5, h6, sub_zero]
      exact_mod_cast h7
    refine ⟨m, ?_⟩
    have h6 := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hsq).1 h4
    have h7 := (ae_restrict_iff' measurableSet_Ioc).1 h6
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    filter_upwards [h7] with x hx h0 hxX
    have := hx ⟨h0, hxX⟩
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  obtain ⟨m, hm⟩ := key 1 one_pos
  have hall : ∀ n : ℕ, ∀ᵐ x : ℝ ∂μp, x ≤ n + 1 → p x = m := by
    intro n
    obtain ⟨m', hm'⟩ := key (n + 1) (by positivity)
    have : m' = m := by
      have h1 : ∀ᵐ x ∂μp, x ≤ 1 → m' = m := by
        filter_upwards [hm, hm'] with x a b hx
        rw [← a hx, ← b (hx.trans (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]))]
      have h2 := (ae_restrict_iff' measurableSet_Ioi).1 h1
      by_contra hne
      have h3 : ∀ᵐ x : ℝ, x ∉ Ioc (0:ℝ) 1 := by
        filter_upwards [h2] with x hx h' using hne (hx h'.1 h'.2)
      have h4 : volume (Ioc (0:ℝ) 1) = 0 := by
        rw [ae_iff] at h3; simpa only [not_not, setOf_mem_eq] using h3
      simp at h4
    rwa [this] at hm'
  have hfin : ∀ᵐ x ∂μp, p x = m := by
    filter_upwards [ae_all_iff.2 hall] with x hx
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact hx n (by linarith)
  refine ⟨⟨WithLp.toLp 2 (H1.d u, -g), m, ?_⟩, rfl, rfl⟩
  have h2 : ((-g : L2) : ℝ → ℂ) =ᵐ[μp] fun x => (-1) * g x := by
    filter_upwards [Lp.coeFn_neg g] with x hx; rw [hx]; simp
  filter_upwards [hfin] with x hx
  change H1.d u x = m + prim (-g : L2) x
  rw [prim_congr h2, prim_smul, ← hx]
  simp only [hp]; ring

theorem regularity_neumann {u u1 : H1} (e : H1.toL2 u1 = H1.d u)
    (h : ∀ v : H1, ⟪H1.d v, H1.d u⟫ = ⟪H1.toL2 v, -H1.d u1⟫) : H1.f u1 0 = 0 := by
  have h1 := h (H1.expE one_pos)
  have h2 := H1.ibp_inner u1 (H1.expE one_pos)
  rw [e, h1, inner_neg_right, neg_add_cancel, H1.expE_f one_pos le_rfl] at h2
  simpa using h2.symm

/-! ### Products of `H¹` functions with `C¹` functions -/

/-- `m` is bounded, continuous, differentiable on `(0,∞)` with bounded continuous derivative `m'`. -/
structure C1b (m m' : ℝ → ℝ) : Prop where
  bm : BddM m
  bm' : BddM m'
  cont : Continuous m
  cont' : Continuous m'
  der : ∀ x > 0, HasDerivAt m (m' x) x

theorem C1b.eq_int {m m' : ℝ → ℝ} (h : C1b m m') {x : ℝ} (hx : 0 ≤ x) :
    m x = m 0 + ∫ t in (0:ℝ)..x, m' t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx h.cont.continuousOn
    (fun t ht => h.der t ht.1) (h.cont'.intervalIntegrable _ _)]; ring

/-- the product `m u` in `H¹` -/
def mulH {m m' : ℝ → ℝ} (h : C1b m m') (u : H1) : H1 :=
  H1.mk (fun x => (m x : ℂ) * H1.f u x) (fun x => (m' x : ℂ) * H1.f u x + (m x : ℂ) * H1.d u x)
    (memLp_mul h.bm (H1.f_memLp u))
    ((memLp_mul h.bm' (H1.f_memLp u)).add (memLp_mul h.bm (L2.memLp _)))
    (fun x hx => by
      have h1 := prim_mul (u := fun t => (m' t : ℂ)) (v := H1.d u) hx.le
        ((Complex.continuous_ofReal.comp h.cont').intervalIntegrable _ _)
        (L2.intInt _ le_rfl hx.le) (m 0) (H1.f u 0)
      have e1 : ∀ t, 0 ≤ t → (m 0 : ℂ) + ∫ s in (0:ℝ)..t, (m' s : ℂ) = m t := by
        intro t ht
        rw [h.eq_int ht, intervalIntegral.integral_ofReal]; push_cast; rfl
      rw [e1 x hx.le, ← H1.f_eq_int u hx.le] at h1
      rw [h1]
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx.le] at ht
      simp only
      rw [e1 t ht.1, ← H1.f_eq_int u ht.1])

theorem mulH_f {m m' : ℝ → ℝ} (h : C1b m m') (u : H1) {x : ℝ} (hx : 0 ≤ x) :
    H1.f (mulH h u) x = m x * H1.f u x :=
  H1.mk_f ((Complex.continuous_ofReal.comp h.cont).mul (H1.f_continuous u)).continuousOn hx

theorem mulH_d {m m' : ℝ → ℝ} (h : C1b m m') (u : H1) :
    (H1.d (mulH h u) : ℝ → ℂ) =ᵐ[μp] fun x => (m' x : ℂ) * H1.f u x + (m x : ℂ) * H1.d u x :=
  H1.mk_d

theorem mulH_toL2 {m m' : ℝ → ℝ} (h : C1b m m') (u : H1) :
    H1.toL2 (mulH h u) = mulL m (H1.toL2 u) := by
  apply Lp.ext
  filter_upwards [H1.ae_eq (mulH h u), mulL_ae h.bm (H1.toL2 u), H1.ae_eq u, ae_μp_pos] with x a b c d
  rw [a, b, c, mulH_f h u d.le]

theorem mulH_dL2 {m m' : ℝ → ℝ} (h : C1b m m') (u : H1) :
    H1.d (mulH h u) = mulL m' (H1.toL2 u) + mulL m (H1.d u) := by
  apply Lp.ext
  filter_upwards [mulH_d h u, mulL_ae h.bm' (H1.toL2 u), H1.ae_eq u, mulL_ae h.bm (H1.d u),
    Lp.coeFn_add (mulL m' (H1.toL2 u)) (mulL m (H1.d u))] with x a b c d e
  rw [a, e, Pi.add_apply, b, c, d]

theorem Prof.C1F {c C : ℝ} (P : Prof c C) : C1b P.F P.F1 :=
  ⟨P.bddF, P.bddF1, P.F_cont, P.F1_cont, P.hF⟩

theorem Prof.C1F1 {c C : ℝ} (P : Prof c C) : C1b P.F1 (fun x => -(P.V x * P.F x)) where
  bm := P.bddF1
  bm' := .of_continuous (P.V_cont.mul P.F_cont).neg ⟨C * C, fun x hx => by
    rw [abs_neg, abs_mul, abs_of_nonneg (P.F_nonneg hx.le)]
    exact mul_le_mul (P.V_le hx.le) (P.F_le x hx.le) (P.F_nonneg hx.le) P.C_pos.le⟩
  cont := P.F1_cont
  cont' := (P.V_cont.mul P.F_cont).neg
  der := P.hF1

/-- weak `L_D^{-1} ∂ₓ : L² → H¹₀` -/
def LDdx (k : ℝ) : L2 →L[ℂ] H10 :=
  -(ContinuousLinearMap.inverse (LapOp0 k)).comp
    ((H10.subtypeL).adjoint.comp (H1.d).adjoint)

theorem ipk_LDdx {k : ℝ} (hk : 0 < k) (g : L2) (v : H10) :
    ipk k (LDdx k g : H1) v = -⟪H1.d (v : H1), g⟫ := by
  rw [← inner_LapOp0]
  simp only [LDdx, neg_apply, map_neg, ContinuousLinearMap.comp_apply]
  rw [LapOp0_inverse hk, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  congr 1
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

theorem mulL_add_inner {m : ℝ → ℝ} (hm : BddM m) (f g : L2) :
    ⟪f, mulL m g⟫ = ∫ x in Ioi (0:ℝ), (m x : ℂ) * (g x * conj (f x)) := by
  rw [L2.inner_eq]
  apply integral_congr_ae
  filter_upwards [mulL_ae hm g] with x hx
  rw [hx]; ring

theorem inner_mulL_swap {m : ℝ → ℝ} (hm : BddM m) (f g : L2) :
    ⟪mulL m f, g⟫ = ⟪f, mulL m g⟫ := mulL_symm hm f g

theorem mulL_mulL {m n p : ℝ → ℝ} (hm : BddM m) (hn : BddM n) (hp : BddM p)
    (h : ∀ x > 0, p x = m x * n x) (g : L2) : mulL m (mulL n g) = mulL p g := by
  apply Lp.ext
  filter_upwards [mulL_ae hm (mulL n g), mulL_ae hn g, mulL_ae hp g, ae_μp_pos] with x a b d e
  rw [a, b, d, h x e]; push_cast; ring

/-- For `ψ ∈ H²`: `L_D^{-1} (F M ψ) = F ψ + 2 L_D^{-1}(F'ψ)'` (equation (2.4) of the paper). -/
theorem LDinv_FM {c C : ℝ} (P : Prof c C) {k : ℝ} (hk : 0 < k) {ψ ψ1 : H1}
    (h1 : H1.toL2 ψ1 = H1.d ψ) :
    (LDinv k (mulL P.F ((k:ℂ) ^ 2 • H1.toL2 ψ - H1.d ψ1 - mulL P.V (H1.toL2 ψ))) : H1) =
      mulH P.C1F ψ + (2:ℂ) • (LDdx k (mulL P.F1 (H1.toL2 ψ)) : H1) := by
  have h0 : mulH P.C1F ψ ∈ H10 := by
    rw [mem_H10, mulH_f _ _ le_rfl, P.F0]; simp
  have := LDinv_unique hk (g := mulL P.F ((k:ℂ) ^ 2 • H1.toL2 ψ - H1.d ψ1 - mulL P.V (H1.toL2 ψ)))
    (u := ⟨mulH P.C1F ψ, h0⟩ + (2:ℂ) • LDdx k (mulL P.F1 (H1.toL2 ψ))) ?_
  · rw [← this]; rfl
  · intro v
    have e1 : ipk k ((⟨mulH P.C1F ψ, h0⟩ + (2:ℂ) • LDdx k (mulL P.F1 (H1.toL2 ψ)) : H10) : H1) v =
        ipk k (mulH P.C1F ψ) v + 2 * ipk k (LDdx k (mulL P.F1 (H1.toL2 ψ)) : H1) v := by
      simp only [ipk, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, inner_add_right,
        inner_smul_right]; ring
    rw [e1, ipk_LDdx hk]
    have hv : H1.f (v:H1) 0 = 0 := v.2
    -- integrate `(F ψ1) v̄` and `(F' ψ) v̄` by parts
    have a1 := H1.ibp_inner (mulH P.C1F ψ1) (v:H1)
    have a2 := H1.ibp_inner (mulH P.C1F1 ψ) (v:H1)
    rw [hv, map_zero, zero_mul, neg_zero, mulH_toL2, mulH_dL2, h1] at a1
    rw [hv, map_zero, zero_mul, neg_zero, mulH_toL2, mulH_dL2] at a2
    unfold ipk
    rw [mulH_toL2, mulH_dL2]
    have a3 : mulL (fun x => -(P.V x * P.F x)) (H1.toL2 ψ) = -mulL P.F (mulL P.V (H1.toL2 ψ)) := by
      apply Lp.ext
      filter_upwards [mulL_ae P.C1F1.bm' (H1.toL2 ψ), mulL_ae P.bddF (mulL P.V (H1.toL2 ψ)),
        mulL_ae P.bddV (H1.toL2 ψ), Lp.coeFn_neg (mulL P.F (mulL P.V (H1.toL2 ψ)))] with x a b c d
      rw [a, d, Pi.neg_apply, b, c]; push_cast; ring
    rw [a3] at a2
    simp only [map_sub, map_smul, inner_add_right, inner_sub_right, inner_smul_right,
      inner_neg_right] at a1 a2 ⊢
    linear_combination a1 - a2

end

end Tearing
