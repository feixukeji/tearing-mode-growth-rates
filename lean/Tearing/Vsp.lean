import Tearing.Bar

/-! # The viscous pencils on `H¹ × (H² ∩ H¹₀)` and the viscous operators -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `H² ∩ H¹₀`, as pairs `(ξ, ξ')` -/
def H2D : Submodule ℂ (WithLp 2 (H10 × H1)) :=
  ((H1.d.comp H10.subtypeL).comp (WithLp.fstL 2 ℂ H10 H1) - H1.toL2.comp (WithLp.sndL 2 ℂ H10 H1)).ker

instance (priority := 3000) : NormedAddCommGroup H2D := inferInstance
instance (priority := 3000) : InnerProductSpace ℂ H2D := inferInstance
instance : CompleteSpace H2D :=
  (((H1.d.comp H10.subtypeL).comp (WithLp.fstL 2 ℂ H10 H1) - H1.toL2.comp (WithLp.sndL 2 ℂ H10 H1)).isClosed_ker).completeSpace_coe

theorem mem_H2D (u : WithLp 2 (H10 × H1)) : u ∈ H2D ↔ H1.toL2 u.snd = H1.d (u.fst : H1) := by
  unfold H2D; rw [LinearMap.mem_ker]
  exact sub_eq_zero.trans eq_comm

/-- the space of pairs `(ψ, ξ) ∈ H¹ × (H² ∩ H¹₀)` -/
abbrev HV := WithLp 2 (H1 × H2D)
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 3000) : NormedAddCommGroup HV := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 3000) : InnerProductSpace ℂ HV := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 3000) : NormedSpace ℂ HV := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 3000) : CompleteSpace HV := inferInstance

namespace HV
/-- `ξ'` -/
def x1 : HV →L[ℂ] H1 := (WithLp.sndL 2 ℂ H10 H1).comp (H2D.subtypeL.comp (WithLp.sndL 2 ℂ H1 H2D))

theorem norm_j (U : HV) : ‖HH.mk U.fst (U.snd : WithLp 2 (H10 × H1)).fst‖ ^ 2 + ‖x1 U‖ ^ 2 = ‖U‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2 U, HH.norm_sq]
  have : ‖U.snd‖ ^ 2 = ‖(U.snd : WithLp 2 (H10 × H1)).fst‖ ^ 2 + ‖(U.snd : WithLp 2 (H10 × H1)).snd‖ ^ 2 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2]; rfl
  rw [this, ← add_assoc]; rfl

/-- the pair `(ψ, ξ)` in `H¹ × H¹₀` -/
def j : HV →L[ℂ] HH := LinearMap.mkContinuous
  { toFun := fun U => HH.mk U.fst (U.snd : WithLp 2 (H10 × H1)).fst
    map_add' := fun U W => rfl
    map_smul' := fun a U => rfl } 1 fun U => by
      rw [one_mul]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      have := norm_j U
      have h2 := sq_nonneg ‖x1 U‖
      change ‖HH.mk U.fst (U.snd : WithLp 2 (H10 × H1)).fst‖ ^ 2 ≤ _; linarith

theorem norm_sq (U : HV) : ‖U‖ ^ 2 = ‖j U‖ ^ 2 + ‖x1 U‖ ^ 2 := (norm_j U).symm

theorem x1_eq (U : HV) : H1.toL2 (x1 U) = H1.d (HH.x (j U)) := (mem_H2D _).1 U.snd.2

theorem ext_j {U W : HV} (h : j U = j W) : U = W := by
  have h1 : x1 U = x1 W := H1.toL2_injective (by rw [x1_eq, x1_eq, h])
  have : ‖U - W‖ ^ 2 = 0 := by rw [norm_sq, map_sub, map_sub, h, h1]; simp
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

/-- constructor -/
def mk (ψ : H1) (ξ : H10) (ξ1 : H1) (h : H1.toL2 ξ1 = H1.d (ξ : H1)) : HV :=
  WithLp.toLp 2 (ψ, ⟨WithLp.toLp 2 (ξ, ξ1), (mem_H2D _).2 h⟩)
@[simp] theorem j_mk (ψ : H1) (ξ : H10) (ξ1 : H1) (h) : j (mk ψ ξ ξ1 h) = HH.mk ψ ξ := rfl
@[simp] theorem x1_mk (ψ : H1) (ξ : H10) (ξ1 : H1) (h) : x1 (mk ψ ξ ξ1 h) = ξ1 := rfl

/-- `L ξ = k²ξ - ξ''` -/
def Lx (k : ℝ) : HV →L[ℂ] L2 := (k:ℂ) ^ 2 • (H1.toL2.comp (HH.x.comp j)) - H1.d.comp x1
theorem Lx_apply (k : ℝ) (U : HV) : Lx k U = (k:ℂ) ^ 2 • H1.toL2 (HH.x (j U)) - H1.d (x1 U) := rfl

/-- `ψ(0)` -/
def p0 : HV →L[ℂ] ℂ := HH.p0.comp j
theorem p0_apply (U : HV) : p0 U = HH.p0 (j U) := rfl

/-- integration by parts: `⟨φ, ζ⟩_k = ∫ φ L ζ̄` -/
theorem ipk_Lx (k : ℝ) (φ : H10) (W : HV) : ipk k (φ : H1) (HH.x (j W)) = ⟪Lx k W, H1.toL2 (φ : H1)⟫ := by
  have h := H1.ibp_inner (φ : H1) (x1 W)
  rw [show H1.f (φ : H1) 0 = 0 from φ.2, mul_zero, neg_zero, x1_eq] at h
  rw [Lx_apply, inner_sub_left, inner_smul_left]; unfold ipk
  simp only [map_pow, Complex.conj_ofReal]
  linear_combination h

theorem norm_le (k : ℝ) (U : HV) : ‖U‖ ^ 2 ≤ (2 + 2 * k ^ 4) * ‖j U‖ ^ 2 + 2 * ‖Lx k U‖ ^ 2 := by
  rw [norm_sq, H1.norm_sq (x1 U), x1_eq]
  have h1 : H1.d (x1 U) = (k:ℂ) ^ 2 • H1.toL2 (HH.x (j U)) - Lx k U := by rw [Lx_apply]; abel
  have h2 : ‖H1.d (x1 U)‖ ≤ k ^ 2 * ‖H1.toL2 (HH.x (j U))‖ + ‖Lx k U‖ := by
    rw [h1]; refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h3 := HH.norm_sq (j U)
  have h4 := H1.norm_sq (HH.x (j U))
  have h5 : ‖H1.d (x1 U)‖ ^ 2 ≤ 2 * (k ^ 4 * ‖H1.toL2 (HH.x (j U))‖ ^ 2) + 2 * ‖Lx k U‖ ^ 2 := by
    have : ‖H1.d (x1 U)‖ ^ 2 ≤ (k ^ 2 * ‖H1.toL2 (HH.x (j U))‖ + ‖Lx k U‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (k ^ 2 * ‖H1.toL2 (HH.x (j U))‖ - ‖Lx k U‖)]
  have h6 : ‖H1.toL2 (HH.x (j U))‖ ^ 2 ≤ ‖j U‖ ^ 2 := by nlinarith [sq_nonneg ‖HH.p1 (j U)‖, sq_nonneg ‖H1.d (HH.x (j U))‖]
  have h7 : ‖H1.d (HH.x (j U))‖ ^ 2 ≤ ‖j U‖ ^ 2 := by nlinarith [sq_nonneg ‖HH.p1 (j U)‖, sq_nonneg ‖H1.toL2 (HH.x (j U))‖]
  have h8 : k ^ 4 * ‖H1.toL2 (HH.x (j U))‖ ^ 2 ≤ k ^ 4 * ‖j U‖ ^ 2 := by gcongr
  linarith

/-- `L : H² ∩ H¹₀ → L²` is onto -/
theorem Lx_surj {k : ℝ} (hk : 0 < k) (h : L2) : ∃ W : HV, HH.p1 (j W) = 0 ∧ Lx k W = h := by
  set ζ := LDinv k h with hζ
  have w : ∀ v : H10, ⟪H1.d (v:H1), H1.d (ζ:H1)⟫ = ⟪H1.toL2 (v:H1), h - (k:ℂ) ^ 2 • H1.toL2 (ζ:H1)⟫ := fun v => by
    have := ipk_LDinv hk h v
    rw [← hζ] at this; unfold ipk at this
    rw [inner_sub_right, inner_smul_right]; linear_combination this
  obtain ⟨ζ1, r1, r2⟩ := regularity w
  refine ⟨mk 0 ζ ζ1 r1, rfl, ?_⟩
  rw [Lx_apply, j_mk, x1_mk, r2]; simp only [HH.x_mk]; abel

end HV

variable {c C : ℝ} (P : Prof c C)

/-- the viscous correction `(νz/k²) ⟨L ξ, L ζ⟩` -/
def NuOp (k : ℝ) : HV →L[ℂ] HV := (HV.Lx k).adjoint.comp (HV.Lx k)
theorem inner_NuOp (k : ℝ) (U W : HV) : ⟪W, NuOp k U⟫ = ⟪HV.Lx k W, HV.Lx k U⟫ := by
  unfold NuOp; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- pull-back of an operator on `H¹ × H¹₀` -/
def pull (T : HH →L[ℂ] HH) : HV →L[ℂ] HV := (HV.j).adjoint.comp (T.comp HV.j)
theorem inner_pull (T : HH →L[ℂ] HH) (U W : HV) : ⟪W, pull T U⟫ = ⟪HV.j W, T (HV.j U)⟫ := by
  unfold pull; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]; rfl

/-- viscous pencil, constant resistivity -/
def PcV (k η ν : ℝ) (z : ℂ) : HV →L[ℂ] HV := pull (PcOp P k η z) + (ν * z / k ^ 2 : ℂ) • NuOp k
/-- viscous pencil, transported resistivity -/
def PtV (k η ν : ℝ) (z : ℂ) : HV →L[ℂ] HV := pull (PtOp P k η z) + (ν * z / k ^ 2 : ℂ) • NuOp k

theorem inner_PcV (k η ν : ℝ) (z : ℂ) (U W : HV) : ⟪W, PcV P k η ν z U⟫ = ⟪HV.j W, PcOp P k η z (HV.j U)⟫ + ν * z / k ^ 2 * ⟪HV.Lx k W, HV.Lx k U⟫ := by
  unfold PcV; rw [add_apply, smul_apply, inner_add_right, inner_smul_right, inner_pull, inner_NuOp]
theorem inner_PtV (k η ν : ℝ) (z : ℂ) (U W : HV) : ⟪W, PtV P k η ν z U⟫ = ⟪HV.j W, PtOp P k η z (HV.j U)⟫ + ν * z / k ^ 2 * ⟪HV.Lx k W, HV.Lx k U⟫ := by
  unfold PtV; rw [add_apply, smul_apply, inner_add_right, inner_smul_right, inner_pull, inner_NuOp]

/-- coercivity in the right half-plane -/
theorem coercive_aux2 {k ν : ℝ} (hk : 0 < k) (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) : ∃ d > 0, ∀ (U : HV) (α β ω : ℝ),
    min 1 (k ^ 2) * ‖HH.p1 (HV.j U)‖ ^ 2 ≤ α → min 1 (k ^ 2) * ‖HH.x (HV.j U)‖ ^ 2 ≤ β → ν / k ^ 2 * ‖HV.Lx k U‖ ^ 2 ≤ ω →
      d * ‖U‖ ^ 2 ≤ ‖(α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β‖ := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (fun h => by simp [h] at hz)
  set d1 := z.re / ‖z‖ * min 1 (‖z‖ ^ 2 / k ^ 2) * min 1 (k ^ 2) with hd1
  have hd10 : 0 < d1 := mul_pos (mul_pos (div_pos hz hz0) (lt_min one_pos (by positivity))) (lt_min one_pos (by positivity))
  set d2 := ‖z‖ * (ν / k ^ 2) with hd2
  have hd20 : 0 < d2 := by positivity
  set E := (2 + 2 * k ^ 4) / d1 + 2 / d2 with hE
  have hE0 : 0 < E := by positivity
  refine ⟨1 / E, by positivity, fun U α β ω hα hβ hω => ?_⟩
  have hω0 : 0 ≤ ω := le_trans (by positivity) hω
  have h1 := coercive_aux hk hz (HV.j U) hω0 hα hβ
  rw [← hd1] at h1
  set S := ‖(α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β‖ with hS
  have hα0 : 0 ≤ α := le_trans (by positivity) hα
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have h2 : d2 * ‖HV.Lx k U‖ ^ 2 ≤ S := by
    have e : (conj z * ((α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β)).re = z.re * α + ‖z‖ ^ 2 * ω + z.re * (‖z‖ ^ 2 / k ^ 2 * β) := by
      have e1 : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have : conj z * ((α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β) = conj z * (α:ℝ) + (conj z * z) * ω + z * ((conj z * z) / k ^ 2 * β) := by ring
      rw [this, e1]
      have e2 : z * ((‖z‖ ^ 2 : ℝ) / k ^ 2 * β : ℂ) = z * ((‖z‖ ^ 2 / k ^ 2 * β : ℝ) : ℂ) := by push_cast; ring
      have e3 : (((‖z‖ ^ 2 : ℝ) : ℂ) * ω) = ((‖z‖ ^ 2 * ω : ℝ) : ℂ) := by push_cast; ring
      rw [e2, e3]; simp only [Complex.add_re, Complex.re_mul_ofReal, Complex.conj_re, Complex.ofReal_re]
    have h3 : (conj z * ((α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β)).re ≤ ‖z‖ * S := by
      refine (Complex.re_le_norm _).trans (le_of_eq ?_); rw [norm_mul, RCLike.norm_conj]
    rw [e] at h3
    have h4 : 0 ≤ z.re * α := by positivity
    have h5 : 0 ≤ z.re * (‖z‖ ^ 2 / k ^ 2 * β) := by positivity
    have h6 : ‖z‖ * (‖z‖ * ω) ≤ ‖z‖ * S := by nlinarith
    have h7 := le_of_mul_le_mul_left h6 hz0
    refine le_trans ?_ h7
    rw [hd2, mul_assoc]; gcongr
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hE0]
  have h3 := HV.norm_le k U
  have h4 : ‖HV.j U‖ ^ 2 ≤ S / d1 := by rw [le_div_iff₀ hd10]; linarith
  have h5 : ‖HV.Lx k U‖ ^ 2 ≤ S / d2 := by rw [le_div_iff₀ hd20]; linarith
  calc _ ≤ (2 + 2 * k ^ 4) * (S / d1) + 2 * (S / d2) := h3.trans (by gcongr)
    _ = _ := by rw [hE]; ring

theorem PcOp_split (k η : ℝ) (z : ℂ) : ∃ A K : HH →L[ℂ] HH, PcOp P k η z = A + K ∧ IsCompactOperator K ∧
    ∀ U, ⟪U, A U⟫ = (nk2 k (HH.p1 U) : ℂ) + z * (‖wL P U‖ ^ 2 / η : ℝ) + z ^ 2 / k ^ 2 * nk2 k (HH.x U) := by
  let A : HH →L[ℂ] HH := (HH.p1).adjoint.comp ((LapOp k).comp HH.p1) +
    ((z / η) • (wL P).adjoint.comp (wL P)) +
    (z ^ 2 / k ^ 2 : ℂ) • (HH.x).adjoint.comp ((LapOp k).comp HH.x)
  let K : HH →L[ℂ] HH := -((H1.toL2.comp HH.p1).adjoint.comp
      ((mulL P.V).comp (H1.toL2.comp HH.p1))) +
    (wL P).adjoint.comp ((mulL P.V).comp (H1.toL2.comp HH.p1))
  refine ⟨A, K, ?_, cop_add (cop_neg (cop_comp _ (compact_V P))) (cop_comp _ (compact_V P)), fun U => ?_⟩
  · ext1 U
    apply ext_inner_left ℂ; intro W
    rw [inner_PcOp]
    simp only [A, K, add_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
      inner_add_right, inner_neg_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      inner_LapOp, Pc, Qs, wL_apply]
    ring
  · simp only [A, add_apply, ContinuousLinearMap.comp_apply, smul_apply, inner_add_right,
      inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_LapOp, ipk_self]
    rw [inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; ring

theorem PtOp_split (k η : ℝ) (z : ℂ) : ∃ A K : HH →L[ℂ] HH, PtOp P k η z = A + K ∧ IsCompactOperator K ∧
    ∀ U, ⟪U, A U⟫ = (nk2 k (HH.p1 U) : ℂ) + z * (0 : ℝ) + z ^ 2 / k ^ 2 * nk2 k (HH.x U) := by
  let A : HH →L[ℂ] HH := (HH.p1).adjoint.comp ((LapOp k).comp HH.p1) +
    (z ^ 2 / k ^ 2 : ℂ) • (HH.x).adjoint.comp ((LapOp k).comp HH.x)
  let K : HH →L[ℂ] HH := -((H1.toL2.comp HH.p1).adjoint.comp
      ((mulL P.V).comp (H1.toL2.comp HH.p1))) +
    ((z / η) • (wL P).adjoint.comp ((mulL P.r).comp (wL P)) +
      (wL P).adjoint.comp ((mulL P.V).comp (wL P)))
  refine ⟨A, K, ?_, cop_add (cop_neg (cop_comp _ (compact_V P))) (cop_add (cop_smul _ (cop_comp _
      (compact_wL P P.bddr P.r_tendsto))) (cop_comp _ (compact_wL P P.bddV P.V_tendsto))), fun U => ?_⟩
  · ext1 U
    apply ext_inner_left ℂ; intro W
    rw [inner_PtOp]
    simp only [A, K, add_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
      inner_add_right, inner_neg_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      inner_LapOp, Pt, Qs, wL_apply]
    ring
  · simp only [A, add_apply, ContinuousLinearMap.comp_apply, smul_apply, inner_add_right,
      inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_LapOp, ipk_self]
    push_cast; ring

/-- Fredholm of index zero: a pulled-back split operator plus viscosity -/
theorem bij_V {k ν : ℝ} (hk : 0 < k) (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) {T A K : HH →L[ℂ] HH} (hT : T = A + K) (hK : IsCompactOperator K)
    {ω : HH → ℝ} (hω : ∀ U, 0 ≤ ω U) (hA : ∀ U, ⟪U, A U⟫ = (nk2 k (HH.p1 U) : ℂ) + z * (ω U : ℝ) + z ^ 2 / k ^ 2 * nk2 k (HH.x U))
    (hi : Function.Injective (pull T + (ν * z / k ^ 2 : ℂ) • NuOp k)) : Function.Bijective (pull T + (ν * z / k ^ 2 : ℂ) • NuOp k) := by
  have e : pull T + (ν * z / k ^ 2 : ℂ) • NuOp k = (pull A + (ν * z / k ^ 2 : ℂ) • NuOp k) + pull K := by
    apply ContinuousLinearMap.ext; intro U
    refine ext_inner_left ℂ fun W => ?_
    simp only [add_apply, inner_add_right, inner_pull, hT]; ring
  have hK' : IsCompactOperator (pull K) := (hK.comp_clm HV.j).clm_comp (HV.j).adjoint
  rw [e] at hi ⊢
  obtain ⟨d, hd, h⟩ := coercive_aux2 hk hν hz
  refine bijective_of_compact_perturbation (bijective_of_coercive _ hd fun U => ?_) hK' hi
  refine (h U _ _ (ω (HV.j U) + ν / k ^ 2 * ‖HV.Lx k U‖ ^ 2) (nk2_ge _) (nk2_ge _) (le_add_of_nonneg_left (hω _))).trans (le_of_eq ?_)
  congr 1
  rw [add_apply, smul_apply, inner_add_right, inner_smul_right, inner_pull, inner_NuOp, hA, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; ring

theorem PcV_bij {k η ν : ℝ} (hk : 0 < k) (hη : 0 < η) (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re)
    (hi : Function.Injective (PcV P k η ν z)) : Function.Bijective (PcV P k η ν z) := by
  obtain ⟨A, K, h1, h2, h3⟩ := PcOp_split P k η z
  exact bij_V hk hν hz h1 h2 (ω := fun U => ‖wL P U‖ ^ 2 / η) (fun U => by positivity) h3 hi

theorem PtV_bij {k η ν : ℝ} (hk : 0 < k) (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re)
    (hi : Function.Injective (PtV P k η ν z)) : Function.Bijective (PtV P k η ν z) := by
  obtain ⟨A, K, h1, h2, h3⟩ := PtOp_split P k η z
  exact bij_V hk hν hz h1 h2 (ω := fun U => 0) (fun U => le_rfl) h3 hi

theorem injective_iff_kerV (T : HV →L[ℂ] HV) :
    Function.Injective T ↔ ∀ U, (∀ W, ⟪W, T U⟫ = 0) → U = 0 := by
  rw [injective_iff_map_eq_zero]
  refine forall_congr' fun U => ⟨fun h h1 => h (ext_inner_left ℂ fun W => by simp [h1 W]),
    fun h h1 => h fun W => by simp [h1]⟩

end

end Tearing
