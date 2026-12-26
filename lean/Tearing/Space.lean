import Tearing.Pencil

/-! # The energy space `H¹ × H¹₀`, operators representing the pencils, and the spectrum -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `𝓗 = H¹ × H¹₀` with the Hilbert norm -/
abbrev HH := WithLp 2 (H1 × H10)

/-- flux component -/
def HH.p1 : HH →L[ℂ] H1 := WithLp.fstL 2 ℂ H1 H10
/-- displacement component -/
def HH.p2 : HH →L[ℂ] H10 := WithLp.sndL 2 ℂ H1 H10
/-- displacement component as an element of `H¹` -/
def HH.x : HH →L[ℂ] H1 := H10.subtypeL.comp HH.p2
/-- pairs -/
def HH.mk (ψ : H1) (ξ : H10) : HH := WithLp.toLp 2 (ψ, ξ)

@[simp] theorem HH.p1_mk (ψ : H1) (ξ : H10) : HH.p1 (HH.mk ψ ξ) = ψ := rfl
@[simp] theorem HH.p2_mk (ψ : H1) (ξ : H10) : HH.p2 (HH.mk ψ ξ) = ξ := rfl
@[simp] theorem HH.x_mk (ψ : H1) (ξ : H10) : HH.x (HH.mk ψ ξ) = ξ := rfl
theorem HH.mk_eta (U : HH) : HH.mk (HH.p1 U) (HH.p2 U) = U := rfl
theorem HH.x_eq (U : HH) : HH.x U = (HH.p2 U : H1) := rfl
theorem HH.x_mem (U : HH) : HH.x U ∈ H10 := (HH.p2 U).2

theorem HH.ext' {U W : HH} (h1 : HH.p1 U = HH.p1 W) (h2 : HH.x U = HH.x W) : U = W := by
  have h3 : HH.p2 U = HH.p2 W := Subtype.ext h2
  rw [← HH.mk_eta U, ← HH.mk_eta W, h1, h3]

theorem HH.norm_sq (U : HH) : ‖U‖ ^ 2 = ‖HH.p1 U‖ ^ 2 + ‖HH.x U‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

variable {c C : ℝ} (P : Prof c C)

/-- `w = ψ - F ξ` as an operator -/
def wL : HH →L[ℂ] L2 := H1.toL2.comp HH.p1 - (mulL P.F).comp (H1.toL2.comp HH.x)

theorem wL_apply (U : HH) : wL P U = wv P (HH.p1 U) (HH.x U) := rfl

/-- operator of the pencil `Q(ψ,χ) + ⟨w_*, (T₁ w + T₂ ψ)⟩ + q ⟨ξ,ζ⟩_k` -/
def penOp (k : ℝ) (T1 T2 : L2 →L[ℂ] L2) (q : ℂ) : HH →L[ℂ] HH :=
  (HH.p1).adjoint.comp ((QOp P k).comp HH.p1) +
    (wL P).adjoint.comp (T1.comp (wL P) + T2.comp (H1.toL2.comp HH.p1)) +
    q • (HH.x).adjoint.comp ((LapOp k).comp HH.x)

theorem inner_penOp (k : ℝ) (T1 T2 : L2 →L[ℂ] L2) (q : ℂ) (U W : HH) :
    ⟪W, penOp P k T1 T2 q U⟫ = Qs P k (HH.p1 U) (HH.p1 W) +
      ⟪wL P W, T1 (wL P U) + T2 (H1.toL2 (HH.p1 U))⟫ + q * ipk k (HH.x U) (HH.x W) := by
  simp only [penOp, add_apply, ContinuousLinearMap.comp_apply, smul_apply, inner_add_right,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_QOp, inner_LapOp]

/-- the pencil of `G^t` -/
def PtOp (k η : ℝ) (z : ℂ) : HH →L[ℂ] HH :=
  penOp P k ((z / η) • mulL P.r + mulL P.V) 0 (z ^ 2 / k ^ 2)
/-- the pencil of `G^c` -/
def PcOp (k η : ℝ) (z : ℂ) : HH →L[ℂ] HH :=
  penOp P k ((z / η) • 1) (mulL P.V) (z ^ 2 / k ^ 2)

theorem inner_PtOp (k η : ℝ) (z : ℂ) (U W : HH) :
    ⟪W, PtOp P k η z U⟫ = Pt P k η z (HH.p1 U) (HH.x U) (HH.p1 W) (HH.x W) := by
  rw [PtOp, inner_penOp]; simp [Pt, wL_apply]

theorem inner_PcOp (k η : ℝ) (z : ℂ) (U W : HH) :
    ⟪W, PcOp P k η z U⟫ = Pc P k η z (HH.p1 U) (HH.x U) (HH.p1 W) (HH.x W) := by
  rw [PcOp, inner_penOp]; simp [Pc, wL_apply]

theorem compact_wL {m : ℝ → ℝ} (hm : BddM m) (h0 : Tendsto m atTop (𝓝 0)) :
    IsCompactOperator ((mulL m).comp (wL P)) := by
  have e1 : (mulL m).comp (wL P) = ((mulL m).comp H1.toL2).comp HH.p1 -
      ((mulL (fun x => m x * P.F x)).comp H1.toL2).comp HH.x := by
    ext1 U
    simp only [wL, ContinuousLinearMap.comp_apply, sub_apply, map_sub]
    congr 1
    refine mulL_mulL hm P.bddF ?_ (fun x _ => rfl) _
    exact ⟨hm.meas.mul P.bddF.meas, by
      obtain ⟨K, hK⟩ := hm.bdd
      refine ⟨K * C, fun x hx => ?_⟩
      rw [abs_mul, abs_of_pos (P.F_pos hx)]
      exact mul_le_mul (hK x hx) (P.F_le x hx.le) (P.F_pos hx).le ((abs_nonneg _).trans (hK x hx))⟩
  have hb : BddM (fun x => m x * P.F x) := ⟨hm.meas.mul P.bddF.meas, by
      obtain ⟨K, hK⟩ := hm.bdd
      refine ⟨K * C, fun x hx => ?_⟩
      rw [abs_mul, abs_of_pos (P.F_pos hx)]
      exact mul_le_mul (hK x hx) (P.F_le x hx.le) (P.F_pos hx).le ((abs_nonneg _).trans (hK x hx))⟩
  have h1 : Tendsto (fun x => m x * P.F x) atTop (𝓝 0) := by
    simpa using h0.mul P.F_tendsto
  rw [e1]
  exact ((compact_mul hm h0).comp_clm HH.p1).sub ((compact_mul hb h1).comp_clm HH.x)

theorem compact_V : IsCompactOperator ((mulL P.V).comp (H1.toL2.comp HH.p1)) :=
  (compact_mul P.bddV P.V_tendsto).comp_clm HH.p1

theorem Prof.r_tendsto : Tendsto P.r atTop (𝓝 0) := by
  have := P.F1_tendsto.div_const P.b
  rw [zero_div] at this; exact this

theorem coercive_aux {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.re) {α β ω : ℝ} (U : HH)
    (hω : 0 ≤ ω) (hα : min 1 (k ^ 2) * ‖HH.p1 U‖ ^ 2 ≤ α) (hβ : min 1 (k ^ 2) * ‖HH.x U‖ ^ 2 ≤ β) :
    z.re / ‖z‖ * min 1 (‖z‖ ^ 2 / k ^ 2) * min 1 (k ^ 2) * ‖U‖ ^ 2 ≤
      ‖(α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β‖ := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (fun h => by simp [h] at hz)
  have hm : 0 < min 1 (k ^ 2) := lt_min one_pos (by positivity)
  have hα0 : 0 ≤ α := le_trans (by positivity) hα
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have h1 : (conj z * ((α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β)).re =
      z.re * α + ‖z‖ ^ 2 * ω + z.re * (‖z‖ ^ 2 / k ^ 2 * β) := by
    have e1 : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e2 : conj z * ((α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β) =
        conj z * (α:ℝ) + ((‖z‖ ^ 2 * ω : ℝ) : ℂ) + z * ((‖z‖ ^ 2 / k ^ 2 * β : ℝ) : ℂ) := by
      have : conj z * ((α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β) =
        conj z * (α:ℝ) + (conj z * z) * ω + z * ((conj z * z) / k ^ 2 * β) := by ring
      rw [this, e1]; push_cast; ring
    rw [e2]
    simp only [Complex.add_re, Complex.re_mul_ofReal, Complex.conj_re, Complex.ofReal_re]
  have h2 : (conj z * ((α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β)).re ≤
      ‖z‖ * ‖(α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β‖ := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, RCLike.norm_conj]
  rw [h1] at h2
  set t := min 1 (‖z‖ ^ 2 / k ^ 2) with ht
  have t0 : 0 < t := lt_min one_pos (by positivity)
  have t1 : t ≤ 1 := min_le_left _ _
  have t2 : t ≤ ‖z‖ ^ 2 / k ^ 2 := min_le_right _ _
  have h3 : t * (min 1 (k ^ 2) * ‖U‖ ^ 2) ≤ α + ‖z‖ ^ 2 / k ^ 2 * β := by
    rw [HH.norm_sq, mul_add, mul_add]
    refine add_le_add ?_ ?_
    · calc _ ≤ 1 * (min 1 (k ^ 2) * ‖HH.p1 U‖ ^ 2) := by gcongr
        _ ≤ α := by linarith
    · exact mul_le_mul t2 hβ (by positivity) (by positivity)
  have h4 : z.re * (t * (min 1 (k ^ 2) * ‖U‖ ^ 2)) ≤
      ‖z‖ * ‖(α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β‖ := by
    have := mul_le_mul_of_nonneg_left h3 hz.le
    have h5 : 0 ≤ ‖z‖ ^ 2 * ω := by positivity
    linarith
  calc _ = z.re * (t * (min 1 (k ^ 2) * ‖U‖ ^ 2)) / ‖z‖ := by ring
    _ ≤ _ := by rw [div_le_iff₀ hz0]; linarith

theorem cop_add {S T : HH →L[ℂ] HH} (hS : IsCompactOperator S) (hT : IsCompactOperator T) :
    IsCompactOperator (S + T : HH →L[ℂ] HH) := hS.add hT
theorem cop_neg {S : HH →L[ℂ] HH} (hS : IsCompactOperator S) :
    IsCompactOperator (-S : HH →L[ℂ] HH) := hS.neg
theorem cop_smul {S : HH →L[ℂ] HH} (a : ℂ) (hS : IsCompactOperator S) :
    IsCompactOperator (a • S : HH →L[ℂ] HH) := hS.smul a
theorem cop_comp {S : HH →L[ℂ] L2} (B : L2 →L[ℂ] HH) (hS : IsCompactOperator S) :
    IsCompactOperator (B.comp S : HH →L[ℂ] HH) := hS.clm_comp B

set_option maxHeartbeats 800000 in
/-- `P^t_z` is Fredholm of index zero: injective implies bijective. -/
theorem PtOp_bij {k η : ℝ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.re)
    (hi : Function.Injective (PtOp P k η z)) : Function.Bijective (PtOp P k η z) := by
  let A : HH →L[ℂ] HH := (HH.p1).adjoint.comp ((LapOp k).comp HH.p1) +
    (z ^ 2 / k ^ 2 : ℂ) • (HH.x).adjoint.comp ((LapOp k).comp HH.x)
  let K : HH →L[ℂ] HH := -((H1.toL2.comp HH.p1).adjoint.comp
      ((mulL P.V).comp (H1.toL2.comp HH.p1))) +
    ((z / η) • (wL P).adjoint.comp ((mulL P.r).comp (wL P)) +
      (wL P).adjoint.comp ((mulL P.V).comp (wL P)))
  have hAK : PtOp P k η z = A + K := by
    ext1 U
    apply ext_inner_left ℂ; intro W
    rw [inner_PtOp]
    simp only [A, K, add_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
      inner_add_right, inner_neg_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      inner_LapOp, Pt, Qs, wL_apply]
    ring
  have hA : Function.Bijective A := by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (fun h => by simp [h] at hz)
    apply bijective_of_coercive A
      (c := z.re / ‖z‖ * min 1 (‖z‖ ^ 2 / k ^ 2) * min 1 (k ^ 2))
      (mul_pos (mul_pos (div_pos hz hz0) (lt_min one_pos (by positivity)))
        (lt_min one_pos (by positivity)))
    intro U
    refine (coercive_aux hk hz (ω := 0) U le_rfl (nk2_ge (HH.p1 U)) (nk2_ge (HH.x U))).trans
      (le_of_eq ?_)
    congr 1
    simp only [A, add_apply, ContinuousLinearMap.comp_apply, smul_apply, inner_add_right,
      inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_LapOp, ipk_self]
    push_cast; ring
  have hK : IsCompactOperator K :=
    cop_add (cop_neg (cop_comp _ (compact_V P))) (cop_add (cop_smul _ (cop_comp _
      (compact_wL P P.bddr P.r_tendsto))) (cop_comp _ (compact_wL P P.bddV P.V_tendsto)))
  rw [hAK] at hi ⊢
  exact bijective_of_compact_perturbation hA hK hi

set_option maxHeartbeats 800000 in
/-- `P^c_z` is Fredholm of index zero: injective implies bijective. -/
theorem PcOp_bij {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re)
    (hi : Function.Injective (PcOp P k η z)) : Function.Bijective (PcOp P k η z) := by
  let A : HH →L[ℂ] HH := (HH.p1).adjoint.comp ((LapOp k).comp HH.p1) +
    ((z / η) • (wL P).adjoint.comp (wL P)) +
    (z ^ 2 / k ^ 2 : ℂ) • (HH.x).adjoint.comp ((LapOp k).comp HH.x)
  let K : HH →L[ℂ] HH := -((H1.toL2.comp HH.p1).adjoint.comp
      ((mulL P.V).comp (H1.toL2.comp HH.p1))) +
    (wL P).adjoint.comp ((mulL P.V).comp (H1.toL2.comp HH.p1))
  have hAK : PcOp P k η z = A + K := by
    ext1 U
    apply ext_inner_left ℂ; intro W
    rw [inner_PcOp]
    simp only [A, K, add_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
      inner_add_right, inner_neg_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      inner_LapOp, Pc, Qs, wL_apply]
    ring
  have hA : Function.Bijective A := by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (fun h => by simp [h] at hz)
    apply bijective_of_coercive A
      (c := z.re / ‖z‖ * min 1 (‖z‖ ^ 2 / k ^ 2) * min 1 (k ^ 2))
      (mul_pos (mul_pos (div_pos hz hz0) (lt_min one_pos (by positivity)))
        (lt_min one_pos (by positivity)))
    intro U
    refine (coercive_aux hk hz (ω := ‖wL P U‖ ^ 2 / η) U (by positivity) (nk2_ge (HH.p1 U))
      (nk2_ge (HH.x U))).trans (le_of_eq ?_)
    congr 1
    simp only [A, add_apply, ContinuousLinearMap.comp_apply, smul_apply, inner_add_right,
      inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_LapOp, ipk_self]
    rw [inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; ring
  have hK : IsCompactOperator K :=
    cop_add (cop_neg (cop_comp _ (compact_V P))) (cop_comp _ (compact_V P))
  rw [hAK] at hi ⊢
  exact bijective_of_compact_perturbation hA hK hi

theorem injective_iff_ker (T : HH →L[ℂ] HH) :
    Function.Injective T ↔ ∀ U, (∀ W, ⟪W, T U⟫ = 0) → U = 0 := by
  rw [injective_iff_map_eq_zero]
  refine forall_congr' fun U => ⟨fun h h1 => h (ext_inner_left ℂ fun W => by simp [h1 W]),
    fun h h1 => h fun W => by simp [h1]⟩

/-- **Lemma 2.3 (a), (b)** for transported resistivity. -/
theorem Gt_resolvent_iff (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) :
    z ∈ (Gt P.F P.V P.r k η).resolventSet ↔
      ∀ U : HH, (∀ W, ⟪W, PtOp P k η z U⟫ = 0) → U = 0 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [Gt, mem_resolventSet_graph (GtG_single P hP k η)]
  constructor
  · intro h U hU
    obtain ⟨x, hx, hu⟩ := h 0
    have key : ∀ V : HH, (∀ W, ⟪W, PtOp P k η z V⟫ = 0) →
        (HH.p1 V, HH.p2 V, (1 / k : ℂ) • z • HH.p2 V) = x := by
      intro V hV
      apply hu
      refine (Gt_weak P hP hk hη hz0 _ _ _ 0 0 0).2 ⟨by simp, fun χ ζ => ?_⟩
      have := hV (HH.mk χ ζ)
      rw [inner_PtOp] at this
      simp only [HH.p1_mk, HH.x_mk] at this
      rw [HH.x_eq] at this
      rw [this]; simp
    have h1 := (key U hU).trans (key 0 (by simp)).symm
    simp only [Prod.mk.injEq, map_zero] at h1
    exact HH.ext' (by simp [h1.1]) (by rw [HH.x_eq, h1.2.1]; simp)
  · intro h
    have hb := PtOp_bij P (η := η) hk hz ((injective_iff_ker _).2 h)
    rintro ⟨f1, f2, f3⟩
    set R : HH := (wL P).adjoint ((1 / η : ℂ) • mulL P.r (H1.toL2 f1 - mulL P.F (H1.toL2 (f2:H1)))) +
      (1 / k ^ 2 : ℂ) • (HH.x).adjoint (LapOp k ((z • f2 + (k:ℂ) • f3 : H10) : H1)) with hR
    have hRW : ∀ W : HH, ⟪W, R⟫ = ⟪wv P (HH.p1 W) (HH.x W), (1 / η : ℂ) • mulL P.r (H1.toL2 f1 -
        mulL P.F (H1.toL2 (f2:H1)))⟫ + 1 / k ^ 2 * ipk k ((z • f2 + (k:ℂ) • f3 : H10) : H1) (HH.x W) := by
      intro W
      rw [hR, inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right, inner_LapOp, wL_apply]
    obtain ⟨U, hU⟩ := hb.2 R
    refine ⟨(HH.p1 U, HH.p2 U, (1 / k : ℂ) • (z • HH.p2 U - f2)), ?_, ?_⟩
    · refine (Gt_weak P hP hk hη hz0 _ _ _ f1 f2 f3).2 ⟨rfl, fun χ ζ => ?_⟩
      have := hRW (HH.mk χ ζ)
      rw [← hU, inner_PtOp] at this
      exact this
    · rintro ⟨ψ, ξ, φ⟩ hx
      obtain ⟨h1, h2⟩ := (Gt_weak P hP hk hη hz0 ψ ξ φ f1 f2 f3).1 hx
      have : HH.mk ψ ξ = U := by
        apply hb.1
        rw [hU]
        apply ext_inner_left ℂ; intro W
        rw [hRW, inner_PtOp]
        exact h2 (HH.p1 W) (HH.p2 W)
      rw [← this, h1]; rfl

/-- **Lemma 2.3 (a)** and **Lemma 2.2** for constant resistivity: off the kernel of the pencil,
`z` is in the resolvent set. -/
theorem Gc_resolvent_iff {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) :
    z ∈ (Gc P.F P.V k η).resolventSet ↔
      ∀ U : HH, (∀ W, ⟪W, PcOp P k η z U⟫ = 0) → U = 0 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have ekz : (k / z * (z / k) : ℂ) = 1 := by field_simp
  have ekz' : (z / k * (k / z) : ℂ) = 1 := by field_simp
  rw [Gc, mem_resolventSet_graph (GcGraph_single P k η)]
  constructor
  · intro h U hU
    obtain ⟨x, hx, hu⟩ := h 0
    have key : ∀ V : HH, (∀ W, ⟪W, PcOp P k η z V⟫ = 0) →
        (HH.p1 V, (z / k : ℂ) • HH.p2 V) = x := by
      intro V hV
      apply hu
      refine (Gc_weak P hk hη hz0 _ _ 0 0).2 (fun χ ζ => ?_)
      have := hV (HH.mk χ ζ)
      rw [inner_PcOp] at this
      simp only [HH.p1_mk, HH.x_mk] at this
      rw [HH.x_eq] at this
      rw [Submodule.coe_smul, smul_smul, ekz, one_smul, this]; simp
    have h1 := (key U hU).trans (key 0 (by simp)).symm
    simp only [Prod.mk.injEq, map_zero, smul_zero] at h1
    have h2 : HH.p2 U = 0 := by
      have := congrArg (fun y => (k / z : ℂ) • y) h1.2
      simpa only [smul_smul, ekz, one_smul, smul_zero] using this
    exact HH.ext' (by simp [h1.1]) (by rw [HH.x_eq, h2]; simp)
  · intro h
    have hb := PcOp_bij P hk hη hz ((injective_iff_ker _).2 h)
    rintro ⟨a, b⟩
    set R : HH := (1 / η : ℂ) • (wL P).adjoint (H1.toL2 a) +
      (1 / k : ℂ) • (HH.x).adjoint (LapOp k (b : H1)) with hR
    have hRW : ∀ W : HH, ⟪W, R⟫ = 1 / η * ⟪wv P (HH.p1 W) (HH.x W), H1.toL2 a⟫ +
        1 / k * ipk k (b : H1) (HH.x W) := by
      intro W
      rw [hR, inner_add_right, inner_smul_right, inner_smul_right,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
        inner_LapOp, wL_apply]
    obtain ⟨U, hU⟩ := hb.2 R
    refine ⟨(HH.p1 U, (z / k : ℂ) • HH.p2 U), ?_, ?_⟩
    · refine (Gc_weak P hk hη hz0 _ _ a b).2 (fun χ ζ => ?_)
      have := hRW (HH.mk χ ζ)
      rw [← hU, inner_PcOp] at this
      rw [Submodule.coe_smul, smul_smul, ekz, one_smul]
      exact this
    · rintro ⟨ψ, φ⟩ hx
      have h2 := (Gc_weak P hk hη hz0 ψ φ a b).1 hx
      have : HH.mk ψ ((k / z : ℂ) • φ) = U := by
        apply hb.1
        rw [hU]
        apply ext_inner_left ℂ; intro W
        rw [hRW, inner_PcOp]
        exact h2 (HH.p1 W) (HH.p2 W)
      rw [← this]
      simp only [HH.p1_mk, HH.p2_mk, smul_smul, ekz', one_smul]

end

end Tearing
