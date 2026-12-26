import Tearing.Tw3
import Tearing.ThmAii
import Tearing.Att

/-! # A scalar characteristic function for the constant-resistivity pencil near an eigenvalue -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- the vector with `⟨W, Φ⟩ = conj W(0)` -/
def Ph : HH := (HH.p0).adjoint 1
theorem inner_Ph (W : HH) : ⟪W, Ph⟫ = conj (HH.p0 W) := by
  unfold Ph; rw [ContinuousLinearMap.adjoint_inner_right]; simp

/-- the pencil plus the rank-one operator `Φ ⊗ ψ(0)` -/
def Bz (P : Prof c C) (k η : ℝ) (z : ℂ) : HH →L[ℂ] HH := PcOp P k η z + (HH.p0).adjoint.comp HH.p0

theorem Bz_apply (P : Prof c C) (k η : ℝ) (z : ℂ) (U : HH) : Bz P k η z U = PcOp P k η z U + HH.p0 U • Ph := by
  unfold Bz Ph; rw [add_apply, ContinuousLinearMap.comp_apply, ← map_smul]; simp

theorem Bz_bij (P : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re)
    (hi : Function.Injective (Bz P k η z)) : Function.Bijective (Bz P k η z) := by
  let A : HH →L[ℂ] HH := (HH.p1).adjoint.comp ((LapOp k).comp HH.p1) +
    ((z / η) • (wL P).adjoint.comp (wL P)) +
    (z ^ 2 / k ^ 2 : ℂ) • (HH.x).adjoint.comp ((LapOp k).comp HH.x)
  let K : HH →L[ℂ] HH := -((H1.toL2.comp HH.p1).adjoint.comp
      ((mulL P.V).comp (H1.toL2.comp HH.p1))) +
    (wL P).adjoint.comp ((mulL P.V).comp (H1.toL2.comp HH.p1)) + (HH.p0).adjoint.comp HH.p0
  have hAK : Bz P k η z = A + K := by
    ext1 U
    apply ext_inner_left ℂ; intro W
    rw [Bz, add_apply, inner_add_right, inner_PcOp]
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
  have hR : IsCompactOperator ((HH.p0).adjoint.comp HH.p0) := by
    refine IsCompactOperator.clm_comp (f := fun U => HH.p0 U) ?_ (HH.p0).adjoint
    refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, ?_⟩
    exact HH.p0.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Metric.closedBall_mem_nhds _ one_pos)
  have hK : IsCompactOperator K :=
    cop_add (cop_add (cop_neg (cop_comp _ (compact_V P))) (cop_comp _ (compact_V P))) hR
  rw [hAK] at hi ⊢
  exact bijective_of_compact_perturbation hA hK hi

/-- solution of `P_z U + U(0)Φ = Φ` -/
def Uz (P : Prof c C) (k η : ℝ) (z : ℂ) : HH := Ring.inverse (Bz P k η z) Ph

/-- the characteristic function: `P_z U_z = h(z) Φ` with `U_z(0) = 1 - h(z)` -/
def hz (P : Prof c C) (k η : ℝ) (z : ℂ) : ℂ := 1 - HH.p0 (Uz P k η z)

theorem Uz_eq (P : Prof c C) {k η : ℝ} {z : ℂ} (hu : IsUnit (Bz P k η z)) : Bz P k η z (Uz P k η z) = Ph := by
  have := congrArg (fun T : HH →L[ℂ] HH => T Ph) (Ring.mul_inverse_cancel _ hu)
  exact this

theorem Bz_inj (P : Prof c C) {k η : ℝ} {z : ℂ} (hu : IsUnit (Bz P k η z)) : Function.Injective (Bz P k η z) :=
  (ContinuousLinearMap.isUnit_iff_bijective.1 hu).1

theorem Pc_Uz (P : Prof c C) {k η : ℝ} {z : ℂ} (hu : IsUnit (Bz P k η z)) (W : HH) :
    ⟪W, PcOp P k η z (Uz P k η z)⟫ = hz P k η z * conj (HH.p0 W) := by
  have h1 := congrArg (fun V => ⟪W, V⟫) (Uz_eq P hu)
  rw [Bz_apply, inner_add_right, inner_smul_right, inner_Ph] at h1
  unfold hz; linear_combination h1

theorem hz_real (P : Prof c C) {k η s : ℝ} (hu : IsUnit (Bz P k η (s:ℝ))) : (hz P k η (s:ℝ)).im = 0 := by
  have e : HH.J (Uz P k η (s:ℝ)) = Uz P k η (s:ℝ) := by
    apply Bz_inj P hu
    refine ext_inner_left ℂ fun W => ?_
    rw [Uz_eq P hu, Bz_apply, inner_add_right, inner_smul_right]
    have := PcOp_J P k η (s:ℂ) (Uz P k η (s:ℝ)) (HH.J W)
    rw [Complex.conj_ofReal, HH.J_J, Pc_Uz P hu] at this
    rw [this, inner_Ph, HH.p0_J, HH.p0_J]
    unfold hz
    simp only [map_mul, map_sub, map_one, Complex.conj_conj]; ring
  have := HH.p0_J (Uz P k η (s:ℝ))
  rw [e] at this
  have h2 := Complex.conj_eq_iff_im.1 this.symm
  unfold hz; rw [Complex.sub_im, h2]; simp

/-- first and second coefficients of the pencil in `z` -/
def A1 (P : Prof c C) (η : ℝ) : HH →L[ℂ] HH := (1 / η : ℂ) • (wL P).adjoint.comp (wL P)
def A2 (k : ℝ) : HH →L[ℂ] HH := (1 / k ^ 2 : ℂ) • (HH.x).adjoint.comp ((LapOp k).comp HH.x)

theorem inner_A (P : Prof c C) (k η : ℝ) (m : ℂ) (U W : HH) : ⟪W, (A1 P η + m • A2 k) U⟫ = Rb P k η m U W := by
  unfold A1 A2 Rb
  simp only [add_apply, smul_apply, inner_add_right, inner_smul_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_LapOp]
  ring

theorem Bz_poly (P : Prof c C) (k η : ℝ) (z : ℂ) : Bz P k η z = Bz P k η 0 + z • A1 P η + z ^ 2 • A2 k := by
  apply ContinuousLinearMap.ext; intro U
  apply ext_inner_left ℂ; intro W
  have h := Pc_diff P k η z 0 U W
  rw [add_zero, sub_zero, ← inner_A] at h
  simp only [Bz, add_apply, smul_apply, inner_add_right, inner_smul_right] at h ⊢
  linear_combination h

theorem Bz_deriv (P : Prof c C) (k η : ℝ) (z : ℂ) : HasDerivAt (Bz P k η) (A1 P η + (2 * z) • A2 k) z := by
  have e : Bz P k η = fun z => Bz P k η 0 + z • A1 P η + z ^ 2 • A2 k := funext (Bz_poly P k η)
  rw [e]
  have h0 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := by have := hasDerivAt_pow 2 z; simpa using this
  have h1 : HasDerivAt (fun z : ℂ => z • A1 P η) ((1:ℂ) • A1 P η) z := (hasDerivAt_id z).smul_const (A1 P η)
  have h2 : HasDerivAt (fun z : ℂ => z ^ 2 • A2 k) ((2 * z) • A2 k) z := h0.smul_const (A2 k)
  rw [one_smul] at h1
  exact (h1.const_add (Bz P k η 0)).add h2

theorem Uz_deriv (P : Prof c C) {k η : ℝ} {z : ℂ} (hu : IsUnit (Bz P k η z)) : ∃ U' : HH, HasDerivAt (Uz P k η) U' z ∧
    ∀ W, ⟪W, Bz P k η z U'⟫ = -Rb P k η (2 * z) (Uz P k η z) W := by
  obtain ⟨u, hu'⟩ := hu
  have h1 : DifferentiableAt ℂ (fun z => Ring.inverse (Bz P k η z)) z := by
    have := differentiableAt_inverse (𝕜 := ℂ) (x := (u : HH →L[ℂ] HH)) u.isUnit
    rw [hu'] at this
    exact DifferentiableAt.comp (g := Ring.inverse) (f := Bz P k η) z this (Bz_deriv P k η z).differentiableAt
  have hd := h1.hasDerivAt.clm_apply (hasDerivAt_const z Ph)
  refine ⟨_, hd, fun W => ?_⟩
  have h2 := (Bz_deriv P k η z).clm_apply hd
  have h3 : (fun z => Bz P k η z (Ring.inverse (Bz P k η z) Ph)) =ᶠ[𝓝 z] fun _ => Ph := by
    have := (Bz_deriv P k η z).continuousAt.eventually (show {x | IsUnit x} ∈ 𝓝 (Bz P k η z) from hu' ▸ u.nhds)
    filter_upwards [this] with w hw using Uz_eq P hw
  have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_const z Ph)
  have h5 := congrArg (fun V => ⟪W, V⟫) h4
  simp only [inner_add_right, inner_zero_right] at h5
  rw [inner_A] at h5
  unfold Uz; linear_combination h5

theorem hz_diff (P : Prof c C) {k η : ℝ} {z : ℂ} (hu : IsUnit (Bz P k η z)) : DifferentiableAt ℂ (hz P k η) z := by
  obtain ⟨U', h, -⟩ := Uz_deriv P hu
  exact ((HH.p0.hasFDerivAt.comp_hasDerivAt z h).const_sub 1).differentiableAt

/-- a zero of `h` is a spectral point -/
theorem hz_zero (P : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz' : 0 < z.re) (hu : IsUnit (Bz P k η z)) (h0 : hz P k η z = 0) :
    z ∉ (Gc P.F P.V k η).resolventSet := fun h => by
  have h1 := (Gc_resolvent_iff P hk hη hz').1 h (Uz P k η z) fun W => by rw [Pc_Uz P hu, h0, zero_mul]
  unfold hz at h0
  rw [h1, map_zero, sub_zero] at h0
  exact one_ne_zero h0

/-- a simple zero of `h` is an algebraically simple eigenvalue -/
theorem hz_simple (P : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {γ : ℂ} (hγc : γ ≠ 0) (hu : IsUnit (Bz P k η γ)) (h0 : hz P k η γ = 0)
    (h1' : deriv (hz P k η) γ ≠ 0) : IsSimpleEig (GcG P.F P.V k η) γ := by
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  obtain ⟨U', hU', hUe'⟩ := Uz_deriv P hu
  have hp' : HH.p0 U' ≠ 0 := by
    have := ((HH.p0.hasFDerivAt.comp_hasDerivAt γ hU').const_sub 1).deriv
    change deriv (hz P k η) γ = _ at this
    rw [this] at h1'; exact fun h => h1' (by simp [h])
  set U := Uz P k η γ with hUd
  have hUe : ∀ W, ⟪W, PcOp P k η γ U⟫ = 0 := fun W => by rw [hUd, Pc_Uz P hu, h0, zero_mul]
  have hU : HH.p0 U = 1 := by unfold hz at h0; exact (sub_eq_zero.1 h0).symm
  have triv : ∀ Y : HH, HH.p0 Y = 0 → (∀ W, ⟪W, PcOp P k η γ Y⟫ = 0) → Y = 0 := fun Y h1 h2 => by
    apply Bz_inj P hu
    refine ext_inner_left ℂ fun W => ?_
    rw [Bz_apply, h1, zero_smul, add_zero, h2, map_zero, inner_zero_right]
  set x : H1 × H10 := (HH.p1 U, (γ / k : ℂ) • HH.p2 U) with hx
  have ek : (k / γ * (γ / k) : ℂ) = 1 := by field_simp
  have ek' : (γ / k * (k / γ) : ℂ) = 1 := by field_simp
  have hxU : HH.mk x.1 ((k / γ : ℂ) • x.2) = U := by
    refine HH.ext' rfl ?_
    rw [HH.x_mk, hx, smul_smul, ek, one_smul]; rfl
  have hx0 : x ≠ 0 := by
    intro h
    have : U = 0 := by
      rw [← hxU, h]
      refine HH.ext' ?_ ?_ <;> simp
    rw [this, map_zero] at hU; exact zero_ne_one hU
  refine ⟨x, hx0, (gc_ker P hk hη hγc x).2 (by rw [hxU]; exact hUe), ?_⟩
  have K2 : ∀ y : H1 × H10, (y, γ • y) ∈ GcG P.F P.V k η → ∃ a : ℂ, y = a • x := by
    intro y hy
    have h1 := (gc_ker P hk hη hγc y).1 hy
    set Y := HH.mk y.1 ((k / γ : ℂ) • y.2) with hY
    have h2 : Y - HH.p0 Y • U = 0 := triv _ (by rw [map_sub, map_smul, hU, smul_eq_mul, mul_one, sub_self])
      (fun X => by rw [map_sub, map_smul, inner_sub_right, inner_smul_right, h1, hUe]; ring)
    have h3 := sub_eq_zero.1 h2
    refine ⟨HH.p0 Y, Prod.ext ?_ ?_⟩
    · have := congrArg HH.p1 h3; rw [map_smul] at this; exact this
    · have := congrArg HH.p2 h3
      rw [map_smul] at this
      have h4 : (k / γ : ℂ) • y.2 = HH.p0 Y • HH.p2 U := this
      calc y.2 = (γ / k : ℂ) • (k / γ : ℂ) • y.2 := by rw [smul_smul, ek', one_smul]
        _ = _ := by rw [h4, smul_comm]; rfl
  have K3 : ∀ (y : H1 × H10) (a : ℂ), (y, γ • y + a • x) ∈ GcG P.F P.V k η → a = 0 := by
    intro y a hy
    have h1 := gc_jordan P hk hη hγc U a y hy
    set Y := HH.mk y.1 ((k / γ : ℂ) • y.2 - (a / γ) • HH.p2 U) with hY
    have h2 : Y - HH.p0 Y • U = a • U' := by
      apply Bz_inj P hu
      refine ext_inner_left ℂ fun W => ?_
      have e : HH.p0 (Y - HH.p0 Y • U) = 0 := by rw [map_sub, map_smul, hU, smul_eq_mul, mul_one, sub_self]
      rw [Bz_apply, e, zero_smul, add_zero, map_sub, map_smul, inner_sub_right, inner_smul_right, h1, hUe, map_smul, inner_smul_right, hUe']; ring
    have h3 := congrArg HH.p0 h2
    rw [map_sub, map_smul, hU, smul_eq_mul, mul_one, sub_self, map_smul, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_right hp'
  intro n
  induction n with
  | zero => intro y hy; exact ⟨0, by rw [zero_smul]; exact hy⟩
  | succ n ih =>
    rintro y ⟨y', hy', hy⟩
    obtain ⟨a, rfl⟩ := ih y' hy'
    have := K3 y a hy
    rw [this, zero_smul, add_zero] at hy
    exact K2 y hy

end

end Tearing
