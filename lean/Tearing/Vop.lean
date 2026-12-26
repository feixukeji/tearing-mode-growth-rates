import Tearing.Vsp

/-! # The viscous operators and their resolvent sets -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `G^c` with `-ν L_D φ` added to the momentum component; `φ ∈ H³`, `φ(0) = φ''(0) = 0`
(`φ1 = φ'`, `g = L_D φ ∈ H¹₀`). -/
def GcVG (F V : ℝ → ℝ) (k η ν : ℝ) : Submodule ℂ (Xc × Xc) where
  carrier := {p | ∃ (φ1 : H1) (g : H10), H1.toL2 φ1 = H1.d (p.1.2 : H1) ∧
    H1.toL2 (g : H1) = (k:ℂ) ^ 2 • H1.toL2 (p.1.2 : H1) - H1.d φ1 ∧ (p.1, (p.2.1, p.2.2 + (ν:ℂ) • g)) ∈ GcG F V k η}
  zero_mem' := ⟨0, 0, by simp, by simp, by rw [smul_zero, add_zero]; exact (GcG F V k η).zero_mem⟩
  add_mem' := by
    rintro p q ⟨a1, a2, h1, h2, h3⟩ ⟨b1, b2, g1, g2, g3⟩
    refine ⟨a1 + b1, a2 + b2, ?_, ?_, ?_⟩
    · simp only [map_add, h1, g1, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    · simp only [map_add, h2, g2, Prod.fst_add, Prod.snd_add, Submodule.coe_add]; module
    · have := (GcG F V k η).add_mem h3 g3
      convert this using 1
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [Prod.snd_add]; module
  smul_mem' := by
    rintro a p ⟨a1, a2, h1, h2, h3⟩
    refine ⟨a • a1, a • a2, ?_, ?_, ?_⟩
    · simp only [map_smul, h1, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul]
    · simp only [map_smul, h2, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul]; module
    · have := (GcG F V k η).smul_mem a h3
      convert this using 1
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [Prod.smul_snd]; module

/-- `G^t` with `-ν L_D φ` added to the momentum component -/
def GtVG (F V r : ℝ → ℝ) (k η ν : ℝ) : Submodule ℂ (Xt × Xt) where
  carrier := {p | ∃ (φ1 : H1) (g : H10), H1.toL2 φ1 = H1.d (p.1.2.2 : H1) ∧
    H1.toL2 (g : H1) = (k:ℂ) ^ 2 • H1.toL2 (p.1.2.2 : H1) - H1.d φ1 ∧
      (p.1, (p.2.1, p.2.2.1, p.2.2.2 + (ν:ℂ) • g)) ∈ GtG F V r k η}
  zero_mem' := ⟨0, 0, by simp, by simp, by rw [smul_zero, add_zero]; exact (GtG F V r k η).zero_mem⟩
  add_mem' := by
    rintro p q ⟨a1, a2, h1, h2, h3⟩ ⟨b1, b2, g1, g2, g3⟩
    refine ⟨a1 + b1, a2 + b2, ?_, ?_, ?_⟩
    · simp only [map_add, h1, g1, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    · simp only [map_add, h2, g2, Prod.fst_add, Prod.snd_add, Submodule.coe_add]; module
    · have := (GtG F V r k η).add_mem h3 g3
      convert this using 1
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      simp only [Prod.snd_add]; module
  smul_mem' := by
    rintro a p ⟨a1, a2, h1, h2, h3⟩
    refine ⟨a • a1, a • a2, ?_, ?_, ?_⟩
    · simp only [map_smul, h1, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul]
    · simp only [map_smul, h2, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul]; module
    · have := (GtG F V r k η).smul_mem a h3
      convert this using 1
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      simp only [Prod.smul_snd]; module

/-- the viscous operators -/
def GcV (F V : ℝ → ℝ) (k η ν : ℝ) : Xc →ₗ.[ℂ] Xc := (GcVG F V k η ν).toLinearPMap
def GtV (F V r : ℝ → ℝ) (k η ν : ℝ) : Xt →ₗ.[ℂ] Xt := (GtVG F V r k η ν).toLinearPMap

variable {c C : ℝ} (P : Prof c C)

theorem GcVG_single (k η ν : ℝ) : ∀ x ∈ GcVG P.F P.V k η ν, x.1 = 0 → x.2 = 0 := by
  rintro ⟨x, y⟩ ⟨φ1, g, h1, h2, h3⟩ h0
  simp only at h0 h1 h2 h3
  subst h0
  have e1 : φ1 = 0 := H1.toL2_injective (by rw [h1]; simp)
  have e2 : g = 0 := Subtype.ext (H1.toL2_injective (by rw [h2, e1]; simp))
  have := GcGraph_single P k η _ h3 rfl
  rw [e2, smul_zero, add_zero] at this; exact this

theorem GtVG_single (hP : P.Mono) (k η ν : ℝ) : ∀ x ∈ GtVG P.F P.V P.r k η ν, x.1 = 0 → x.2 = 0 := by
  rintro ⟨x, y⟩ ⟨φ1, g, h1, h2, h3⟩ h0
  simp only at h0 h1 h2 h3
  subst h0
  have e1 : φ1 = 0 := H1.toL2_injective (by rw [h1]; simp)
  have e2 : g = 0 := Subtype.ext (H1.toL2_injective (by rw [h2, e1]; simp))
  have := GtG_single P hP k η _ h3 rfl
  rw [e2, smul_zero, add_zero] at this; exact this

theorem eXc (z ν : ℂ) (ψ : H1) (φ : H10) (a : H1) (b g : H10) :
    (((z • (ψ, φ) - (a, b) : Xc).1, (z • (ψ, φ) - (a, b) : Xc).2 + ν • g) : Xc) = z • (ψ, φ) - (a, b - ν • g) := by
  simp only [Prod.smul_mk, Prod.mk_sub_mk]
  rw [sub_sub_eq_add_sub, sub_add_eq_add_sub]
theorem eXt (z ν : ℂ) (ψ : H1) (ξ φ : H10) (f1 : H1) (f2 f3 g : H10) :
    (((z • (ψ, ξ, φ) - (f1, f2, f3) : Xt).1, (z • (ψ, ξ, φ) - (f1, f2, f3) : Xt).2.1, (z • (ψ, ξ, φ) - (f1, f2, f3) : Xt).2.2 + ν • g) : Xt) =
        z • (ψ, ξ, φ) - (f1, f2, f3 - ν • g) := by
  simp only [Prod.smul_mk, Prod.mk_sub_mk]
  rw [sub_sub_eq_add_sub, sub_add_eq_add_sub]

/-- a functional on `H¹ × (H² ∩ H¹₀)` of the form `-c₀⟨Lζ, Lφ⟩` comes from `Lφ ∈ H¹₀` -/
theorem lift_visc {k : ℝ} (hk : 0 < k) (Y : HH) (φ : H10) (φ1 : H1) {c0 : ℂ} (hc0 : c0 ≠ 0) :
    (∃ g : H10, H1.toL2 (g : H1) = (k:ℂ) ^ 2 • H1.toL2 (φ : H1) - H1.d φ1 ∧ ∀ W : HH, ⟪W, Y⟫ = -c0 * ipk k (g : H1) (HH.x W)) ↔
      ∀ W : HV, ⟪HV.j W, Y⟫ = -c0 * ⟪HV.Lx k W, (k:ℂ) ^ 2 • H1.toL2 (φ : H1) - H1.d φ1⟫ := by
  constructor
  · rintro ⟨g, h1, h2⟩ W
    rw [h2, HV.ipk_Lx, h1]
  · intro h
    set θ := ContinuousLinearMap.inverse (LapOp0 k) (HH.p2 Y) with hθ
    have hθ1 : ∀ W : HH, HH.p1 W = 0 → ⟪W, Y⟫ = ipk k (θ : H1) (HH.x W) := fun W hW => by
      have h1 := inner_LapOp0 k θ (HH.p2 W)
      rw [hθ, LapOp0_inverse hk] at h1
      rw [HH.x_eq, ← hθ] at *
      rw [← h1]
      have : W = HH.mk 0 (HH.p2 W) := by rw [← hW]; rfl
      rw [this, ← HH.mk_eta Y]
      change inner ℂ (WithLp.toLp 2 ((0 : H1), HH.p2 W) : HH) (WithLp.toLp 2 (HH.p1 Y, HH.p2 Y) : HH) = _
      rw [WithLp.prod_inner_apply]; simp
    set f := (k:ℂ) ^ 2 • H1.toL2 (φ : H1) - H1.d φ1 with hf
    have h2 : H1.toL2 (θ : H1) + c0 • f = 0 := by
      obtain ⟨W, hW, hL⟩ := HV.Lx_surj hk (H1.toL2 (θ : H1) + c0 • f)
      have h3 := h W
      rw [hθ1 _ hW, HV.ipk_Lx] at h3
      have : ⟪HV.Lx k W, H1.toL2 (θ : H1) + c0 • f⟫ = 0 := by rw [inner_add_right, inner_smul_right, h3]; ring
      rw [hL] at this; exact inner_self_eq_zero.1 this
    refine ⟨(-c0⁻¹) • θ, ?_, fun W => ?_⟩
    · rw [Submodule.coe_smul, map_smul, eq_neg_of_add_eq_zero_left h2, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hc0]; simp
    · have e : W = HH.mk (HH.p1 W) 0 + HH.mk 0 (HH.p2 W) := by
        apply HH.ext' <;> simp [HH.x_eq]
      have h3 : ⟪HH.mk (HH.p1 W) 0, Y⟫ = 0 := by
        have := h (HV.mk (HH.p1 W) 0 0 (by simp))
        rw [HV.j_mk] at this
        rw [this, HV.Lx_apply]; simp
      nth_rewrite 1 [e]
      rw [inner_add_left, h3, zero_add, hθ1 _ rfl, HH.x_mk, Submodule.coe_smul, ipk_smul_left, HH.x_eq]
      field_simp

/-- right-hand side vectors -/
def Rc (k η : ℝ) (a : H1) (b : H10) : HH := (1 / η : ℂ) • (wL P).adjoint (H1.toL2 a) + (1 / k : ℂ) • (HH.x).adjoint (LapOp k (b : H1))
theorem inner_Rc (k η : ℝ) (a : H1) (b : H10) (W : HH) : ⟪W, Rc P k η a b⟫ = 1 / η * ⟪wv P (HH.p1 W) (HH.x W), H1.toL2 a⟫ + 1 / k * ipk k (b : H1) (HH.x W) := by
  rw [Rc, inner_add_right, inner_smul_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, inner_LapOp, wL_apply]

theorem GcV_weak {k η ν : ℝ} (hk : 0 < k) (hη : 0 < η) (hν : 0 < ν) {z : ℂ} (hz : z ≠ 0) (ψ : H1) (φ : H10) (a : H1) (b : H10) :
    ((ψ, φ), z • (ψ, φ) - (a, b)) ∈ GcVG P.F P.V k η ν ↔
      ∃ U : HV, HV.j U = HH.mk ψ ((k / z : ℂ) • φ) ∧ ∀ W, ⟪W, PcV P k η ν z U⟫ = ⟪HV.j W, Rc P k η a b⟫ := by
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hνc : (ν:ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  set Y : HH := PcOp P k η z (HH.mk ψ ((k / z : ℂ) • φ)) - Rc P k η a b with hY
  have hc0 : (ν / k : ℂ) ≠ 0 := div_ne_zero hνc hkc
  have step : ∀ (φ1 : H1) (g : H10), ((ψ, φ), ((z • (ψ, φ) - (a, b) : Xc).1, (z • (ψ, φ) - (a, b) : Xc).2 + (ν:ℂ) • g)) ∈ GcG P.F P.V k η ↔
      ∀ W : HH, ⟪W, Y⟫ = -(ν / k) * ipk k (g : H1) (HH.x W) := fun φ1 g => by
    rw [eXc]
    refine (Gc_weak P hk hη hz ψ φ a (b - (ν:ℂ) • g)).trans ?_
    constructor
    · intro h W
      have h1 := h (HH.p1 W) (HH.p2 W)
      rw [hY, inner_sub_right, inner_PcOp, inner_Rc]
      simp only [HH.p1_mk, HH.x_mk]
      rw [← HH.x_eq] at h1
      rw [Submodule.coe_sub, Submodule.coe_smul, ipk_sub_left, ipk_smul_left] at h1
      rw [Submodule.coe_smul]
      linear_combination h1
    · intro h χ ζ
      have h1 := h (HH.mk χ ζ)
      rw [hY, inner_sub_right, inner_PcOp, inner_Rc] at h1
      simp only [HH.p1_mk, HH.x_mk] at h1
      rw [Submodule.coe_sub, Submodule.coe_smul, ipk_sub_left, ipk_smul_left]
      linear_combination h1
  have key : ∀ (U : HV) (φ1 : H1), HV.j U = HH.mk ψ ((k / z : ℂ) • φ) → HV.x1 U = (k / z : ℂ) • φ1 →
      ((∀ W, ⟪W, PcV P k η ν z U⟫ = ⟪HV.j W, Rc P k η a b⟫) ↔ ∀ W : HV, ⟪HV.j W, Y⟫ = -(ν / k) * ⟪HV.Lx k W, (k:ℂ) ^ 2 • H1.toL2 (φ : H1) - H1.d φ1⟫) := by
    intro U φ1 hU hU1
    refine forall_congr' fun W => ?_
    have eL : HV.Lx k U = (k / z : ℂ) • ((k:ℂ) ^ 2 • H1.toL2 (φ : H1) - H1.d φ1) := by
      rw [HV.Lx_apply, hU, hU1, HH.x_mk]; simp only [Submodule.coe_smul, map_smul]; module
    rw [inner_PcV, hU, eL, hY, inner_sub_right, inner_smul_right]
    have : (ν * z / k ^ 2 * (k / z * ⟪HV.Lx k W, (k:ℂ) ^ 2 • H1.toL2 (φ : H1) - H1.d φ1⟫) : ℂ) = ν / k * ⟪HV.Lx k W, (k:ℂ) ^ 2 • H1.toL2 (φ : H1) - H1.d φ1⟫ := by field_simp
    rw [this]
    constructor <;> intro h <;> linear_combination h
  constructor
  · rintro ⟨φ1, g, h1, h2, h3⟩
    simp only at h1 h2
    refine ⟨HV.mk ψ ((k / z : ℂ) • φ) ((k / z : ℂ) • φ1) (by rw [Submodule.coe_smul, map_smul, map_smul, h1]), rfl, ?_⟩
    rw [key _ φ1 rfl rfl]
    exact (lift_visc hk Y φ φ1 hc0).1 ⟨g, h2, (step φ1 g).1 h3⟩
  · rintro ⟨U, hU, h⟩
    have hkz : (k / z : ℂ) ≠ 0 := div_ne_zero hkc hz
    have h1 : H1.toL2 ((k / z : ℂ)⁻¹ • HV.x1 U) = H1.d (φ : H1) := by
      rw [map_smul, HV.x1_eq, hU, HH.x_mk, Submodule.coe_smul, map_smul, smul_smul, inv_mul_cancel₀ hkz, one_smul]
    rw [key U ((k / z : ℂ)⁻¹ • HV.x1 U) hU (by rw [smul_smul, mul_inv_cancel₀ hkz, one_smul])] at h
    obtain ⟨g, h2, h3⟩ := (lift_visc hk Y φ _ hc0).2 h
    exact ⟨_, g, h1, h2, (step 0 g).2 h3⟩

/-- the spectrum of `G^c_ν` in the right half-plane -/
theorem GcV_resolvent_iff {k η ν : ℝ} (hk : 0 < k) (hη : 0 < η) (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) :
    z ∈ (GcV P.F P.V k η ν).resolventSet ↔ ∀ U : HV, (∀ W, ⟪W, PcV P k η ν z U⟫ = 0) → U = 0 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have ekz : (k / z * (z / k) : ℂ) = 1 := by field_simp
  have ekz' : (z / k * (k / z) : ℂ) = 1 := by field_simp
  have hj : ∀ U : HV, HV.j U = HH.mk (HH.p1 (HV.j U)) ((k / z : ℂ) • (z / k : ℂ) • HH.p2 (HV.j U)) := fun U => by
    rw [smul_smul, ekz, one_smul]; rfl
  rw [GcV, mem_resolventSet_graph (GcVG_single P k η ν)]
  constructor
  · intro h U hU
    obtain ⟨x, hx, hu⟩ := h 0
    have key : ∀ V : HV, (∀ W, ⟪W, PcV P k η ν z V⟫ = 0) → (HH.p1 (HV.j V), (z / k : ℂ) • HH.p2 (HV.j V)) = x := by
      intro V hV
      apply hu
      refine (GcV_weak P hk hη hν hz0 _ _ 0 0).2 ⟨V, hj V, fun W => ?_⟩
      rw [hV, inner_Rc]; simp [ipk]
    have h1 := (key U hU).trans (key 0 (by simp)).symm
    simp only [Prod.mk.injEq, map_zero, smul_zero] at h1
    have h2 : HH.p2 (HV.j U) = 0 := by
      have := congrArg (fun y => (k / z : ℂ) • y) h1.2
      simpa only [smul_smul, ekz, one_smul, smul_zero] using this
    apply HV.ext_j
    rw [map_zero]
    exact HH.ext' (by simp [h1.1]) (by rw [HH.x_eq, h2]; simp)
  · intro h
    have hb := PcV_bij P hk hη hν hz ((injective_iff_kerV _).2 h)
    rintro ⟨a, b⟩
    obtain ⟨U, hU⟩ := hb.2 ((HV.j).adjoint (Rc P k η a b))
    have hU' : ∀ W, ⟪W, PcV P k η ν z U⟫ = ⟪HV.j W, Rc P k η a b⟫ := fun W => by rw [hU, ContinuousLinearMap.adjoint_inner_right]
    refine ⟨(HH.p1 (HV.j U), (z / k : ℂ) • HH.p2 (HV.j U)), (GcV_weak P hk hη hν hz0 _ _ a b).2 ⟨U, hj U, hU'⟩, ?_⟩
    rintro ⟨ψ, φ⟩ hx
    obtain ⟨U2, h1, h2⟩ := (GcV_weak P hk hη hν hz0 ψ φ a b).1 hx
    have : U2 = U := hb.1 (ext_inner_left ℂ fun W => by rw [h2, hU'])
    rw [← this, h1]
    simp only [HH.p1_mk, HH.p2_mk, smul_smul, ekz', one_smul]

/-- right-hand side of the transported problem -/
def Rt (k η : ℝ) (z : ℂ) (f1 : H1) (f2 f3 : H10) : HH :=
  (wL P).adjoint ((1 / η : ℂ) • mulL P.r (H1.toL2 f1 - mulL P.F (H1.toL2 (f2:H1)))) +
      (1 / k ^ 2 : ℂ) • (HH.x).adjoint (LapOp k ((z • f2 + (k:ℂ) • f3 : H10) : H1))
theorem inner_Rt (k η : ℝ) (z : ℂ) (f1 : H1) (f2 f3 : H10) (W : HH) : ⟪W, Rt P k η z f1 f2 f3⟫ =
    ⟪wv P (HH.p1 W) (HH.x W), (1 / η : ℂ) • mulL P.r (H1.toL2 f1 - mulL P.F (H1.toL2 (f2:H1)))⟫ +
      1 / k ^ 2 * ipk k ((z • f2 + (k:ℂ) • f3 : H10) : H1) (HH.x W) := by
  rw [Rt, inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, inner_LapOp, wL_apply]

theorem GtV_weak (hP : P.Mono) {k η ν : ℝ} (hk : 0 < k) (hη : 0 < η) (hν : 0 < ν) {z : ℂ} (hz : z ≠ 0) (ψ : H1) (ξ φ : H10) (f1 : H1) (f2 f3 : H10) :
    ((ψ, ξ, φ), z • (ψ, ξ, φ) - (f1, f2, f3)) ∈ GtVG P.F P.V P.r k η ν ↔
      φ = (1 / k : ℂ) • (z • ξ - f2) ∧ ∃ U : HV, HV.j U = HH.mk ψ ((k / z : ℂ) • φ) ∧
        ∀ W, ⟪W, PtV P k η ν z U⟫ = ⟪HV.j W, Rt P k η z f1 f2 f3 - PtOp P k η z (HH.mk 0 (z⁻¹ • f2))⟫ := by
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hνc : (ν:ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  set Y : HH := PtOp P k η z (HH.mk ψ ξ) - Rt P k η z f1 f2 f3 with hY
  have hc0 : (ν / k : ℂ) ≠ 0 := div_ne_zero hνc hkc
  have step : ∀ (g : H10), ((ψ, ξ, φ), ((z • (ψ, ξ, φ) - (f1, f2, f3) : Xt).1, (z • (ψ, ξ, φ) - (f1, f2, f3) : Xt).2.1, (z • (ψ, ξ, φ) - (f1, f2, f3) : Xt).2.2 + (ν:ℂ) • g)) ∈ GtG P.F P.V P.r k η ↔
      φ = (1 / k : ℂ) • (z • ξ - f2) ∧ ∀ W : HH, ⟪W, Y⟫ = -(ν / k) * ipk k (g : H1) (HH.x W) := fun g => by
    rw [eXt]
    refine (Gt_weak P hP hk hη hz ψ ξ φ f1 f2 (f3 - (ν:ℂ) • g)).trans (and_congr_right fun _ => ?_)
    have e2 : ∀ W : HH, ⟪W, Rt P k η z f1 f2 (f3 - (ν:ℂ) • g)⟫ = ⟪W, Rt P k η z f1 f2 f3⟫ - ν / k * ipk k (g : H1) (HH.x W) := fun W => by
      rw [inner_Rt, inner_Rt]
      have : ((z • f2 + (k:ℂ) • (f3 - (ν:ℂ) • g) : H10) : H1) = ((z • f2 + (k:ℂ) • f3 : H10) : H1) - ((k * ν : ℂ)) • (g : H1) := by
        simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub]; module
      rw [this, ipk_sub_left, ipk_smul_left]; field_simp; ring
    constructor
    · intro h W
      have h1 := h (HH.p1 W) (HH.p2 W)
      have h2 := e2 W
      rw [inner_Rt] at h2
      rw [← HH.x_eq] at h1
      rw [hY, inner_sub_right, inner_PtOp]
      simp only [HH.p1_mk, HH.x_mk]
      linear_combination h1 + h2
    · intro h χ ζ
      have h1 := h (HH.mk χ ζ)
      have h2 := e2 (HH.mk χ ζ)
      rw [inner_Rt] at h2
      rw [hY, inner_sub_right, inner_PtOp] at h1
      simp only [HH.p1_mk, HH.x_mk] at h1 h2
      linear_combination h1 - h2
  have key : φ = (1 / k : ℂ) • (z • ξ - f2) → ∀ (U : HV) (φ1 : H1), HV.j U = HH.mk ψ ((k / z : ℂ) • φ) → HV.x1 U = (k / z : ℂ) • φ1 →
      ((∀ W, ⟪W, PtV P k η ν z U⟫ = ⟪HV.j W, Rt P k η z f1 f2 f3 - PtOp P k η z (HH.mk 0 (z⁻¹ • f2))⟫) ↔
        ∀ W : HV, ⟪HV.j W, Y⟫ = -(ν / k) * ⟪HV.Lx k W, (k:ℂ) ^ 2 • H1.toL2 (φ : H1) - H1.d φ1⟫) := by
    intro hφ U φ1 hU hU1
    have eU : HH.mk ψ ξ = HV.j U + HH.mk 0 (z⁻¹ • f2) := by
      rw [hU]; apply HH.ext'
      · simp
      · rw [map_add]; simp only [HH.x_mk]
        rw [← Submodule.coe_add]; congr 1
        rw [hφ, smul_smul, show (k / z * (1 / k) : ℂ) = z⁻¹ by field_simp, smul_sub, smul_smul, inv_mul_cancel₀ hz, one_smul]; abel
    refine forall_congr' fun W => ?_
    have eL : HV.Lx k U = (k / z : ℂ) • ((k:ℂ) ^ 2 • H1.toL2 (φ : H1) - H1.d φ1) := by
      rw [HV.Lx_apply, hU, hU1, HH.x_mk]; simp only [Submodule.coe_smul, map_smul]; module
    rw [inner_PtV, eL, hY, eU, map_add, inner_sub_right, inner_sub_right, inner_add_right, inner_smul_right]
    have : (ν * z / k ^ 2 * (k / z * ⟪HV.Lx k W, (k:ℂ) ^ 2 • H1.toL2 (φ : H1) - H1.d φ1⟫) : ℂ) = ν / k * ⟪HV.Lx k W, (k:ℂ) ^ 2 • H1.toL2 (φ : H1) - H1.d φ1⟫ := by field_simp
    rw [this]
    constructor <;> intro h <;> linear_combination h
  constructor
  · rintro ⟨φ1, g, h1, h2, h3⟩
    simp only at h1 h2
    obtain ⟨hφ, h4⟩ := (step g).1 h3
    refine ⟨hφ, HV.mk ψ ((k / z : ℂ) • φ) ((k / z : ℂ) • φ1) (by rw [Submodule.coe_smul, map_smul, map_smul, h1]), rfl, ?_⟩
    rw [key hφ _ φ1 rfl rfl]
    exact (lift_visc hk Y φ φ1 hc0).1 ⟨g, h2, h4⟩
  · rintro ⟨hφ, U, hU, h⟩
    have hkz : (k / z : ℂ) ≠ 0 := div_ne_zero hkc hz
    have h1 : H1.toL2 ((k / z : ℂ)⁻¹ • HV.x1 U) = H1.d (φ : H1) := by
      rw [map_smul, HV.x1_eq, hU, HH.x_mk, Submodule.coe_smul, map_smul, smul_smul, inv_mul_cancel₀ hkz, one_smul]
    rw [key hφ U ((k / z : ℂ)⁻¹ • HV.x1 U) hU (by rw [smul_smul, mul_inv_cancel₀ hkz, one_smul])] at h
    obtain ⟨g, h2, h3⟩ := (lift_visc hk Y φ _ hc0).2 h
    exact ⟨_, g, h1, h2, (step g).2 ⟨hφ, h3⟩⟩

/-- the spectrum of `G^t_ν` in the right half-plane -/
theorem GtV_resolvent_iff (hP : P.Mono) {k η ν : ℝ} (hk : 0 < k) (hη : 0 < η) (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) :
    z ∈ (GtV P.F P.V P.r k η ν).resolventSet ↔ ∀ U : HV, (∀ W, ⟪W, PtV P k η ν z U⟫ = 0) → U = 0 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have ekz : (k / z * (z / k) : ℂ) = 1 := by field_simp
  have ekz' : (z / k * (k / z) : ℂ) = 1 := by field_simp
  have hj : ∀ U : HV, HV.j U = HH.mk (HH.p1 (HV.j U)) ((k / z : ℂ) • (z / k : ℂ) • HH.p2 (HV.j U)) := fun U => by
    rw [smul_smul, ekz, one_smul]; rfl
  rw [GtV, mem_resolventSet_graph (GtVG_single P hP k η ν)]
  constructor
  · intro h U hU
    obtain ⟨x, hx, hu⟩ := h 0
    have key : ∀ V : HV, (∀ W, ⟪W, PtV P k η ν z V⟫ = 0) → (HH.p1 (HV.j V), HH.p2 (HV.j V), (z / k : ℂ) • HH.p2 (HV.j V)) = x := by
      intro V hV
      apply hu
      refine (GtV_weak P hP hk hη hν hz0 _ _ _ 0 0 0).2 ⟨by rw [sub_zero, smul_smul]; congr 1; ring, V, hj V, fun W => ?_⟩
      have e : HH.mk 0 (z⁻¹ • (0:H10)) = 0 := by apply HH.ext' <;> simp
      rw [hV, e, map_zero, sub_zero, inner_Rt]; simp [ipk]
    have h1 := (key U hU).trans (key 0 (by simp)).symm
    simp only [Prod.mk.injEq, map_zero, smul_zero] at h1
    apply HV.ext_j
    rw [map_zero]
    exact HH.ext' (by simp [h1.1]) (by rw [HH.x_eq, h1.2.1]; simp)
  · intro h
    have hb := PtV_bij P (η := η) hk hν hz ((injective_iff_kerV _).2 h)
    rintro ⟨f1, f2, f3⟩
    obtain ⟨U, hU⟩ := hb.2 ((HV.j).adjoint (Rt P k η z f1 f2 f3 - PtOp P k η z (HH.mk 0 (z⁻¹ • f2))))
    have hU' : ∀ W, ⟪W, PtV P k η ν z U⟫ = ⟪HV.j W, Rt P k η z f1 f2 f3 - PtOp P k η z (HH.mk 0 (z⁻¹ • f2))⟫ := fun W => by
      rw [hU, ContinuousLinearMap.adjoint_inner_right]
    refine ⟨(HH.p1 (HV.j U), HH.p2 (HV.j U) + z⁻¹ • f2, (z / k : ℂ) • HH.p2 (HV.j U)), (GtV_weak P hP hk hη hν hz0 _ _ _ f1 f2 f3).2 ⟨?_, U, hj U, hU'⟩, ?_⟩
    · rw [smul_add, smul_smul, mul_inv_cancel₀ hz0, one_smul, add_sub_cancel_right, smul_smul]; congr 1; ring
    · rintro ⟨ψ, ξ, φ⟩ hx
      obtain ⟨hφ, U2, h1, h2⟩ := (GtV_weak P hP hk hη hν hz0 ψ ξ φ f1 f2 f3).1 hx
      have : U2 = U := hb.1 (ext_inner_left ℂ fun W => by rw [h2, hU'])
      rw [← this, h1]
      simp only [HH.p1_mk, HH.p2_mk, smul_smul, ekz', one_smul]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      simp only
      rw [hφ, smul_smul, show (k / z * (1 / k) : ℂ) = z⁻¹ by field_simp, smul_sub, smul_smul, inv_mul_cancel₀ hz0, one_smul]; abel

end

end Tearing
