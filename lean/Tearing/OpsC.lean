import Tearing.Forms
import Mathlib.LinearAlgebra.Resolvent

/-! # The linearised operator with constant resistivity -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

section abstract_graph

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem mem_graph_iff_of_single {g : Submodule ℂ (E × E)} (hg : ∀ x ∈ g, x.1 = 0 → x.2 = 0)
    {x y : E} : (x, y) ∈ g ↔ ∃ h : x ∈ g.toLinearPMap.domain, g.toLinearPMap ⟨x, h⟩ = y := by
  have h1 := Submodule.toLinearPMap_graph_eq g hg
  constructor
  · intro h
    rw [← h1, LinearPMap.mem_graph_iff] at h
    obtain ⟨z, hz1, hz2⟩ := h
    have hz1' : (z : E) = x := hz1
    subst hz1'
    exact ⟨z.2, hz2⟩
  · rintro ⟨h, rfl⟩
    have := LinearPMap.mem_graph _ (⟨x, h⟩ : g.toLinearPMap.domain)
    rwa [h1] at this

/-- `z` is in the resolvent set iff `z x - G x = y` is uniquely solvable for all `y`. -/
theorem mem_resolventSet_graph {g : Submodule ℂ (E × E)} (hg : ∀ x ∈ g, x.1 = 0 → x.2 = 0) (z : ℂ) :
    z ∈ g.toLinearPMap.resolventSet ↔ ∀ y, ∃! x, (x, z • x - y) ∈ g := by
  have key : ∀ x y : E, (x, z • x - y) ∈ g ↔
      ∃ h : x ∈ g.toLinearPMap.domain, z • x - g.toLinearPMap ⟨x, h⟩ = y := by
    intro x y
    rw [mem_graph_iff_of_single hg]
    constructor
    · rintro ⟨h, e⟩; exact ⟨h, by rw [e]; abel⟩
    · rintro ⟨h, e⟩; exact ⟨h, by rw [← e]; abel⟩
  have hval : ∀ x : (z • LinearMap.id (R := ℂ) (M := E) +ᵥ -g.toLinearPMap).domain,
      (z • LinearMap.id (R := ℂ) (M := E) +ᵥ -g.toLinearPMap) x =
        z • (x : E) - g.toLinearPMap ⟨x, x.2⟩ := by
    intro x
    simp only [LinearPMap.vadd_apply, smul_apply, LinearMap.id_apply, sub_eq_add_neg]
    rfl
  rw [LinearPMap.mem_resolventSet_iff, Function.bijective_iff_existsUnique]
  constructor
  · intro h y
    obtain ⟨x, hx, hu⟩ := h y
    refine ⟨x, (key _ _).2 ⟨x.2, by rw [← hval]; exact hx⟩, fun x' hx' => ?_⟩
    obtain ⟨h1, h2⟩ := (key _ _).1 hx'
    exact congrArg Subtype.val (hu ⟨x', h1⟩ (by simp only; rw [hval]; exact h2))
  · intro h y
    obtain ⟨x, hx, hu⟩ := h y
    obtain ⟨h1, h2⟩ := (key _ _).1 hx
    refine ⟨⟨x, h1⟩, by simp only; rw [hval]; exact h2, fun x' hx' => ?_⟩
    apply Subtype.ext
    apply hu
    exact (key _ _).2 ⟨x'.2, by rw [← hval]; exact hx'⟩

/-- eigenvalues of an operator given by its graph -/
def IsEig (g : Submodule ℂ (E × E)) (z : ℂ) : Prop := ∃ x, x ≠ 0 ∧ (x, z • x) ∈ g

/-- the generalised kernels `ker (G-z)^n` -/
def genKer (g : Submodule ℂ (E × E)) (z : ℂ) : ℕ → Set E
  | 0 => {0}
  | n + 1 => {x | ∃ y ∈ genKer g z n, (x, z • x + y) ∈ g}

/-- `z` is an algebraically simple eigenvalue: all generalised eigenvectors are multiples of one
eigenvector. -/
def IsSimpleEig (g : Submodule ℂ (E × E)) (z : ℂ) : Prop :=
  ∃ x, x ≠ 0 ∧ (x, z • x) ∈ g ∧ ∀ n, ∀ y ∈ genKer g z n, ∃ a : ℂ, y = a • x

end abstract_graph

variable {c C : ℝ} (P : Prof c C)

/-- State space `H¹ × H¹₀` of the pairs `(ψ, φ)`. -/
abbrev Xc := H1 × H10

/-- Graph of the linearised operator with constant resistivity:
`G(ψ,φ) = (-η L_N ψ + k F φ, -k L_D^{-1} F M ψ)` on `H³_N × H¹₀`.
Here `ψ1 = ψ'`, `ψ2 = ψ''`. -/
def GcG (F V : ℝ → ℝ) (k η : ℝ) : Submodule ℂ (Xc × Xc) where
  carrier := {p | ∃ ψ1 ψ2 : H1, H1.toL2 ψ1 = H1.d p.1.1 ∧ H1.toL2 ψ2 = H1.d ψ1 ∧ H1.f ψ1 0 = 0 ∧
    H1.toL2 p.2.1 = -(η:ℂ) • ((k:ℂ) ^ 2 • H1.toL2 p.1.1 - H1.toL2 ψ2) +
      (k:ℂ) • mulL F (H1.toL2 (p.1.2 : H1)) ∧
    p.2.2 = -(k:ℂ) • LDinv k (mulL F ((k:ℂ) ^ 2 • H1.toL2 p.1.1 - H1.toL2 ψ2 -
      mulL V (H1.toL2 p.1.1)))}
  zero_mem' := ⟨0, 0, by simp, by simp, by simp, by simp, by simp⟩
  add_mem' := by
    rintro p q ⟨a1, a2, h1, h2, h3, h4, h5⟩ ⟨b1, b2, g1, g2, g3, g4, g5⟩
    refine ⟨a1 + b1, a2 + b2, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [map_add, h1, g1, Prod.fst_add]
    · simp only [map_add, h2, g2]
    · rw [H1.f_add, h3, g3, add_zero]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, h4, g4, Submodule.coe_add]
      simp only [smul_sub, smul_add]; abel
    · simp only [Prod.fst_add, Prod.snd_add, map_add, h5, g5, map_sub, smul_sub, smul_add, map_smul]
      abel
  smul_mem' := by
    rintro a p ⟨a1, a2, h1, h2, h3, h4, h5⟩
    refine ⟨a • a1, a • a2, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [map_smul, h1, Prod.smul_fst]
    · simp only [map_smul, h2]
    · rw [H1.f_smul, h3, mul_zero]
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, h4, Submodule.coe_smul]
      simp only [smul_sub, smul_add, smul_smul]; ring_nf
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, h5, map_sub, smul_sub, smul_smul]
      ring_nf

/-- the graph for the profile `P` -/
abbrev GcGraph (k η : ℝ) : Submodule ℂ (Xc × Xc) := GcG P.F P.V k η

theorem GcGraph_single (k η : ℝ) : ∀ x ∈ GcGraph P k η, x.1 = 0 → x.2 = 0 := by
  rintro ⟨⟨ψ, φ⟩, ⟨a, b⟩⟩ ⟨ψ1, ψ2, h1, h2, h3, h4, h5⟩ h0
  simp only [Prod.mk_eq_zero] at h0
  obtain ⟨rfl, rfl⟩ := h0
  have e1 : ψ1 = 0 := H1.toL2_injective (by rw [h1]; simp)
  have e2 : ψ2 = 0 := H1.toL2_injective (by rw [h2, e1]; simp)
  subst e1 e2
  have e3 : a = 0 := H1.toL2_injective (h4.trans (by simp))
  have e4 : b = 0 := h5.trans (by simp)
  rw [e3, e4]; rfl

/-- The linearised operator `G^c`. -/
def Gc (F V : ℝ → ℝ) (k η : ℝ) : Xc →ₗ.[ℂ] Xc := (GcG F V k η).toLinearPMap

/-- growth rate: the supremum of `Re z` over the spectrum in the open right half-plane, `0` if there
is none. -/
def growth {E : Type*} [AddCommGroup E] [Module ℂ E] (G : E →ₗ.[ℂ] E) : ℝ :=
  sSup {a | ∃ z : ℂ, z ∉ G.resolventSet ∧ 0 < z.re ∧ z.re = a}

/-! ### The quadratic pencil -/

/-- `w = ψ - F ξ` -/
def wv (ψ ξ : H1) : L2 := H1.toL2 ψ - mulL P.F (H1.toL2 ξ)

/-- `Q(ψ,χ) = ⟨ψ,χ⟩_k - ∫ V ψ χ̄` -/
def Qs (k : ℝ) (ψ χ : H1) : ℂ := ipk k ψ χ - ⟪H1.toL2 χ, mulL P.V (H1.toL2 ψ)⟫

/-- the pencil `P^c_z[(ψ,ξ),(χ,ζ)]` -/
def Pc (k η : ℝ) (z : ℂ) (ψ ξ χ ζ : H1) : ℂ :=
  Qs P k ψ χ + ⟪wv P χ ζ, (z / η) • wv P ψ ξ + mulL P.V (H1.toL2 ψ)⟫ + z ^ 2 / k ^ 2 * ipk k ξ ζ

/-- Weak form of the (inhomogeneous) eigenvalue equation. -/
theorem Gc_weak {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : z ≠ 0) (ψ : H1) (φ : H10)
    (a : H1) (b : H10) :
    ((ψ, φ), z • (ψ, φ) - (a, b)) ∈ GcGraph P k η ↔
      ∀ (χ : H1) (ζ : H10), Pc P k η z ψ ((k / z : ℂ) • (φ : H1)) χ ζ =
        1 / η * ⟪wv P χ ζ, H1.toL2 a⟫ + 1 / k * ipk k (b : H1) ζ := by
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  -- the vector `m = M ψ` and `w`
  constructor
  · rintro ⟨ψ1, ψ2, h1, h2, h3, h4, h5⟩ χ ζ
    simp only [Prod.smul_mk, Prod.mk_sub_mk] at h1 h4 h5
    set m : L2 := (k:ℂ) ^ 2 • H1.toL2 ψ - H1.toL2 ψ2 - mulL P.V (H1.toL2 ψ) with hm
    have i1 : ⟪H1.d χ, H1.d ψ⟫ = -⟪H1.toL2 χ, H1.toL2 ψ2⟫ := by
      have := H1.ibp_inner ψ1 χ
      rw [h3, mul_zero, neg_zero, h1, ← h2] at this
      exact eq_neg_of_add_eq_zero_left this
    have i2 : Qs P k ψ χ = ⟪H1.toL2 χ, m⟫ := by
      simp only [Qs, ipk, hm, inner_sub_right, inner_smul_right, i1]; ring
    have i3 : z * ipk k (φ:H1) ζ - ipk k (b:H1) ζ = -(k:ℂ) * ⟪H1.toL2 (ζ:H1), mulL P.F m⟫ := by
      rw [← ipk_LDinv hk]
      have e1 : z * ipk k (φ:H1) ζ - ipk k (b:H1) ζ = ipk k ((z • φ - b : H10) : H1) ζ := by
        simp only [ipk, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, inner_sub_right,
          inner_smul_right]; ring
      rw [e1, h5]
      simp only [ipk, Submodule.coe_smul, map_smul, inner_smul_right]; ring
    have i4 : (z / η) • wv P ψ ((k / z : ℂ) • (φ : H1)) + mulL P.V (H1.toL2 ψ) =
        (1 / η : ℂ) • H1.toL2 a - m := by
      have e1 : z • wv P ψ ((k / z : ℂ) • (φ : H1)) = H1.toL2 a - (η:ℂ) • (m + mulL P.V (H1.toL2 ψ)) := by
        have e2 : z • wv P ψ ((k / z : ℂ) • (φ : H1)) =
            z • H1.toL2 ψ - (k:ℂ) • mulL P.F (H1.toL2 (φ:H1)) := by
          simp only [wv, map_smul, smul_sub, smul_smul]
          rw [mul_div_cancel₀ _ hz]
        have e3 : z • H1.toL2 ψ - H1.toL2 a = -(η:ℂ) • ((k:ℂ) ^ 2 • H1.toL2 ψ - H1.toL2 ψ2) +
          (k:ℂ) • mulL P.F (H1.toL2 (φ : H1)) := by rw [← h4]; simp
        rw [e2, hm, sub_eq_iff_eq_add.1 e3]
        simp only [neg_smul]; abel_nf
      have e4 : (z / η) • wv P ψ ((k / z : ℂ) • (φ : H1)) =
          (1 / η : ℂ) • (z • wv P ψ ((k / z : ℂ) • (φ : H1))) := by
        rw [smul_smul]; congr 1; ring
      rw [e4, e1, smul_sub, smul_smul, one_div, inv_mul_cancel₀ hηc, one_smul]; abel
    unfold Pc
    rw [i2, i4]
    have i5 : ipk k ((k / z : ℂ) • (φ : H1)) ζ = k / z * ipk k (φ:H1) ζ := by
      simp only [ipk, map_smul, inner_smul_right]; ring
    rw [i5]
    simp only [wv, inner_sub_left, inner_sub_right, inner_smul_right]
    rw [mulL_symm P.bddF (H1.toL2 (ζ:H1)) m]
    have i6 : z * ipk k (φ:H1) ζ = ipk k (b:H1) ζ - (k:ℂ) * ⟪H1.toL2 (ζ:H1), mulL P.F m⟫ := by
      linear_combination i3
    have i7 : z ^ 2 / (k:ℂ) ^ 2 * (k / z * ipk k (φ:H1) ζ) = 1 / k * (z * ipk k (φ:H1) ζ) := by
      field_simp
    rw [i7, i6]
    field_simp; ring
  · intro h
    set ξ : H1 := (k / z : ℂ) • (φ : H1) with hξ
    -- the strong flux equation
    set g : H1 := (1 / η : ℂ) • a - (z / η : ℂ) • (ψ - mulH P.C1F ξ) - (k:ℂ) ^ 2 • ψ with hg
    have hgL : H1.toL2 g = (1 / η : ℂ) • H1.toL2 a - (z / η : ℂ) • wv P ψ ξ -
        (k:ℂ) ^ 2 • H1.toL2 ψ := by
      simp only [hg, map_sub, map_smul, wv, mulH_toL2]
    have w1 : ∀ χ : H1, ⟪H1.d χ, H1.d ψ⟫ = ⟪H1.toL2 χ, H1.toL2 g⟫ := by
      intro χ
      have := h χ 0
      have e0 : ipk k ξ ((0:H10):H1) = 0 := by simp [ipk]
      have e1 : ipk k (b:H1) ((0:H10):H1) = 0 := by simp [ipk]
      have e2 : wv P χ ((0:H10):H1) = H1.toL2 χ := by simp [wv]
      unfold Pc at this
      rw [e0, e1, e2] at this
      simp only [Qs, ipk, inner_add_right, inner_smul_right, mul_zero, add_zero] at this
      rw [hgL]
      simp only [inner_sub_right, inner_smul_right]
      linear_combination this
    obtain ⟨ψ1, r1, r2⟩ := regularity (u := ψ) (g := H1.toL2 g) fun v => w1 v
    have r3 := regularity_neumann (u := ψ) (u1 := ψ1) r1 fun v => by rw [r2, neg_neg]; exact w1 v
    refine ⟨ψ1, -g, r1, by rw [r2, map_neg], r3, ?_, ?_⟩
    · simp only [Prod.smul_mk, Prod.mk_sub_mk, map_sub, map_smul, map_neg]
      rw [hgL]
      have e2 : z • wv P ψ ξ = z • H1.toL2 ψ - (k:ℂ) • mulL P.F (H1.toL2 (φ:H1)) := by
        simp only [hξ, wv, map_smul, smul_sub, smul_smul]
        rw [mul_div_cancel₀ _ hz]
      have e3 : (z / η : ℂ) • wv P ψ ξ = (1 / η : ℂ) • (z • H1.toL2 ψ - (k:ℂ) • mulL P.F (H1.toL2 (φ:H1))) := by
        rw [← e2, smul_smul]; congr 1; ring
      rw [e3]
      have e4 : (k:ℂ) ^ 2 • H1.toL2 ψ - -((1 / η : ℂ) • H1.toL2 a - (1 / η : ℂ) • (z • H1.toL2 ψ -
          (k:ℂ) • mulL P.F (H1.toL2 (φ:H1))) - (k:ℂ) ^ 2 • H1.toL2 ψ) =
          (1 / η : ℂ) • (H1.toL2 a - (z • H1.toL2 ψ - (k:ℂ) • mulL P.F (H1.toL2 (φ:H1)))) := by
        module
      rw [e4, smul_smul]
      have : -(η:ℂ) * (1 / η) = -1 := by field_simp
      rw [this]; simp only [neg_smul, one_smul]; abel
    · simp only [Prod.smul_mk, Prod.mk_sub_mk]
      set m : L2 := (k:ℂ) ^ 2 • H1.toL2 ψ - H1.toL2 (-g) - mulL P.V (H1.toL2 ψ) with hm
      have hmw : (z / η : ℂ) • wv P ψ ξ + mulL P.V (H1.toL2 ψ) = (1 / η : ℂ) • H1.toL2 a - m := by
        rw [hm, map_neg, hgL]; abel
      have u1 : (-(1 / k) : ℂ) • (z • φ - b) = LDinv k (mulL P.F m) := by
        apply LDinv_unique hk
        intro ζ
        have := h 0 ζ
        unfold Pc at this
        rw [hmw] at this
        have e0 : Qs P k ψ 0 = 0 := by simp [Qs, ipk]
        have e2 : wv P 0 (ζ:H1) = -mulL P.F (H1.toL2 (ζ:H1)) := by simp [wv]
        have i5 : ipk k ξ ζ = k / z * ipk k (φ:H1) ζ := by
          simp only [hξ, ipk, map_smul, inner_smul_right]; ring
        have i7 : z ^ 2 / (k:ℂ) ^ 2 * (k / z * ipk k (φ:H1) ζ) = 1 / k * (z * ipk k (φ:H1) ζ) := by
          field_simp
        rw [e0, e2, i5, i7] at this
        simp only [inner_neg_left, inner_sub_right, inner_smul_right] at this
        rw [mulL_symm P.bddF (H1.toL2 (ζ:H1)) m] at this
        have e1 : ipk k (((-(1 / k) : ℂ) • (z • φ - b) : H10) : H1) ζ =
            -(1 / k) * (z * ipk k (φ:H1) ζ - ipk k (b:H1) ζ) := by
          simp only [ipk, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, inner_sub_right,
            inner_smul_right]; ring
        rw [e1]
        linear_combination -this
      rw [← u1, smul_smul]
      have : -(k:ℂ) * -(1 / k) = 1 := by field_simp
      rw [this, one_smul]

end

end Tearing
