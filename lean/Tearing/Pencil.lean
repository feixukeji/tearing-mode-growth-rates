import Tearing.OuterE

/-! # Weak forms, the transported-resistivity operator, and the pencils -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C)

theorem ipk_smul_left (k : ℝ) (a : ℂ) (u v : H1) : ipk k (a • u) v = a * ipk k u v := by
  simp only [ipk, map_smul, inner_smul_right]; ring
theorem ipk_add_left (k : ℝ) (u u' v : H1) : ipk k (u + u') v = ipk k u v + ipk k u' v := by
  simp only [ipk, map_add, inner_add_right]; ring
theorem ipk_sub_left (k : ℝ) (u u' v : H1) : ipk k (u - u') v = ipk k u v - ipk k u' v := by
  simp only [ipk, map_sub, inner_sub_right]; ring
theorem ipk_smul_right (k : ℝ) (a : ℂ) (u v : H1) : ipk k u (a • v) = conj a * ipk k u v := by
  simp only [ipk, map_smul, inner_smul_left]; ring
theorem ipk_add_right (k : ℝ) (u v v' : H1) : ipk k u (v + v') = ipk k u v + ipk k u v' := by
  simp only [ipk, map_add, inner_add_left]; ring
@[simp] theorem ipk_zero_left (k : ℝ) (v : H1) : ipk k 0 v = 0 := by simp [ipk]
@[simp] theorem ipk_zero_right (k : ℝ) (v : H1) : ipk k v 0 = 0 := by simp [ipk]

theorem Qs_smul_left (k : ℝ) (a : ℂ) (u v : H1) : Qs P k (a • u) v = a * Qs P k u v := by
  simp only [← inner_QOp, map_smul, inner_smul_right]
theorem Qs_add_left (k : ℝ) (u u' v : H1) : Qs P k (u + u') v = Qs P k u v + Qs P k u' v := by
  simp only [← inner_QOp, map_add, inner_add_right]
theorem Qs_sub_left (k : ℝ) (u u' v : H1) : Qs P k (u - u') v = Qs P k u v - Qs P k u' v := by
  simp only [← inner_QOp, map_sub, inner_sub_right]
theorem Qs_smul_right (k : ℝ) (a : ℂ) (u v : H1) : Qs P k u (a • v) = conj a * Qs P k u v := by
  simp only [← inner_QOp, inner_smul_left]
theorem Qs_add_right (k : ℝ) (u v v' : H1) : Qs P k u (v + v') = Qs P k u v + Qs P k u v' := by
  simp only [← inner_QOp, inner_add_left]
@[simp] theorem Qs_zero_left (k : ℝ) (v : H1) : Qs P k 0 v = 0 := by simp [Qs]
@[simp] theorem Qs_zero_right (k : ℝ) (v : H1) : Qs P k v 0 = 0 := by simp [Qs]

/-- strong form of `M ψ = -G`, `ψ'(0) = 0` -/
structure StrongM (k : ℝ) (ψ : H1) (G : L2) (ψ1 : H1) : Prop where
  h1 : H1.toL2 ψ1 = H1.d ψ
  h0 : H1.f ψ1 0 = 0
  hM : (k:ℂ) ^ 2 • H1.toL2 ψ - H1.d ψ1 - mulL P.V (H1.toL2 ψ) = -G

/-- Weak form of a general system `M ψ = -G`, `L_D X = F G`. -/
theorem weak_iff {k : ℝ} (hk : 0 < k) (ψ : H1) (X : H10) (G : L2) :
    (∀ (χ : H1) (ζ : H10), Qs P k ψ χ + ⟪wv P χ ζ, G⟫ + ipk k (X : H1) ζ = 0) ↔
      (∃ ψ1, StrongM P k ψ G ψ1) ∧ X = LDinv k (mulL P.F G) := by
  constructor
  · intro h
    have w1 : ∀ χ : H1, ⟪H1.d χ, H1.d ψ⟫ =
        ⟪H1.toL2 χ, mulL P.V (H1.toL2 ψ) - (k:ℂ) ^ 2 • H1.toL2 ψ - G⟫ := by
      intro χ
      have := h χ 0
      simp only [Qs, ipk, wv, Submodule.coe_zero, map_zero, sub_zero, inner_zero_left, mul_zero,
        add_zero] at this
      simp only [inner_sub_right, inner_smul_right]
      linear_combination this
    obtain ⟨ψ1, r1, r2⟩ := regularity (u := ψ) fun v => w1 v
    refine ⟨⟨ψ1, r1, regularity_neumann r1 fun v => by rw [r2, neg_neg]; exact w1 v, ?_⟩, ?_⟩
    · rw [r2]; abel
    · apply LDinv_unique hk
      intro ζ
      have := h 0 ζ
      simp only [Qs_zero_right, wv, map_zero, zero_sub, inner_neg_left] at this
      rw [mulL_symm P.bddF] at this
      linear_combination this
  · rintro ⟨⟨ψ1, h1, h0, hM⟩, rfl⟩ χ ζ
    have i1 := H1.ibp_inner ψ1 χ
    rw [h0, mul_zero, neg_zero, h1] at i1
    have i2 : ⟪H1.toL2 χ, (k:ℂ) ^ 2 • H1.toL2 ψ - H1.d ψ1 - mulL P.V (H1.toL2 ψ)⟫ =
        -⟪H1.toL2 χ, G⟫ := by rw [hM, inner_neg_right]
    simp only [inner_sub_right, inner_smul_right] at i2
    rw [ipk_LDinv hk]
    simp only [Qs, ipk, wv, inner_sub_left]
    rw [mulL_symm P.bddF]
    linear_combination i1 + i2

/-! ### Transported resistivity -/

/-- State space of the triples `(ψ, ξ, φ)`. -/
abbrev Xt := H1 × H10 × H10

/-- Graph of the linearised operator with transported resistivity,
`G(ψ,ξ,φ) = (k F φ - (η/r)(L_N ψ - V F ξ), k φ, -k L_D^{-1} F M ψ)`, on the domain where `ψ ∈ H²`,
`ψ'(0)=0` and `r^{-1}(L_N ψ - V F ξ) ∈ H¹`.
The first component `a ∈ H¹` is characterised by `r a = r k F φ - η (L ψ - V F ξ)`, where
`ψ1 = ψ' ∈ H¹`. -/
def GtG (F V r : ℝ → ℝ) (k η : ℝ) : Submodule ℂ (Xt × Xt) where
  carrier := {p | ∃ ψ1 : H1, H1.toL2 ψ1 = H1.d p.1.1 ∧ H1.f ψ1 0 = 0 ∧
    mulL r (H1.toL2 p.2.1) = mulL r ((k:ℂ) • mulL F (H1.toL2 (p.1.2.2 : H1))) -
      (η:ℂ) • ((k:ℂ) ^ 2 • H1.toL2 p.1.1 - H1.d ψ1 - mulL V (mulL F (H1.toL2 (p.1.2.1 : H1)))) ∧
    p.2.2.1 = (k:ℂ) • p.1.2.2 ∧
    p.2.2.2 = -(k:ℂ) • LDinv k (mulL F ((k:ℂ) ^ 2 • H1.toL2 p.1.1 - H1.d ψ1 -
      mulL V (H1.toL2 p.1.1)))}
  zero_mem' := ⟨0, by simp, by simp, by simp, by simp, by simp⟩
  add_mem' := by
    rintro p q ⟨a1, h1, h2, h3, h4, h5⟩ ⟨b1, g1, g2, g3, g4, g5⟩
    refine ⟨a1 + b1, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [map_add, h1, g1, Prod.fst_add]
    · rw [H1.f_add, h2, g2, add_zero]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, h3, g3]
      simp only [map_add, smul_add, smul_sub]; abel
    · simp only [Prod.fst_add, Prod.snd_add, h4, g4, smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, h5, g5]
      simp only [map_add, map_sub, map_smul, smul_add, smul_sub]; abel
  smul_mem' := by
    rintro a p ⟨a1, h1, h2, h3, h4, h5⟩
    refine ⟨a • a1, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [map_smul, h1, Prod.smul_fst]
    · rw [H1.f_smul, h2, mul_zero]
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul, h3]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, h4]; module
    · simp only [Prod.smul_fst, Prod.smul_snd, h5]
      simp only [map_sub, map_smul]; module

/-- The linearised operator `G^t`. -/
def Gt (F V r : ℝ → ℝ) (k η : ℝ) : Xt →ₗ.[ℂ] Xt := (GtG F V r k η).toLinearPMap

/-- profile of the transported resistivity: `r = F'/b` -/
def Prof.r (x : ℝ) : ℝ := P.F1 x / P.b

/-- the extra sign conditions of (H) -/
structure Prof.Mono : Prop where
  F1_pos : ∀ x, 0 ≤ x → 0 < P.F1 x
  V_nonneg : ∀ x, 0 ≤ x → 0 ≤ P.V x

theorem Prof.r_cont : Continuous P.r := P.F1_cont.div_const _

theorem Prof.r_le {x : ℝ} (hx : 0 ≤ x) : |P.r x| ≤ C / c := by
  unfold Prof.r
  rw [abs_div, abs_of_pos P.b_pos]
  exact div_le_div₀ P.C_pos.le (P.F1_le hx) P.c_pos P.b_ge

theorem Prof.bddr : BddM P.r := .of_continuous P.r_cont ⟨C / c, fun _ hx => P.r_le hx.le⟩

theorem mulL_injective {m : ℝ → ℝ} (hm : BddM m) (h0 : ∀ x > 0, m x ≠ 0) :
    Function.Injective (mulL m) := by
  intro f g h
  apply Lp.ext
  have h1 : (mulL m f : ℝ → ℂ) = mulL m g := by rw [h]
  filter_upwards [mulL_ae hm f, mulL_ae hm g, ae_μp_pos] with x a b d
  have : (m x : ℂ) * f x = m x * g x := by rw [← a, ← b, h1]
  exact mul_left_cancel₀ (by exact_mod_cast h0 x d) this

theorem GtG_single (hP : P.Mono) (k η : ℝ) :
    ∀ x ∈ GtG P.F P.V P.r k η, x.1 = 0 → x.2 = 0 := by
  rintro ⟨⟨ψ, ξ, φ⟩, ⟨a, b, d⟩⟩ ⟨ψ1, h1, h2, h3, h4, h5⟩ h0
  simp only [Prod.mk_eq_zero] at h0
  obtain ⟨rfl, rfl, rfl⟩ := h0
  have e1 : ψ1 = 0 := H1.toL2_injective (by rw [h1]; simp)
  subst e1
  have e3 : a = 0 := by
    apply H1.toL2_injective
    apply mulL_injective P.bddr fun x hx => (div_pos (hP.F1_pos x hx.le) P.b_pos).ne'
    exact h3.trans (by simp)
  have e4 : b = 0 := h4.trans (by simp)
  have e5 : d = 0 := h5.trans (by simp)
  rw [e3, e4, e5]; rfl

/-- coefficient-weighted pencil `P[(ψ,ξ),(χ,ζ)] = Q(ψ,χ) + ∫ (β w + m w + n ψ) w̄_* + q ⟨ξ,ζ⟩_k`,
with a bounded weight `m`. -/
def Pt (k η : ℝ) (z : ℂ) (ψ ξ χ ζ : H1) : ℂ :=
  Qs P k ψ χ + ⟪wv P χ ζ, (z / η) • mulL P.r (wv P ψ ξ) + mulL P.V (wv P ψ ξ)⟫ +
    z ^ 2 / k ^ 2 * ipk k ξ ζ

theorem Gt_weak (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : z ≠ 0)
    (ψ : H1) (ξ φ : H10) (f1 : H1) (f2 f3 : H10) :
    ((ψ, ξ, φ), z • (ψ, ξ, φ) - (f1, f2, f3)) ∈ GtG P.F P.V P.r k η ↔
      φ = (1 / k : ℂ) • (z • ξ - f2) ∧ ∀ (χ : H1) (ζ : H10), Pt P k η z ψ ξ χ ζ =
        ⟪wv P χ ζ, (1 / η : ℂ) • mulL P.r (H1.toL2 f1 - mulL P.F (H1.toL2 (f2:H1)))⟫ +
        1 / k ^ 2 * ipk k ((z • f2 + (k:ℂ) • f3 : H10) : H1) ζ := by
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  set s1 : L2 := (1 / η : ℂ) • mulL P.r (H1.toL2 f1 - mulL P.F (H1.toL2 (f2:H1))) with hs1
  set G : L2 := (z / η) • mulL P.r (wv P ψ ξ) + mulL P.V (wv P ψ ξ) - s1 with hG
  set X : H10 := (1 / k ^ 2 : ℂ) • (z ^ 2 • ξ - (z • f2 + (k:ℂ) • f3)) with hX
  have e1 : (∀ (χ : H1) (ζ : H10), Pt P k η z ψ ξ χ ζ = ⟪wv P χ ζ, s1⟫ +
      1 / k ^ 2 * ipk k ((z • f2 + (k:ℂ) • f3 : H10) : H1) ζ) ↔
      ∀ (χ : H1) (ζ : H10), Qs P k ψ χ + ⟪wv P χ ζ, G⟫ + ipk k (X : H1) ζ = 0 := by
    refine forall₂_congr fun χ ζ => ?_
    have : ipk k (X : H1) ζ = z ^ 2 / k ^ 2 * ipk k (ξ:H1) ζ -
        1 / k ^ 2 * ipk k ((z • f2 + (k:ℂ) • f3 : H10) : H1) ζ := by
      simp only [hX, Submodule.coe_smul, Submodule.coe_sub, ipk_smul_left, ipk_sub_left]; ring
    rw [this, hG, inner_sub_right]; unfold Pt
    constructor <;> intro h <;> linear_combination h
  rw [e1, weak_iff P hk]
  constructor
  · rintro ⟨ψ1, h1, h2, h3, h4, h5⟩
    simp only [Prod.smul_mk, Prod.mk_sub_mk] at h1 h3 h4 h5
    have hφ : φ = (1 / k : ℂ) • (z • ξ - f2) := by
      rw [h4, smul_smul, one_div, inv_mul_cancel₀ hkc, one_smul]
    have hM : (k:ℂ) ^ 2 • H1.toL2 ψ - H1.d ψ1 - mulL P.V (H1.toL2 ψ) = -G := by
      have h3' : (η:ℂ) • ((k:ℂ) ^ 2 • H1.toL2 ψ - H1.d ψ1 - mulL P.V (H1.toL2 ψ)) = (η:ℂ) • -G := by
        have a1 : (k:ℂ) • H1.toL2 (φ:H1) = z • H1.toL2 (ξ:H1) - H1.toL2 (f2:H1) := by
          rw [← map_smul, ← Submodule.coe_smul, ← h4]; simp
        have a2 : (k:ℂ) • mulL P.F (H1.toL2 (φ:H1)) = z • mulL P.F (H1.toL2 (ξ:H1)) -
            mulL P.F (H1.toL2 (f2:H1)) := by rw [← map_smul, a1, map_sub, map_smul]
        rw [a2] at h3
        have a3 : (η:ℂ) • ((k:ℂ) ^ 2 • H1.toL2 ψ - H1.d ψ1 - mulL P.V (mulL P.F (H1.toL2 (ξ : H1)))) =
          mulL P.r (z • mulL P.F (H1.toL2 (ξ:H1)) - mulL P.F (H1.toL2 (f2:H1))) -
            mulL P.r (H1.toL2 (z • ψ - f1)) := by rw [h3]; abel
        have a4 : (η:ℂ) • ((k:ℂ) ^ 2 • H1.toL2 ψ - H1.d ψ1 - mulL P.V (H1.toL2 ψ)) =
            (η:ℂ) • ((k:ℂ) ^ 2 • H1.toL2 ψ - H1.d ψ1 - mulL P.V (mulL P.F (H1.toL2 (ξ : H1)))) -
            (η:ℂ) • mulL P.V (wv P ψ ξ) := by simp only [wv, map_sub]; module
        rw [a4, a3, hG, hs1]
        simp only [wv, map_sub, map_smul, smul_sub, smul_add, smul_neg, smul_smul, neg_sub]
        have b1 : (η:ℂ) * (z / η) = z := by field_simp
        have b2 : (η:ℂ) * (1 / η) = 1 := by field_simp
        rw [b1, b2]; module
      exact smul_right_injective _ hηc h3'
    refine ⟨hφ, ⟨ψ1, h1, h2, hM⟩, ?_⟩
    rw [hM, map_neg, map_neg, smul_neg, neg_smul, neg_neg] at h5
    have : LDinv k (mulL P.F G) = (1 / k : ℂ) • (z • φ - f3) := by
      rw [h5, smul_smul, one_div, inv_mul_cancel₀ hkc, one_smul]
    rw [this, hX, hφ]
    simp only [smul_sub, smul_smul, smul_add]
    have b1 : (1 / k ^ 2 * k : ℂ) = 1 / k := by field_simp
    have b2 : (1 / k * (z * (1 / k * z)) : ℂ) = 1 / k ^ 2 * z ^ 2 := by field_simp
    have b3 : (1 / k * (z * (1 / k)) : ℂ) = 1 / k ^ 2 * z := by field_simp
    rw [b1, b2, b3]; abel
  · rintro ⟨hφ, ⟨ψ1, h1, h2, hM⟩, hXX⟩
    refine ⟨ψ1, h1, h2, ?_, ?_, ?_⟩
    · simp only [Prod.smul_mk, Prod.mk_sub_mk]
      have a4 : (η:ℂ) • ((k:ℂ) ^ 2 • H1.toL2 ψ - H1.d ψ1 - mulL P.V (mulL P.F (H1.toL2 (ξ : H1)))) =
          (η:ℂ) • -G + (η:ℂ) • mulL P.V (wv P ψ ξ) := by
        rw [← hM]; simp only [wv, map_sub]; module
      rw [a4, hG, hs1, hφ]
      simp only [wv, map_sub, map_smul, smul_sub, smul_add, smul_neg, smul_smul, neg_sub,
        Submodule.coe_smul, Submodule.coe_sub]
      have b1 : (η:ℂ) * (z / η) = z := by field_simp
      have b2 : (η:ℂ) * (1 / η) = 1 := by field_simp
      have b3 : (k:ℂ) * (1 / k) = 1 := by field_simp
      have b4 : (k:ℂ) * (1 / k * z) = z := by field_simp
      simp only [b1, b2, b3, b4]; module
    · simp only [Prod.smul_mk, Prod.mk_sub_mk]
      rw [hφ, smul_smul, mul_one_div_cancel hkc, one_smul]
    · simp only [Prod.smul_mk, Prod.mk_sub_mk]
      rw [hM, map_neg, map_neg, smul_neg, neg_smul, neg_neg, ← hXX, hX, hφ]
      simp only [smul_sub, smul_smul, smul_add]
      have b1 : (k * (1 / k ^ 2 * z ^ 2) : ℂ) = z * (1 / k * z) := by field_simp
      have b2 : (k * (1 / k ^ 2 * z) : ℂ) = z * (1 / k) := by field_simp
      have b3 : (k * (1 / k ^ 2 * k) : ℂ) = 1 := by field_simp
      rw [b1, b2, b3]; module

end

end Tearing
