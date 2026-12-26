import Tearing.OfH
import Tearing.Dual

/-! # Lemma 3.5: the operator `T_ϖ = ϖ(P+ϖ)⁻¹`, `P = F L_D⁻¹ F` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- `ξ ↦ Fξ`, `H¹₀ → L²` -/
def FH (P : Prof c C) : H10 →L[ℂ] L2 := (mulL P.F).comp (H1.toL2.comp H10.subtypeL)

theorem FH_apply (P : Prof c C) (ξ : H10) : FH P ξ = mulL P.F (H1.toL2 (ξ : H1)) := rfl

/-- `P = F L_D⁻¹ F` -/
def Pk (P : Prof c C) (k : ℝ) : L2 →L[ℂ] L2 := (FH P).comp ((LDinv k).comp (mulL P.F))

/-- `F² + ϖ L_D` on `H¹₀`, in weak form -/
def AT (P : Prof c C) (k : ℝ) (ϖ : ℂ) : H10 →L[ℂ] H10 := (FH P).adjoint.comp (FH P) + ϖ • LapOp0 k

theorem inner_AT (P : Prof c C) (k : ℝ) (ϖ : ℂ) (ξ ζ : H10) : ⟪ζ, AT P k ϖ ξ⟫ = ⟪FH P ζ, FH P ξ⟫ + ϖ * ipk k (ξ : H1) ζ := by
  simp only [AT, add_apply, smul_apply, ContinuousLinearMap.comp_apply, inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_LapOp0]

/-- `|A + ϖN| ≥ (A + |ϖ|N)/2` for `A, N ≥ 0`, `Re ϖ ≥ 0` -/
theorem half_le {A N : ℝ} {ϖ : ℂ} (hA : 0 ≤ A) (hN : 0 ≤ N) (h : 0 ≤ ϖ.re) : A + ‖ϖ‖ * N ≤ 2 * ‖(A : ℂ) + ϖ * N‖ := by
  have h1 : ‖ϖ‖ ≤ ϖ.re + |ϖ.im| := by have := Complex.norm_le_abs_re_add_abs_im ϖ; rwa [abs_of_nonneg h] at this
  have h2 := Complex.abs_re_le_norm ((A : ℂ) + ϖ * N)
  have h3 := Complex.abs_im_le_norm ((A : ℂ) + ϖ * N)
  rw [Complex.add_re, Complex.re_mul_ofReal, Complex.ofReal_re, abs_of_nonneg (by positivity)] at h2
  rw [Complex.add_im, Complex.im_mul_ofReal, Complex.ofReal_im, zero_add, abs_mul, abs_of_nonneg hN] at h3
  nlinarith

theorem AT_self (P : Prof c C) (k : ℝ) (ϖ : ℂ) (ξ : H10) : ⟪ξ, AT P k ϖ ξ⟫ = ((‖FH P ξ‖ ^ 2 : ℝ) : ℂ) + ϖ * (nk2 k ξ : ℝ) := by
  rw [inner_AT, ipk_self, inner_self_eq_norm_sq_to_K]; push_cast; rfl

theorem AT_bij (P : Prof c C) {k : ℝ} (hk : 0 < k) {ϖ : ℂ} (h : 0 ≤ ϖ.re) (h0 : ϖ ≠ 0) : Function.Bijective (AT P k ϖ) := by
  have hn := norm_pos_iff.2 h0
  have hm : 0 < min 1 (k ^ 2) := lt_min one_pos (by positivity)
  refine bijective_of_coercive _ (c := ‖ϖ‖ / 2 * min 1 (k ^ 2)) (by positivity) fun v => ?_
  rw [AT_self]
  have h1 := half_le (sq_nonneg ‖FH P v‖) (nk2_nonneg k (v:H1)) h
  have h2 : min 1 (k ^ 2) * ‖v‖ ^ 2 ≤ nk2 k (v:H1) := nk2_ge (v : H1)
  have h3 := mul_le_mul_of_nonneg_left h2 hn.le
  have := sq_nonneg ‖FH P v‖
  nlinarith

/-- the solution `ξ ∈ H¹₀` of `(F² + ϖL_D)ξ = Ff` -/
def xiT (P : Prof c C) (k : ℝ) (ϖ : ℂ) (f : L2) : H10 := ContinuousLinearMap.inverse (AT P k ϖ) ((FH P).adjoint f)

theorem inv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} (h : Function.Bijective A) (y : E) :
    A (ContinuousLinearMap.inverse A y) = y := by
  let e : E ≃L[ℂ] E := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2)
  have h : ((e : E →L[ℂ] E)) = A := by ext x; rfl
  rw [← h, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply y

/-- `T_ϖ f = f - Fξ` -/
def Tw (P : Prof c C) (k : ℝ) (ϖ : ℂ) : L2 →L[ℂ] L2 := 1 - (FH P).comp ((ContinuousLinearMap.inverse (AT P k ϖ)).comp (FH P).adjoint)

theorem Tw_apply (P : Prof c C) (k : ℝ) (ϖ : ℂ) (f : L2) : Tw P k ϖ f = f - FH P (xiT P k ϖ f) := rfl

section
variable (P : Prof c C) {k : ℝ} (hk : 0 < k) {ϖ : ℂ} (h : 0 ≤ ϖ.re) (h0 : ϖ ≠ 0)
include hk h h0

/-- weak form of the equation for `ξ` -/
theorem xiT_weak (f : L2) (ζ : H10) : ⟪FH P ζ, Tw P k ϖ f⟫ = ϖ * ipk k (xiT P k ϖ f : H1) ζ := by
  have h1 := inner_AT P k ϖ (xiT P k ϖ f) ζ
  unfold xiT at h1
  rw [inv_apply (AT_bij P hk h h0), ContinuousLinearMap.adjoint_inner_right] at h1
  rw [Tw_apply, inner_sub_right]; unfold xiT; linear_combination h1

theorem xiT_unique {f : L2} {ξ : H10} (h1 : ∀ ζ : H10, ⟪FH P ζ, f - FH P ξ⟫ = ϖ * ipk k (ξ : H1) ζ) : ξ = xiT P k ϖ f := by
  apply (AT_bij P hk h h0).1
  refine ext_inner_left ℂ fun ζ => ?_
  have h2 := xiT_weak P hk h h0 f ζ
  have h3 := h1 ζ
  rw [Tw_apply, inner_sub_right] at h2
  rw [inner_sub_right] at h3
  rw [inner_AT, inner_AT]; linear_combination h2 - h3

/-- `(P + ϖ) T_ϖ = ϖ` -/
theorem Tw_right (f : L2) : Pk P k (Tw P k ϖ f) + ϖ • Tw P k ϖ f = ϖ • f := by
  have h1 : ϖ • xiT P k ϖ f = LDinv k (mulL P.F (Tw P k ϖ f)) := by
    refine LDinv_unique hk fun v => ?_
    have := xiT_weak P hk h h0 f v
    rw [Submodule.coe_smul, ipk_smul_left, ← this, FH_apply, mulL_symm P.bddF]
  have h2 : Pk P k (Tw P k ϖ f) = ϖ • FH P (xiT P k ϖ f) := by
    unfold Pk; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← h1, map_smul]
  rw [h2, Tw_apply, smul_sub]; abel

/-- `T_ϖ (P + ϖ) = ϖ` -/
theorem Tw_left (u : L2) : Tw P k ϖ (Pk P k u + ϖ • u) = ϖ • u := by
  have h1 : LDinv k (mulL P.F u) = xiT P k ϖ (Pk P k u + ϖ • u) := by
    refine xiT_unique P hk h h0 fun ζ => ?_
    have : Pk P k u + ϖ • u - FH P (LDinv k (mulL P.F u)) = ϖ • u := by unfold Pk; simp
    rw [this, inner_smul_right, ipk_LDinv hk, FH_apply, mulL_symm P.bddF]
  rw [Tw_apply, ← h1]; unfold Pk; simp

/-- `T_ϖ(Pj) = ϖ(j - T_ϖ j)` -/
theorem Tw_Pk (j : L2) : Tw P k ϖ (Pk P k j) = ϖ • (j - Tw P k ϖ j) := by
  have := Tw_left P hk h h0 j
  rw [map_add, map_smul] at this
  rw [smul_sub]; exact eq_sub_of_add_eq this

end

/-- the energy `‖f - Fζ‖² + s‖ζ‖_k²` of (3.5) -/
def JT (P : Prof c C) (k s : ℝ) (f : L2) (ζ : H10) : ℝ := ‖f - FH P ζ‖ ^ 2 + s * nk2 k (ζ : H1)

theorem JT_nonneg (P : Prof c C) (k : ℝ) {s : ℝ} (hs : 0 ≤ s) (f : L2) (ζ : H10) : 0 ≤ JT P k s f ζ := by
  have := nk2_nonneg k (ζ : H1); unfold JT; positivity

theorem JT_zero (P : Prof c C) (k s : ℝ) (f : L2) : JT P k s f 0 = ‖f‖ ^ 2 := by unfold JT nk2; simp

theorem cs2 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : a * b + c * d ≤ √(a ^ 2 + c ^ 2) * √(b ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a * d - b * c)]

section
variable (P : Prof c C) {k : ℝ} (hk : 0 < k) {ϖ : ℂ} (h : 0 ≤ ϖ.re) (h0 : ϖ ≠ 0)
include hk h h0

theorem Tw_pair0 (f g : L2) (ζ : H10) : ‖⟪g, Tw P k ϖ f⟫‖ ≤ √(JT P k ‖ϖ‖ g ζ) * √(JT P k ‖ϖ‖ f (xiT P k ϖ f)) := by
  have h1 : ⟪g, Tw P k ϖ f⟫ = ⟪g - FH P ζ, Tw P k ϖ f⟫ + ϖ * ipk k (xiT P k ϖ f : H1) ζ := by
    rw [inner_sub_left, xiT_weak P hk h h0]; ring
  have hs := norm_nonneg ϖ
  have e : ∀ u : H1, (√‖ϖ‖ * nk k u) ^ 2 = ‖ϖ‖ * nk2 k u := fun u => by
    rw [mul_pow, Real.sq_sqrt hs]; unfold nk; rw [Real.sq_sqrt (nk2_nonneg _ _)]
  have hn : ∀ u : H1, 0 ≤ nk k u := fun u => Real.sqrt_nonneg _
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  unfold JT
  rw [← e, ← e, ← Tw_apply]
  refine le_trans ?_ (cs2 (norm_nonneg _) (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hn _)) (mul_nonneg (Real.sqrt_nonneg _) (hn _)))
  refine add_le_add (norm_inner_le_norm _ _) ?_
  calc _ ≤ ‖ϖ‖ * (nk k (xiT P k ϖ f : H1) * nk k (ζ : H1)) := by gcongr; exact ipk_le _ _ _
    _ = (√‖ϖ‖ * √‖ϖ‖) * (nk k (xiT P k ϖ f : H1) * nk k (ζ : H1)) := by rw [Real.mul_self_sqrt hs]
    _ = _ := by ring

theorem Tw_self (f : L2) : ⟪f, Tw P k ϖ f⟫ = ((‖Tw P k ϖ f‖ ^ 2 : ℝ) : ℂ) + ϖ * (nk2 k (xiT P k ϖ f : H1) : ℝ) := by
  have h1 := xiT_weak P hk h h0 f (xiT P k ϖ f)
  have h2 : f = Tw P k ϖ f + FH P (xiT P k ϖ f) := by rw [Tw_apply]; abel
  nth_rewrite 1 [h2]
  rw [inner_add_left, h1, ipk_self, inner_self_eq_norm_sq_to_K]; push_cast; rfl

theorem JT_quasi (f : L2) (ζ : H10) : √(JT P k ‖ϖ‖ f (xiT P k ϖ f)) ≤ 2 * √(JT P k ‖ϖ‖ f ζ) := by
  have h1 := Tw_pair0 P hk h h0 f f ζ
  have h2 := half_le (sq_nonneg ‖Tw P k ϖ f‖) (nk2_nonneg k (xiT P k ϖ f : H1)) h
  rw [← Tw_self P hk h h0] at h2
  have h3 : ‖Tw P k ϖ f‖ ^ 2 + ‖ϖ‖ * nk2 k (xiT P k ϖ f : H1) = √(JT P k ‖ϖ‖ f (xiT P k ϖ f)) ^ 2 := by
    rw [Real.sq_sqrt (JT_nonneg P k (norm_nonneg _) _ _)]; rfl
  rw [h3] at h2
  have h4 := Real.sqrt_nonneg (JT P k ‖ϖ‖ f (xiT P k ϖ f))
  rcases h4.eq_or_lt with h5 | h5
  · rw [← h5]; positivity
  · refine le_of_mul_le_mul_right ?_ h5
    nlinarith

/-- **Lemma 3.5**, second part: the bound by the real quadratic form -/
theorem Tw_pair (f g : L2) (ζ1 ζ2 : H10) : ‖⟪g, Tw P k ϖ f⟫‖ ≤ 2 * (√(JT P k ‖ϖ‖ f ζ1) * √(JT P k ‖ϖ‖ g ζ2)) := by
  calc _ ≤ √(JT P k ‖ϖ‖ g ζ2) * √(JT P k ‖ϖ‖ f (xiT P k ϖ f)) := Tw_pair0 P hk h h0 f g ζ2
    _ ≤ √(JT P k ‖ϖ‖ g ζ2) * (2 * √(JT P k ‖ϖ‖ f ζ1)) := by gcongr; exact JT_quasi P hk h h0 f ζ1
    _ = _ := by ring

end

/-- **(3.5)**: `⟨T_s f, f⟩ = min_ξ (‖f - Fξ‖² + s‖ξ‖_k²)` for `s > 0` -/
theorem Tw_min (P : Prof c C) {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (f : L2) :
    ⟪f, Tw P k s f⟫ = (JT P k s f (xiT P k s f) : ℂ) ∧ ∀ ζ : H10, JT P k s f (xiT P k s f) ≤ JT P k s f ζ := by
  have h : 0 ≤ ((s:ℝ):ℂ).re := by simpa using hs.le
  have h0 : ((s:ℝ):ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hn : ‖((s:ℝ):ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have h1 : ⟪f, Tw P k s f⟫ = (JT P k s f (xiT P k s f) : ℂ) := by
    rw [Tw_self P hk h h0, Tw_apply]; unfold JT; push_cast; rfl
  refine ⟨h1, fun ζ => ?_⟩
  have h2 := Tw_pair0 P hk h h0 f f ζ
  have hp := JT_nonneg P k hs.le f (xiT P k s f)
  rw [h1, hn, Complex.norm_real, Real.norm_of_nonneg hp] at h2
  set A := JT P k s f (xiT P k s f)
  have h3 : √A * √A ≤ √(JT P k s f ζ) * √A := by rw [Real.mul_self_sqrt hp]; exact h2
  rcases (Real.sqrt_nonneg A).eq_or_lt with h5 | h5
  · have : A = 0 := by rw [← Real.mul_self_sqrt hp, ← h5, mul_zero]
    rw [this]; exact JT_nonneg P k hs.le f ζ
  · exact (Real.sqrt_le_sqrt_iff (JT_nonneg P k hs.le f ζ)).1 (le_of_mul_le_mul_right h3 h5)

/-- `⟨T_s f, f⟩ ≤ ‖f‖²` -/
theorem Tw_le (P : Prof c C) {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (f : L2) : (⟪f, Tw P k s f⟫).re ≤ ‖f‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := Tw_min P hk hs f
  rw [h1, Complex.ofReal_re, ← JT_zero P k s f]; exact h2 0

/-- the bound as stated in the paper, with constant `2` -/
theorem Tw_pair' (P : Prof c C) {k : ℝ} (hk : 0 < k) {ϖ : ℂ} (h : 0 ≤ ϖ.re) (h0 : ϖ ≠ 0) (f g : L2) :
    ‖⟪g, Tw P k ϖ f⟫‖ ≤ 2 * (√(⟪f, Tw P k (‖ϖ‖ : ℝ) f⟫).re * √(⟪g, Tw P k (‖ϖ‖ : ℝ) g⟫).re) := by
  have hn := norm_pos_iff.2 h0
  rw [(Tw_min P hk hn f).1, (Tw_min P hk hn g).1, Complex.ofReal_re, Complex.ofReal_re]
  exact Tw_pair P hk h h0 f g _ _

end

end Tearing
