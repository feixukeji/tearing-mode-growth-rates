import Tearing.WL2

/-! # The pencils on the whole line as sums over the two sides; the spectrum -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-! ### Side states `(ψ, ξ) ∈ H¹(0,∞)²` -/

/-- `(ψ, ξ)` on one side; no condition at `0` -/
abbrev HS := WithLp 2 (H1 × H1)
def HS.p : HS →L[ℂ] H1 := WithLp.fstL 2 ℂ H1 H1
def HS.x : HS →L[ℂ] H1 := WithLp.sndL 2 ℂ H1 H1
def HS.mk (ψ ξ : H1) : HS := WithLp.toLp 2 (ψ, ξ)
@[simp] theorem HS.p_mk (ψ ξ : H1) : HS.p (HS.mk ψ ξ) = ψ := rfl
@[simp] theorem HS.x_mk (ψ ξ : H1) : HS.x (HS.mk ψ ξ) = ξ := rfl
theorem HS.norm_sq (U : HS) : ‖U‖ ^ 2 = ‖HS.p U‖ ^ 2 + ‖HS.x U‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
theorem HS.ext' {U W : HS} (h1 : HS.p U = HS.p W) (h2 : HS.x U = HS.x W) : U = W := by
  apply (WithLp.equiv 2 (H1 × H1)).injective
  exact Prod.ext h1 h2

variable {c C : ℝ}

/-- `w = ψ - F ξ` on one side -/
def wS (P : Prof c C) : HS →L[ℂ] L2 := H1.toL2.comp HS.p - (mulL P.F).comp (H1.toL2.comp HS.x)
theorem wS_apply (P : Prof c C) (U : HS) : wS P U = wv P (HS.p U) (HS.x U) := rfl

/-- `Q(ψ,χ) + ⟨w_*, T₁ w + T₂ ψ⟩ + q ⟨ξ,ζ⟩_k` on one side -/
def penS (P : Prof c C) (k : ℝ) (T1 T2 : L2 →L[ℂ] L2) (q : ℂ) : HS →L[ℂ] HS :=
  (HS.p).adjoint.comp ((QOp P k).comp HS.p) +
    (wS P).adjoint.comp (T1.comp (wS P) + T2.comp (H1.toL2.comp HS.p)) +
    q • (HS.x).adjoint.comp ((LapOp k).comp HS.x)

theorem inner_penS (P : Prof c C) (k : ℝ) (T1 T2 : L2 →L[ℂ] L2) (q : ℂ) (U W : HS) :
    ⟪W, penS P k T1 T2 q U⟫ = Qs P k (HS.p U) (HS.p W) +
      ⟪wS P W, T1 (wS P U) + T2 (H1.toL2 (HS.p U))⟫ + q * ipk k (HS.x U) (HS.x W) := by
  simp only [penS, add_apply, ContinuousLinearMap.comp_apply, smul_apply, inner_add_right,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_QOp, inner_LapOp]

/-! ### States on the line -/

/-- `(ψ, ξ) ∈ H¹(ℝ)²` -/
abbrev HR := WithLp 2 (H1R × H1R)
namespace HR
def p : HR →L[ℂ] H1R := WithLp.fstL 2 ℂ H1R H1R
def x : HR →L[ℂ] H1R := WithLp.sndL 2 ℂ H1R H1R
def mk (ψ ξ : H1R) : HR := WithLp.toLp 2 (ψ, ξ)
@[simp] theorem p_mk (ψ ξ : H1R) : p (mk ψ ξ) = ψ := rfl
@[simp] theorem x_mk (ψ ξ : H1R) : x (mk ψ ξ) = ξ := rfl
theorem norm_sq (U : HR) : ‖U‖ ^ 2 = ‖p U‖ ^ 2 + ‖x U‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
theorem ext' {U W : HR} (h1 : p U = p W) (h2 : x U = x W) : U = W := by
  apply (WithLp.equiv 2 (H1R × H1R)).injective
  exact Prod.ext h1 h2
/-- right side `(ψ(x), ξ(x))` -/
def P : HR →L[ℂ] HS := (WithLp.prodContinuousLinearEquiv 2 ℂ H1 H1).symm.toContinuousLinearMap.comp
  ((H1R.RP.comp p).prod (H1R.RP.comp x))
/-- left side `(ψ(-x), -ξ(-x))` -/
def M : HR →L[ℂ] HS := (WithLp.prodContinuousLinearEquiv 2 ℂ H1 H1).symm.toContinuousLinearMap.comp
  ((H1R.RM.comp p).prod (-(H1R.RM.comp x)))
@[simp] theorem p_P (U : HR) : HS.p (P U) = H1R.RP (p U) := rfl
@[simp] theorem x_P (U : HR) : HS.x (P U) = H1R.RP (x U) := rfl
@[simp] theorem p_M (U : HR) : HS.p (M U) = H1R.RM (p U) := rfl
@[simp] theorem x_M (U : HR) : HS.x (M U) = -H1R.RM (x U) := rfl
theorem norm_sides (U : HR) : ‖U‖ ^ 2 = ‖P U‖ ^ 2 + ‖M U‖ ^ 2 := by
  rw [norm_sq, HS.norm_sq, HS.norm_sq, H1R.norm_sides, H1R.norm_sides]
  simp only [p_P, x_P, p_M, x_M, norm_neg]; ring
/-- continuity of the flux at `0` -/
theorem tr_p (U : HR) : H1.f (HS.p (P U)) 0 = H1.f (HS.p (M U)) 0 := H1R.trace (p U)
/-- continuity of the displacement at `0` -/
theorem tr_x (U : HR) : H1.f (HS.x (P U)) 0 = -H1.f (HS.x (M U)) 0 := by
  rw [x_P, x_M, H1.f_neg_apply, neg_neg]; exact H1R.trace (x U)
theorem glue (A B : HS) (h1 : H1.f (HS.p A) 0 = H1.f (HS.p B) 0) (h2 : H1.f (HS.x A) 0 = -H1.f (HS.x B) 0) :
    ∃ U : HR, P U = A ∧ M U = B := by
  obtain ⟨u, u1, u2⟩ := H1R.glue _ _ h1
  obtain ⟨v, v1, v2⟩ := H1R.glue (HS.x A) (-HS.x B) (by rw [H1.f_neg_apply]; exact h2)
  exact ⟨mk u v, HS.ext' u1 v1, HS.ext' u2 (by rw [x_M, x_mk, v2, neg_neg])⟩
theorem ext_sides {U W : HR} (h1 : P U = P W) (h2 : M U = M W) : U = W := by
  refine ext' (H1R.ext_sides ?_ ?_) (H1R.ext_sides ?_ ?_)
  · rw [← p_P, h1, p_P]
  · rw [← p_M, h2, p_M]
  · rw [← x_P, h1, x_P]
  · have : -H1R.RM (x U) = -H1R.RM (x W) := by rw [← x_M, h2, x_M]
    exact neg_injective this
/-- the flux at the neutral line -/
def p0 : HR →L[ℂ] ℂ := (H1.ev 0).comp (HS.p.comp P)
theorem p0_P (U : HR) : p0 U = H1.f (HS.p (P U)) 0 := rfl
theorem p0_M (U : HR) : p0 U = H1.f (HS.p (M U)) 0 := tr_p U
end HR

/-- sum of side operators -/
def sumR (S T : HS →L[ℂ] HS) : HR →L[ℂ] HR := (HR.P).adjoint.comp (S.comp HR.P) + (HR.M).adjoint.comp (T.comp HR.M)
theorem inner_sumR (S T : HS →L[ℂ] HS) (U W : HR) : ⟪W, sumR S T U⟫ = ⟪HR.P W, S (HR.P U)⟫ + ⟪HR.M W, T (HR.M U)⟫ := by
  simp only [sumR, add_apply, ContinuousLinearMap.comp_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right]

theorem sumR_add (S T S' T' : HS →L[ℂ] HS) : sumR (S + S') (T + T') = sumR S T + sumR S' T' := by
  ext1 U; apply ext_inner_left ℂ; intro W
  rw [add_apply, inner_add_right, inner_sumR, inner_sumR, inner_sumR, add_apply, add_apply, inner_add_right, inner_add_right]; ring

/-! ### The pencils -/

/-- one side of the pencil of `G^t` -/
def PtS (P : Prof c C) (k η : ℝ) (z : ℂ) : HS →L[ℂ] HS := penS P k ((z / η) • mulL P.r + mulL P.V) 0 (z ^ 2 / k ^ 2)
/-- one side of the pencil of `G^c` -/
def PcS (P : Prof c C) (k η : ℝ) (z : ℂ) : HS →L[ℂ] HS := penS P k ((z / η) • 1) (mulL P.V) (z ^ 2 / k ^ 2)

theorem inner_PtS (P : Prof c C) (k η : ℝ) (z : ℂ) (U W : HS) :
    ⟪W, PtS P k η z U⟫ = Pt P k η z (HS.p U) (HS.x U) (HS.p W) (HS.x W) := by
  rw [PtS, inner_penS]; simp [Pt, wS_apply]
theorem inner_PcS (P : Prof c C) (k η : ℝ) (z : ℂ) (U W : HS) :
    ⟪W, PcS P k η z U⟫ = Pc P k η z (HS.p U) (HS.x U) (HS.p W) (HS.x W) := by
  rw [PcS, inner_penS]; simp [Pc, wS_apply]

def PtL (P1 P2 : Prof c C) (k η : ℝ) (z : ℂ) : HR →L[ℂ] HR := sumR (PtS P1 k η z) (PtS P2 k η z)
def PcL (P1 P2 : Prof c C) (k η : ℝ) (z : ℂ) : HR →L[ℂ] HR := sumR (PcS P1 k η z) (PcS P2 k η z)

variable {F V r : ℝ → ℝ} {P1 P2 : Prof c C} (L : LP F V r P1 P2)
include L

theorem LP.w1 (U : HR) : resP (wR F (HR.p U) (HR.x U)) = wS P1 (HR.P U) := by
  rw [wS_apply]; unfold wR wv; rw [map_sub, L.resP_F]; rfl
theorem LP.w2 (U : HR) : resM (wR F (HR.p U) (HR.x U)) = wS P2 (HR.M U) := by
  rw [wS_apply]; unfold wR wv; rw [map_sub, L.resM_F]
  simp only [HR.p_M, HR.x_M, map_neg, H1R.toL2_RM]
theorem LP.Q (k : ℝ) (U W : HR) : QsR V k (HR.p U) (HR.p W) = Qs P1 k (HS.p (HR.P U)) (HS.p (HR.P W)) +
    Qs P2 k (HS.p (HR.M U)) (HS.p (HR.M W)) := by
  unfold QsR Qs; rw [ipR_eq, LLn.inner_eq, L.resP_V, L.resM_V]
  simp only [HR.p_P, HR.p_M, H1R.toL2_RP, H1R.toL2_RM]; ring
omit L in
theorem ipR_x (k : ℝ) (U W : HR) : ipR k (HR.x U) (HR.x W) = ipk k (HS.x (HR.P U)) (HS.x (HR.P W)) +
    ipk k (HS.x (HR.M U)) (HS.x (HR.M W)) := by
  rw [ipR_eq]; simp only [HR.x_P, HR.x_M]
  congr 1
  simp only [ipk, map_neg, inner_neg_neg]

theorem LP.inner_Pt (k η : ℝ) (z : ℂ) (U W : HR) : ⟪W, PtL P1 P2 k η z U⟫ = PtR F V r k η z (HR.p U) (HR.x U) (HR.p W) (HR.x W) := by
  rw [PtL, inner_sumR, inner_PtS, inner_PtS]
  unfold PtR Pt
  rw [L.Q, ipR_x, LLn.inner_eq, L.w1, L.w2, map_add, map_add, map_smul, map_smul, L.resP_r, L.resM_r, L.resP_V, L.resM_V, L.w1, L.w2]
  simp only [wS_apply]; ring
theorem LP.inner_Pc (k η : ℝ) (z : ℂ) (U W : HR) : ⟪W, PcL P1 P2 k η z U⟫ = PcR F V k η z (HR.p U) (HR.x U) (HR.p W) (HR.x W) := by
  rw [PcL, inner_sumR, inner_PcS, inner_PcS]
  unfold PcR Pc
  rw [L.Q, ipR_x, LLn.inner_eq, L.w1, L.w2, map_add, map_add, map_smul, map_smul, L.resP_V, L.resM_V, L.w1, L.w2]
  simp only [wS_apply, HR.p_P, HR.p_M, H1R.toL2_RP, H1R.toL2_RM]; ring
omit L

/-! ### Fredholm property -/

section cop
variable {E1 E2 E3 : Type*} [NormedAddCommGroup E1] [NormedSpace ℂ E1] [NormedAddCommGroup E2] [NormedSpace ℂ E2] [NormedAddCommGroup E3] [NormedSpace ℂ E3]
theorem gAdd {S T : E1 →L[ℂ] E2} (hS : IsCompactOperator S) (hT : IsCompactOperator T) : IsCompactOperator (S + T : E1 →L[ℂ] E2) := hS.add hT
theorem gNeg {S : E1 →L[ℂ] E2} (hS : IsCompactOperator S) : IsCompactOperator (-S : E1 →L[ℂ] E2) := hS.neg
theorem gSmul {S : E1 →L[ℂ] E2} (a : ℂ) (hS : IsCompactOperator S) : IsCompactOperator (a • S : E1 →L[ℂ] E2) := hS.smul a
theorem gL {S : E1 →L[ℂ] E2} (B : E2 →L[ℂ] E3) (hS : IsCompactOperator S) : IsCompactOperator (B.comp S : E1 →L[ℂ] E3) := hS.clm_comp B
theorem gR {S : E2 →L[ℂ] E3} (B : E1 →L[ℂ] E2) (hS : IsCompactOperator S) : IsCompactOperator (S.comp B : E1 →L[ℂ] E3) := hS.comp_clm B
end cop

theorem compact_wS (P : Prof c C) {m : ℝ → ℝ} (hm : BddM m) (h0 : Tendsto m atTop (𝓝 0)) : IsCompactOperator ((mulL m).comp (wS P)) := by
  have hb : BddM (fun x => m x * P.F x) := ⟨hm.meas.mul P.bddF.meas, by
      obtain ⟨K, hK⟩ := hm.bdd
      refine ⟨K * C, fun x hx => ?_⟩
      rw [abs_mul, abs_of_pos (P.F_pos hx)]
      exact mul_le_mul (hK x hx) (P.F_le x hx.le) (P.F_pos hx).le ((abs_nonneg _).trans (hK x hx))⟩
  have e1 : (mulL m).comp (wS P) = ((mulL m).comp H1.toL2).comp HS.p -
      ((mulL (fun x => m x * P.F x)).comp H1.toL2).comp HS.x := by
    ext1 U
    simp only [wS, ContinuousLinearMap.comp_apply, sub_apply, map_sub]
    congr 1
    exact mulL_mulL hm P.bddF hb (fun x _ => rfl) _
  have h1 : Tendsto (fun x => m x * P.F x) atTop (𝓝 0) := by simpa using h0.mul P.F_tendsto
  rw [e1]
  exact ((compact_mul hm h0).comp_clm HS.p).sub ((compact_mul hb h1).comp_clm HS.x)

theorem compact_VS (P : Prof c C) : IsCompactOperator ((mulL P.V).comp (H1.toL2.comp HS.p)) :=
  (compact_mul P.bddV P.V_tendsto).comp_clm HS.p

theorem compact_sumR {S T : HS →L[ℂ] HS} (hS : IsCompactOperator S) (hT : IsCompactOperator T) : IsCompactOperator (sumR S T) :=
  gAdd (gL _ (gR _ hS)) (gL _ (gR _ hT))

theorem coer_arith {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.re) {α β ω N1 N2 : ℝ} (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2)
    (hω : 0 ≤ ω) (hα : min 1 (k ^ 2) * N1 ≤ α) (hβ : min 1 (k ^ 2) * N2 ≤ β) :
    z.re / ‖z‖ * min 1 (‖z‖ ^ 2 / k ^ 2) * min 1 (k ^ 2) * (N1 + N2) ≤
      ‖(α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β‖ := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (fun h => by simp [h] at hz)
  have hm : 0 < min 1 (k ^ 2) := lt_min one_pos (by positivity)
  have hα0 : 0 ≤ α := le_trans (by positivity) hα
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have h1 : (conj z * ((α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β)).re =
      z.re * α + ‖z‖ ^ 2 * ω + z.re * (‖z‖ ^ 2 / k ^ 2 * β) := by
    have e1 : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e2 : conj z * ((α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β) =
        conj z * (α:ℝ) + ((‖z‖ ^ 2 * ω : ℝ) : ℂ) + z * ((‖z‖ ^ 2 / k ^ 2 * β : ℝ) : ℂ) := by
      have : conj z * ((α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β) =
        conj z * (α:ℝ) + (conj z * z) * ω + z * ((conj z * z) / k ^ 2 * β) := by ring
      rw [this, e1]; push_cast; ring
    rw [e2]
    simp only [Complex.add_re, Complex.re_mul_ofReal, Complex.conj_re, Complex.ofReal_re]
  have h2 : (conj z * ((α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β)).re ≤ ‖z‖ * ‖(α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β‖ := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, RCLike.norm_conj]
  rw [h1] at h2
  set t := min 1 (‖z‖ ^ 2 / k ^ 2) with ht
  have t0 : 0 < t := lt_min one_pos (by positivity)
  have t1 : t ≤ 1 := min_le_left _ _
  have t2 : t ≤ ‖z‖ ^ 2 / k ^ 2 := min_le_right _ _
  have h3 : t * (min 1 (k ^ 2) * (N1 + N2)) ≤ α + ‖z‖ ^ 2 / k ^ 2 * β := by
    rw [mul_add, mul_add]
    refine add_le_add ?_ ?_
    · calc _ ≤ 1 * (min 1 (k ^ 2) * N1) := by gcongr
        _ ≤ α := by linarith
    · exact mul_le_mul t2 hβ (by positivity) (by positivity)
  have h4 : z.re * (t * (min 1 (k ^ 2) * (N1 + N2))) ≤ ‖z‖ * ‖(α:ℂ) + z * ω + z ^ 2 / k ^ 2 * β‖ := by
    have := mul_le_mul_of_nonneg_left h3 hz.le
    have h5 : 0 ≤ ‖z‖ ^ 2 * ω := by positivity
    linarith
  calc _ = z.re * (t * (min 1 (k ^ 2) * (N1 + N2))) / ‖z‖ := by ring
    _ ≤ _ := by rw [div_le_iff₀ hz0]; linarith

/-- the coercive part of one side -/
def AS (P : Prof c C) (k : ℝ) (τ z : ℂ) : HS →L[ℂ] HS :=
  (HS.p).adjoint.comp ((LapOp k).comp HS.p) + τ • (wS P).adjoint.comp (wS P) +
    (z ^ 2 / k ^ 2 : ℂ) • (HS.x).adjoint.comp ((LapOp k).comp HS.x)

theorem AS_self (P : Prof c C) (k : ℝ) (τ z : ℂ) (U : HS) : ⟪U, AS P k τ z U⟫ =
    (nk2 k (HS.p U) : ℂ) + τ * (‖wS P U‖ ^ 2 : ℝ) + z ^ 2 / k ^ 2 * nk2 k (HS.x U) := by
  simp only [AS, add_apply, ContinuousLinearMap.comp_apply, smul_apply, inner_add_right,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_LapOp, ipk_self]
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

theorem AS_bij (P1 P2 : Prof c C) {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.re) :
    Function.Bijective (sumR (AS P1 k (z * t) z) (AS P2 k (z * t) z)) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (fun h => by simp [h] at hz)
  apply bijective_of_coercive _ (c := z.re / ‖z‖ * min 1 (‖z‖ ^ 2 / k ^ 2) * min 1 (k ^ 2))
    (mul_pos (mul_pos (div_pos hz hz0) (lt_min one_pos (by positivity))) (lt_min one_pos (by positivity)))
  intro U
  have h := coer_arith hk hz (α := nk2 k (HS.p (HR.P U)) + nk2 k (HS.p (HR.M U))) (β := nk2 k (HS.x (HR.P U)) + nk2 k (HS.x (HR.M U)))
    (ω := t * (‖wS P1 (HR.P U)‖ ^ 2 + ‖wS P2 (HR.M U)‖ ^ 2)) (N1 := ‖HS.p (HR.P U)‖ ^ 2 + ‖HS.p (HR.M U)‖ ^ 2)
    (N2 := ‖HS.x (HR.P U)‖ ^ 2 + ‖HS.x (HR.M U)‖ ^ 2) (by positivity) (by positivity) (by positivity)
    (by rw [mul_add]; exact add_le_add (nk2_ge _) (nk2_ge _)) (by rw [mul_add]; exact add_le_add (nk2_ge _) (nk2_ge _))
  rw [HR.norm_sides, HS.norm_sq, HS.norm_sq, inner_sumR, AS_self, AS_self]
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · ring
  · congr 1; push_cast; ring

/-- `P^t_z` on the line is Fredholm of index zero: injective implies bijective. -/
theorem PtL_bij (P1 P2 : Prof c C) {k η : ℝ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.re)
    (hi : Function.Injective (PtL P1 P2 k η z)) : Function.Bijective (PtL P1 P2 k η z) := by
  let K : Prof c C → HS →L[ℂ] HS := fun P => -((H1.toL2.comp HS.p).adjoint.comp ((mulL P.V).comp (H1.toL2.comp HS.p))) +
    ((z / η) • (wS P).adjoint.comp ((mulL P.r).comp (wS P)) + (wS P).adjoint.comp ((mulL P.V).comp (wS P)))
  have hK : ∀ P : Prof c C, IsCompactOperator (K P) := fun P =>
    gAdd (gNeg (gL _ (compact_VS P))) (gAdd (gSmul _ (gL _ (compact_wS P P.bddr P.r_tendsto))) (gL _ (compact_wS P P.bddV P.V_tendsto)))
  have hAK : ∀ P : Prof c C, PtS P k η z = AS P k (z * (0:ℝ)) z + K P := by
    intro P
    ext1 U
    apply ext_inner_left ℂ; intro W
    rw [inner_PtS]
    simp only [AS, K, add_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
      inner_add_right, inner_neg_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      inner_LapOp, Pt, Qs, wS_apply]
    push_cast; ring
  have e : PtL P1 P2 k η z = sumR (AS P1 k (z * (0:ℝ)) z) (AS P2 k (z * (0:ℝ)) z) + sumR (K P1) (K P2) := by
    rw [PtL, hAK, hAK, sumR_add]
  rw [e] at hi ⊢
  exact bijective_of_compact_perturbation (AS_bij P1 P2 hk le_rfl hz) (compact_sumR (hK P1) (hK P2)) hi

/-- `P^c_z` on the line is Fredholm of index zero: injective implies bijective. -/
theorem PcL_bij (P1 P2 : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re)
    (hi : Function.Injective (PcL P1 P2 k η z)) : Function.Bijective (PcL P1 P2 k η z) := by
  let K : Prof c C → HS →L[ℂ] HS := fun P => -((H1.toL2.comp HS.p).adjoint.comp ((mulL P.V).comp (H1.toL2.comp HS.p))) +
    (wS P).adjoint.comp ((mulL P.V).comp (H1.toL2.comp HS.p))
  have hK : ∀ P : Prof c C, IsCompactOperator (K P) := fun P => gAdd (gNeg (gL _ (compact_VS P))) (gL _ (compact_VS P))
  have hAK : ∀ P : Prof c C, PcS P k η z = AS P k (z * (1 / η : ℝ)) z + K P := by
    intro P
    ext1 U
    apply ext_inner_left ℂ; intro W
    rw [inner_PcS]
    simp only [AS, K, add_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
      inner_add_right, inner_neg_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      inner_LapOp, Pc, Qs, wS_apply]
    push_cast; ring
  have e : PcL P1 P2 k η z = sumR (AS P1 k (z * (1 / η : ℝ)) z) (AS P2 k (z * (1 / η : ℝ)) z) + sumR (K P1) (K P2) := by
    rw [PcL, hAK, hAK, sumR_add]
  rw [e] at hi ⊢
  exact bijective_of_compact_perturbation (AS_bij P1 P2 hk (by positivity) hz) (compact_sumR (hK P1) (hK P2)) hi

theorem inj_iff_ker {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) :
    Function.Injective T ↔ ∀ U, (∀ W, ⟪W, T U⟫ = 0) → U = 0 := by
  rw [injective_iff_map_eq_zero]
  refine forall_congr' fun U => ⟨fun h h1 => h (ext_inner_left ℂ fun W => by simp [h1 W]),
    fun h h1 => h fun W => by simp [h1]⟩

/-! ### Resolvent sets -/

/-- `w = ψ - F ξ` on the line, as an operator -/
def wRL (F : ℝ → ℝ) : HR →L[ℂ] LLn := H1R.toL.comp HR.p - (mulR F).comp (H1R.toL.comp HR.x)
theorem wRL_apply (F : ℝ → ℝ) (U : HR) : wRL F U = wR F (HR.p U) (HR.x U) := rfl

theorem mul_r_inj (L : LP F V r P1 P2) (h1 : P1.Mono) (h2 : P2.Mono) (g : LLn) (h : mulR r g = 0) : g = 0 := by
  have key : ∀ (P : Prof c C), P.Mono → ∀ f : L2, mulL P.r f = 0 → f = 0 := fun P hP f hf =>
    mulL_injective P.bddr (fun x hx => (div_pos (hP.F1_pos x hx.le) P.b_pos).ne') (by rw [hf, map_zero])
  refine LLn.ext2 ?_ ?_
  · rw [map_zero]; exact key P1 h1 _ (by rw [← L.resP_r, h, map_zero])
  · rw [map_zero]; exact key P2 h2 _ (by rw [← L.resM_r, h, map_zero])

theorem Gt_resolventR (L : LP F V r P1 P2) (hP1 : P1.Mono) (hP2 : P2.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) :
    z ∈ (GtR F V r k η).resolventSet ↔ ∀ U : HR, (∀ W, ⟪W, PtL P1 P2 k η z U⟫ = 0) → U = 0 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hr := mul_r_inj L hP1 hP2
  rw [GtR, mem_resolventSet_graph (GtGR_single hr k η)]
  constructor
  · intro h U hU
    obtain ⟨x, hx, hu⟩ := h 0
    have key : ∀ W : HR, (∀ W', ⟪W', PtL P1 P2 k η z W⟫ = 0) →
        (HR.p W, HR.x W, (1 / k : ℂ) • z • HR.x W) = x := by
      intro W hW
      apply hu
      refine (Gt_weakR L.bF hr hk hη hz0 _ _ _ 0 0 0).2 ⟨by simp, fun χ ζ => ?_⟩
      have := hW (HR.mk χ ζ)
      rw [L.inner_Pt] at this
      simp only [HR.p_mk, HR.x_mk] at this
      rw [this]; simp [ipR]
    have h1 := (key U hU).trans (key 0 (by simp)).symm
    simp only [Prod.mk.injEq, map_zero] at h1
    exact HR.ext' (by simp [h1.1]) (by rw [h1.2.1]; simp)
  · intro h
    have hb := PtL_bij P1 P2 (η := η) hk hz ((inj_iff_ker _).2 h)
    rintro ⟨f1, f2, f3⟩
    set R : HR := (wRL F).adjoint ((1 / η : ℂ) • mulR r (H1R.toL f1 - mulR F (H1R.toL f2))) +
      (1 / k ^ 2 : ℂ) • (HR.x).adjoint (LapR k (z • f2 + (k:ℂ) • f3)) with hR
    have hRW : ∀ W : HR, ⟪W, R⟫ = ⟪wR F (HR.p W) (HR.x W), (1 / η : ℂ) • mulR r (H1R.toL f1 -
        mulR F (H1R.toL f2))⟫ + 1 / k ^ 2 * ipR k (z • f2 + (k:ℂ) • f3) (HR.x W) := by
      intro W
      rw [hR, inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right, inner_LapR, wRL_apply]
    obtain ⟨U, hU⟩ := hb.2 R
    refine ⟨(HR.p U, HR.x U, (1 / k : ℂ) • (z • HR.x U - f2)), ?_, ?_⟩
    · refine (Gt_weakR L.bF hr hk hη hz0 _ _ _ f1 f2 f3).2 ⟨rfl, fun χ ζ => ?_⟩
      have := hRW (HR.mk χ ζ)
      rw [← hU, L.inner_Pt] at this
      exact this
    · rintro ⟨ψ, ξ, φ⟩ hx
      obtain ⟨h1, h2⟩ := (Gt_weakR L.bF hr hk hη hz0 ψ ξ φ f1 f2 f3).1 hx
      have : HR.mk ψ ξ = U := by
        apply hb.1
        rw [hU]
        apply ext_inner_left ℂ; intro W
        rw [hRW, L.inner_Pt]
        exact h2 (HR.p W) (HR.x W)
      rw [← this, h1]; rfl

theorem Gc_resolventR (L : LP F V r P1 P2) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) :
    z ∈ (GcR F V k η).resolventSet ↔ ∀ U : HR, (∀ W, ⟪W, PcL P1 P2 k η z U⟫ = 0) → U = 0 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have ekz : (k / z * (z / k) : ℂ) = 1 := by field_simp
  have ekz' : (z / k * (k / z) : ℂ) = 1 := by field_simp
  rw [GcR, mem_resolventSet_graph (GcGR_single F V k η)]
  constructor
  · intro h U hU
    obtain ⟨x, hx, hu⟩ := h 0
    have key : ∀ W : HR, (∀ W', ⟪W', PcL P1 P2 k η z W⟫ = 0) → (HR.p W, (z / k : ℂ) • HR.x W) = x := by
      intro W hW
      apply hu
      refine (Gc_weakR L hk hη hz0 _ _ 0 0).2 (fun χ ζ => ?_)
      have := hW (HR.mk χ ζ)
      rw [L.inner_Pc] at this
      simp only [HR.p_mk, HR.x_mk] at this
      rw [smul_smul, ekz, one_smul, this]; simp [ipR]
    have h1 := (key U hU).trans (key 0 (by simp)).symm
    simp only [Prod.mk.injEq, map_zero, smul_zero] at h1
    have h2 : HR.x U = 0 := by
      have := congrArg (fun y => (k / z : ℂ) • y) h1.2
      simpa only [smul_smul, ekz, one_smul, smul_zero] using this
    exact HR.ext' (by simp [h1.1]) (by rw [h2]; simp)
  · intro h
    have hb := PcL_bij P1 P2 hk hη hz ((inj_iff_ker _).2 h)
    rintro ⟨a, b⟩
    set R : HR := (1 / η : ℂ) • (wRL F).adjoint (H1R.toL a) + (1 / k : ℂ) • (HR.x).adjoint (LapR k b) with hR
    have hRW : ∀ W : HR, ⟪W, R⟫ = 1 / η * ⟪wR F (HR.p W) (HR.x W), H1R.toL a⟫ + 1 / k * ipR k b (HR.x W) := by
      intro W
      rw [hR, inner_add_right, inner_smul_right, inner_smul_right,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, inner_LapR, wRL_apply]
    obtain ⟨U, hU⟩ := hb.2 R
    refine ⟨(HR.p U, (z / k : ℂ) • HR.x U), ?_, ?_⟩
    · refine (Gc_weakR L hk hη hz0 _ _ a b).2 (fun χ ζ => ?_)
      have := hRW (HR.mk χ ζ)
      rw [← hU, L.inner_Pc] at this
      rw [smul_smul, ekz, one_smul]
      exact this
    · rintro ⟨ψ, φ⟩ hx
      have h2 := (Gc_weakR L hk hη hz0 ψ φ a b).1 hx
      have : HR.mk ψ ((k / z : ℂ) • φ) = U := by
        apply hb.1
        rw [hU]
        apply ext_inner_left ℂ; intro W
        rw [hRW, L.inner_Pc]
        exact h2 (HR.p W) (HR.x W)
      rw [← this]
      simp only [HR.p_mk, HR.x_mk, smul_smul, ekz', one_smul]

end

end Tearing
