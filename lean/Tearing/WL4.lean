import Tearing.WL3
import Tearing.Bar

/-! # Criteria for the spectrum on the whole line -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- energy of one side: `Q(ψ) + ∫ m|w|² + κ‖ξ‖_k²` -/
def ESv (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ : ℝ) (U : HS) : ℝ := Qr P k (HS.p U) + wq m (wS P U) + κ * nk2 k (HS.x U)
/-- energy on the line -/
def ELv (P1 P2 : Prof c C) (k : ℝ) (m1 m2 : ℝ → ℝ) (κ : ℝ) (U : HR) : ℝ := ESv P1 k m1 κ (HR.P U) + ESv P2 k m2 κ (HR.M U)
/-- the operators of the energy forms -/
def EmS (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ : ℝ) : HS →L[ℂ] HS := penS P k (mulL m) 0 κ
def EmL (P1 P2 : Prof c C) (k : ℝ) (m1 m2 : ℝ → ℝ) (κ : ℝ) : HR →L[ℂ] HR := sumR (EmS P1 k m1 κ) (EmS P2 k m2 κ)

theorem inner_EmS (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ : ℝ) (U W : HS) :
    ⟪W, EmS P k m κ U⟫ = Qs P k (HS.p U) (HS.p W) + ⟪wS P W, mulL m (wS P U)⟫ + κ * ipk k (HS.x U) (HS.x W) := by
  rw [EmS, inner_penS]; simp
theorem EmS_self (P : Prof c C) (k : ℝ) {m : ℝ → ℝ} (hm : BddM m) (κ : ℝ) (U : HS) : ⟪U, EmS P k m κ U⟫ = (ESv P k m κ U : ℂ) := by
  rw [inner_EmS, Qs_self, inner_mulL_self hm, ipk_self, ESv]; push_cast; ring
theorem EmS_symm (P : Prof c C) (k : ℝ) {m : ℝ → ℝ} (hm : BddM m) (κ : ℝ) (U W : HS) :
    ⟪U, EmS P k m κ W⟫ = conj ⟪W, EmS P k m κ U⟫ := by
  rw [inner_EmS, inner_EmS]
  simp only [map_add, map_mul, Complex.conj_ofReal, Qs_conj, ipk_conj, inner_conj_symm]
  rw [mulL_symm hm]
theorem inner_EmL (P1 P2 : Prof c C) (k : ℝ) (m1 m2 : ℝ → ℝ) (κ : ℝ) (U W : HR) :
    ⟪W, EmL P1 P2 k m1 m2 κ U⟫ = ⟪HR.P W, EmS P1 k m1 κ (HR.P U)⟫ + ⟪HR.M W, EmS P2 k m2 κ (HR.M U)⟫ := inner_sumR _ _ _ _
theorem EmL_self (P1 P2 : Prof c C) (k : ℝ) {m1 m2 : ℝ → ℝ} (h1 : BddM m1) (h2 : BddM m2) (κ : ℝ) (U : HR) :
    ⟪U, EmL P1 P2 k m1 m2 κ U⟫ = (ELv P1 P2 k m1 m2 κ U : ℂ) := by
  rw [inner_EmL, EmS_self P1 k h1, EmS_self P2 k h2, ELv]; push_cast; ring
theorem EmL_symm (P1 P2 : Prof c C) (k : ℝ) {m1 m2 : ℝ → ℝ} (h1 : BddM m1) (h2 : BddM m2) (κ : ℝ) (U W : HR) :
    ⟪U, EmL P1 P2 k m1 m2 κ W⟫ = conj ⟪W, EmL P1 P2 k m1 m2 κ U⟫ := by
  rw [inner_EmL, inner_EmL, EmS_symm P1 k h1, EmS_symm P2 k h2, map_add]

/-- coercivity of one side on `{ψ(0) = 0}` -/
theorem side_coer (P : Prof c C) {k κ : ℝ} (hk : 0 < k) (hκ : 0 < κ) : ∃ d, 0 < d ∧ ∀ U : HS, H1.f (HS.p U) 0 = 0 →
    d * ‖U‖ ^ 2 ≤ Qr P k (HS.p U) + κ * nk2 k (HS.x U) := by
  have hC := P.C_pos
  set m := min (k ^ 2 / (k ^ 2 + C)) κ with hm
  have hm0 : 0 < m := lt_min (by positivity) hκ
  refine ⟨m * min 1 (k ^ 2), mul_pos hm0 (lt_min one_pos (by positivity)), fun U hU => ?_⟩
  have h1 := Qr_coercive P hk ⟨HS.p U, hU⟩
  have h4 := nk2_ge (k := k) (HS.p U)
  have h5 := nk2_ge (k := k) (HS.x U)
  have h6 : m * nk2 k (HS.p U) ≤ Qr P k (HS.p U) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (nk2_nonneg _ _)).trans h1
  have h7 : m * nk2 k (HS.x U) ≤ κ * nk2 k (HS.x U) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (nk2_nonneg _ _)
  have h8 := mul_le_mul_of_nonneg_left h4 hm0.le
  have h9 := mul_le_mul_of_nonneg_left h5 hm0.le
  rw [HS.norm_sq]
  nlinarith

theorem line_coer (P1 P2 : Prof c C) {k κ : ℝ} (hk : 0 < k) (hκ : 0 < κ) : ∃ d, 0 < d ∧ ∀ U : HR, HR.p0 U = 0 →
    ∀ m1 m2 : ℝ → ℝ, (∀ x > 0, 0 ≤ m1 x) → (∀ x > 0, 0 ≤ m2 x) → d * ‖U‖ ^ 2 ≤ ELv P1 P2 k m1 m2 κ U := by
  obtain ⟨d1, hd1, h1⟩ := side_coer P1 hk hκ
  obtain ⟨d2, hd2, h2⟩ := side_coer P2 hk hκ
  refine ⟨min d1 d2, lt_min hd1 hd2, fun U hU m1 m2 h3 h4 => ?_⟩
  have a1 := h1 (HR.P U) hU
  have a2 := h2 (HR.M U) (by rw [← HR.p0_M]; exact hU)
  have a3 := wq_nonneg h3 (wS P1 (HR.P U))
  have a4 := wq_nonneg h4 (wS P2 (HR.M U))
  have a5 := mul_le_mul_of_nonneg_right (min_le_left d1 d2) (sq_nonneg ‖HR.P U‖)
  have a6 := mul_le_mul_of_nonneg_right (min_le_right d1 d2) (sq_nonneg ‖HR.M U‖)
  rw [HR.norm_sides, mul_add]
  unfold ELv ESv; linarith

/-! ### Transported resistivity -/

/-- the damping weight of the transported model -/
def mT (P : Prof c C) (σ : ℝ) (x : ℝ) : ℝ := σ * P.r x + P.V x
theorem mT_bdd (P : Prof c C) (σ : ℝ) : BddM (mT P σ) :=
  ⟨(P.bddr.meas.const_mul _).add P.bddV.meas, by
      obtain ⟨M1, h1⟩ := P.bddr.bdd
      obtain ⟨M2, h2⟩ := P.bddV.bdd
      refine ⟨|σ| * M1 + M2, fun x hx => (abs_add_le _ _).trans ?_⟩
      rw [abs_mul]
      have := h1 x hx; have := h2 x hx; gcongr⟩
theorem mT_nonneg (P : Prof c C) (hP : P.Mono) {σ : ℝ} (hσ : 0 ≤ σ) : ∀ x > 0, 0 ≤ mT P σ x := fun x hx =>
  add_nonneg (mul_nonneg hσ (div_pos (hP.F1_pos x (le_of_lt hx)) P.b_pos).le) (hP.V_nonneg x (le_of_lt hx))
theorem wqr_nonneg (P : Prof c C) (hP : P.Mono) (w : L2) : 0 ≤ wq P.r w :=
  wq_nonneg (fun x hx => (div_pos (hP.F1_pos x (le_of_lt hx)) P.b_pos).le) w
theorem mulL_mT (P : Prof c C) (σ : ℝ) (f : L2) : mulL (mT P σ) f = (σ:ℂ) • mulL P.r f + mulL P.V f := by
  apply Lp.ext
  filter_upwards [mulL_ae (mT_bdd P σ) f, Lp.coeFn_add ((σ:ℂ) • mulL P.r f) (mulL P.V f), Lp.coeFn_smul (σ:ℂ) (mulL P.r f), mulL_ae P.bddr f, mulL_ae P.bddV f]
    with x a b d e g
  rw [a, b, Pi.add_apply, d, Pi.smul_apply, e, g, smul_eq_mul, mT]; push_cast; ring

/-- the three operators of the quadratic family -/
def Q0t (P1 P2 : Prof c C) (k : ℝ) : HR →L[ℂ] HR := sumR (penS P1 k (mulL P1.V) 0 0) (penS P2 k (mulL P2.V) 0 0)
def D1t (P1 P2 : Prof c C) (η : ℝ) : HR →L[ℂ] HR :=
  sumR ((1 / η : ℂ) • (wS P1).adjoint.comp ((mulL P1.r).comp (wS P1))) ((1 / η : ℂ) • (wS P2).adjoint.comp ((mulL P2.r).comp (wS P2)))
def D2t (k : ℝ) : HR →L[ℂ] HR :=
  sumR ((1 / k ^ 2 : ℂ) • (HS.x).adjoint.comp ((LapOp k).comp HS.x)) ((1 / k ^ 2 : ℂ) • (HS.x).adjoint.comp ((LapOp k).comp HS.x))

variable (P1 P2 : Prof c C)

theorem inner_Q0t (k : ℝ) (U W : HR) : ⟪W, Q0t P1 P2 k U⟫ =
    (Qs P1 k (HS.p (HR.P U)) (HS.p (HR.P W)) + ⟪wS P1 (HR.P W), mulL P1.V (wS P1 (HR.P U))⟫) +
    (Qs P2 k (HS.p (HR.M U)) (HS.p (HR.M W)) + ⟪wS P2 (HR.M W), mulL P2.V (wS P2 (HR.M U))⟫) := by
  rw [Q0t, inner_sumR, inner_penS, inner_penS]; simp
theorem inner_D1t (η : ℝ) (U W : HR) : ⟪W, D1t P1 P2 η U⟫ =
    1 / η * (⟪wS P1 (HR.P W), mulL P1.r (wS P1 (HR.P U))⟫ + ⟪wS P2 (HR.M W), mulL P2.r (wS P2 (HR.M U))⟫) := by
  rw [D1t, inner_sumR]
  simp only [smul_apply, inner_smul_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]; ring
theorem inner_D2t (k : ℝ) (U W : HR) : ⟪W, D2t k U⟫ =
    1 / k ^ 2 * (ipk k (HS.x (HR.P U)) (HS.x (HR.P W)) + ipk k (HS.x (HR.M U)) (HS.x (HR.M W))) := by
  rw [D2t, inner_sumR]
  simp only [smul_apply, inner_smul_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_LapOp]; ring

theorem PtL_BT (k η : ℝ) (z : ℂ) : PtL P1 P2 k η z = BT (Q0t P1 P2 k) (D1t P1 P2 η) (D2t k) z := by
  ext1 U; apply ext_inner_left ℂ; intro W
  rw [PtL, inner_sumR, inner_PtS, inner_PtS]
  simp only [BT, add_apply, smul_apply, inner_add_right, inner_smul_right, inner_Q0t, inner_D1t, inner_D2t, Pt, wS_apply]
  ring

theorem BE_ELv (k η s : ℝ) (U : HR) :
    BE (Q0t P1 P2 k) (D1t P1 P2 η) (D2t k) s U = ELv P1 P2 k (mT P1 (s / η)) (mT P2 (s / η)) (s ^ 2 / k ^ 2) U := by
  have h : ((BE (Q0t P1 P2 k) (D1t P1 P2 η) (D2t k) s U : ℝ) : ℂ) = (ELv P1 P2 k (mT P1 (s / η)) (mT P2 (s / η)) (s ^ 2 / k ^ 2) U : ℝ) := by
    have r1 : ⟪U, Q0t P1 P2 k U⟫ = (((⟪U, Q0t P1 P2 k U⟫).re : ℝ) : ℂ) := by
      rw [inner_Q0t, Qs_self, Qs_self, inner_mulL_self P1.bddV, inner_mulL_self P2.bddV]; norm_cast
    have r2 : ⟪U, D1t P1 P2 η U⟫ = (((⟪U, D1t P1 P2 η U⟫).re : ℝ) : ℂ) := by
      rw [inner_D1t, inner_mulL_self P1.bddr, inner_mulL_self P2.bddr]; norm_cast
    have r3 : ⟪U, D2t k U⟫ = (((⟪U, D2t k U⟫).re : ℝ) : ℂ) := by
      rw [inner_D2t, ipk_self, ipk_self]; norm_cast
    rw [← EmL_self P1 P2 k (mT_bdd P1 _) (mT_bdd P2 _), inner_EmL, inner_EmS, inner_EmS, mulL_mT, mulL_mT]
    unfold BE
    push_cast
    rw [← r1, ← r2, ← r3, inner_Q0t, inner_D1t, inner_D2t]
    simp only [inner_add_right, inner_smul_right]
    push_cast; ring
  exact_mod_cast h

theorem barL (hP1 : P1.Mono) (hP2 : P2.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    Bar (Q0t P1 P2 k) (D1t P1 P2 η) (D2t k) HR.p0 where
  sQ u v := by
    rw [inner_Q0t, inner_Q0t]; simp only [map_add, Qs_conj, inner_conj_symm]
    rw [mulL_symm P1.bddV, mulL_symm P2.bddV]
  s1 u v := by
    rw [inner_D1t, inner_D1t]; simp only [map_add, map_mul, inner_conj_symm, map_div₀, map_one, Complex.conj_ofReal]
    rw [mulL_symm P1.bddr, mulL_symm P2.bddr]
  s2 u v := by
    rw [inner_D2t, inner_D2t]; simp only [map_add, map_mul, ipk_conj, map_div₀, map_one, map_pow, Complex.conj_ofReal]
  p1 u := by
    rw [inner_D1t, inner_mulL_self P1.bddr, inner_mulL_self P2.bddr]
    have h1 := wqr_nonneg P1 hP1 (wS P1 (HR.P u))
    have h2 := wqr_nonneg P2 hP2 (wS P2 (HR.M u))
    rw [show (1 / η * ((wq P1.r (wS P1 (HR.P u)) : ℂ) + wq P2.r (wS P2 (HR.M u))) : ℂ) =
      ((1 / η * (wq P1.r (wS P1 (HR.P u)) + wq P2.r (wS P2 (HR.M u))) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    exact mul_nonneg (by positivity) (add_nonneg h1 h2)
  p2 u := by
    rw [inner_D2t, ipk_self, ipk_self]
    rw [show (1 / k ^ 2 * ((nk2 k (HS.x (HR.P u)) : ℂ) + nk2 k (HS.x (HR.M u))) : ℂ) =
      ((1 / k ^ 2 * (nk2 k (HS.x (HR.P u)) + nk2 k (HS.x (HR.M u))) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    exact mul_nonneg (by positivity) (add_nonneg (nk2_nonneg _ _) (nk2_nonneg _ _))
  dp u hu := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    rw [inner_D2t, ipk_self, ipk_self, show (1 / k ^ 2 * ((nk2 k (HS.x (HR.P u)) : ℂ) + nk2 k (HS.x (HR.M u))) : ℂ) =
      ((1 / k ^ 2 * (nk2 k (HS.x (HR.P u)) + nk2 k (HS.x (HR.M u))) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re] at h2
    rw [inner_D1t, inner_mulL_self P1.bddr, inner_mulL_self P2.bddr, show (1 / η * ((wq P1.r (wS P1 (HR.P u)) : ℂ) + wq P2.r (wS P2 (HR.M u))) : ℂ) =
      ((1 / η * (wq P1.r (wS P1 (HR.P u)) + wq P2.r (wS P2 (HR.M u))) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re] at h1
    have a1 := wqr_nonneg P1 hP1 (wS P1 (HR.P u))
    have a2 := wqr_nonneg P2 hP2 (wS P2 (HR.M u))
    have a3 := nk2_nonneg k (HS.x (HR.P u))
    have a4 := nk2_nonneg k (HS.x (HR.M u))
    have b1 : wq P1.r (wS P1 (HR.P u)) + wq P2.r (wS P2 (HR.M u)) ≤ 0 := nonpos_of_mul_nonpos_right h1 (by positivity)
    have b2 : nk2 k (HS.x (HR.P u)) + nk2 k (HS.x (HR.M u)) ≤ 0 := nonpos_of_mul_nonpos_right h2 (by positivity)
    have key : ∀ (P : Prof c C), P.Mono → ∀ U : HS, wq P.r (wS P U) = 0 → nk2 k (HS.x U) = 0 → U = 0 := by
      intro P hP U e1 e2
      have q1 := wq_eq_zero P.bddr (fun x hx => div_pos (hP.F1_pos x (le_of_lt hx)) P.b_pos) e1
      have q2 : HS.x U = 0 := by
        have := nk2_ge (k := k) (HS.x U)
        rw [e2] at this
        have hm : 0 < min 1 (k ^ 2) := lt_min one_pos (by positivity)
        have : ‖HS.x U‖ ^ 2 ≤ 0 := by
          by_contra h; push Not at h; have := mul_pos hm h; linarith
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
      refine HS.ext' ?_ (by rw [q2, map_zero])
      rw [map_zero]
      apply H1.toL2_injective
      rw [wS_apply, wv, q2] at q1
      simpa using q1
    apply hu
    exact HR.ext_sides (by rw [map_zero]; exact key P1 hP1 (HR.P u) (by linarith) (by linarith)) (by rw [map_zero]; exact key P2 hP2 (HR.M u) (by linarith) (by linarith))
  un := by
    obtain ⟨U, h, -⟩ := HR.glue (HS.mk (P1.e 1) 0) (HS.mk (P1.e 1) 0) rfl (by simp)
    exact ⟨U, by rw [HR.p0_P, h, HS.p_mk]; exact (P1.outer one_pos).e0⟩
  co s hs := by
    obtain ⟨d, hd, h⟩ := line_coer P1 P2 hk (show 0 < s ^ 2 / k ^ 2 by positivity)
    refine ⟨d, hd, fun u hu => ?_⟩
    have := BE_ELv P1 P2 k η s u
    unfold BE at this
    rw [this]
    exact h u hu _ _ (mT_nonneg P1 hP1 (by positivity)) (mT_nonneg P2 hP2 (by positivity))

/-- pointwise bound: `V(|ψ - Fξ|² - |ψ|²) ≥ -(k²/2)|ψ|² - (2C⁴/k²)|ξ|²` integrated -/
theorem pot_low (P : Prof c C) (hP : P.Mono) {k : ℝ} (hk : 0 < k) (U : HS) :
    -(k ^ 2 / 2 * ‖H1.toL2 (HS.p U)‖ ^ 2) - 2 * C ^ 4 / k ^ 2 * ‖H1.toL2 (HS.x U)‖ ^ 2 ≤ wq P.V (wS P U) - wq P.V (H1.toL2 (HS.p U)) := by
  have hC := P.C_pos
  have i1 := wq_int P.bddV (wS P U)
  have i2 := wq_int P.bddV (H1.toL2 (HS.p U))
  have i3 : Integrable (fun x => ‖(H1.toL2 (HS.p U)) x‖ ^ 2) μp := (L2.memLp _).norm.integrable_sq
  have i4 : Integrable (fun x => ‖(H1.toL2 (HS.x U)) x‖ ^ 2) μp := (L2.memLp _).norm.integrable_sq
  have hw : wS P U = H1.toL2 (HS.p U) - mulL P.F (H1.toL2 (HS.x U)) := rfl
  have e : -(k ^ 2 / 2 * ‖H1.toL2 (HS.p U)‖ ^ 2) - 2 * C ^ 4 / k ^ 2 * ‖H1.toL2 (HS.x U)‖ ^ 2 =
      ∫ x in Ioi (0:ℝ), (-(k ^ 2 / 2 * ‖(H1.toL2 (HS.p U)) x‖ ^ 2) - 2 * C ^ 4 / k ^ 2 * ‖(H1.toL2 (HS.x U)) x‖ ^ 2) := by
    have q := integral_sub (i3.const_mul (k ^ 2 / 2)).neg (i4.const_mul (2 * C ^ 4 / k ^ 2))
    simp only [Pi.neg_apply] at q
    rw [q, integral_neg, integral_const_mul, integral_const_mul, L2.norm_sq, L2.norm_sq]
  rw [e, wq, wq, ← integral_sub i1 i2]
  refine integral_mono_ae ((i3.const_mul _).neg.sub (i4.const_mul _)) (i1.sub i2) ?_
  filter_upwards [Lp.coeFn_sub (H1.toL2 (HS.p U)) (mulL P.F (H1.toL2 (HS.x U))), mulL_ae P.bddF (H1.toL2 (HS.x U)), ae_μp_pos] with x a b hx
  have hx : 0 < x := hx
  rw [hw, a, Pi.sub_apply, b]
  set ψ := (H1.toL2 (HS.p U)) x
  set ξ := (H1.toL2 (HS.x U)) x
  have hV := hP.V_nonneg x hx.le
  have hV2 : P.V x ≤ C := P.V_le hx.le |> (le_abs_self _).trans
  have hF := P.F_nonneg hx.le
  have hF2 := P.F_le x hx.le
  have h1 : ‖ψ‖ ^ 2 - 2 * (P.F x * (‖ψ‖ * ‖ξ‖)) ≤ ‖ψ - P.F x * ξ‖ ^ 2 := by
    have := norm_sub_norm_le ψ (P.F x * ξ)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hF] at this
    have h2 := norm_nonneg (ψ - P.F x * ξ)
    rcases le_total (P.F x * ‖ξ‖) ‖ψ‖ with h | h
    · have := pow_le_pow_left₀ (sub_nonneg.2 h) this 2
      nlinarith [sq_nonneg (P.F x * ‖ξ‖)]
    · nlinarith [norm_nonneg ψ, sq_nonneg ‖ψ - P.F x * ξ‖]
  have h3 : P.V x * (P.F x * (‖ψ‖ * ‖ξ‖)) ≤ C * (C * (‖ψ‖ * ‖ξ‖)) := by gcongr
  have h4 : 2 * (C * (C * (‖ψ‖ * ‖ξ‖))) ≤ k ^ 2 / 2 * ‖ψ‖ ^ 2 + 2 * C ^ 4 / k ^ 2 * ‖ξ‖ ^ 2 := by
    have : 0 ≤ (k ^ 2 * ‖ψ‖ - 2 * C ^ 2 * ‖ξ‖) ^ 2 / (2 * k ^ 2) := by positivity
    have e : (k ^ 2 * ‖ψ‖ - 2 * C ^ 2 * ‖ξ‖) ^ 2 / (2 * k ^ 2) = k ^ 2 / 2 * ‖ψ‖ ^ 2 + 2 * C ^ 4 / k ^ 2 * ‖ξ‖ ^ 2 - 2 * (C * (C * (‖ψ‖ * ‖ξ‖))) := by
      field_simp; ring
    linarith
  have h5 := mul_le_mul_of_nonneg_left h1 hV
  nlinarith

/-- positivity of the energy for `s > √2 C²/k` -/
theorem ELt_large (hP1 : P1.Mono) (hP2 : P2.Mono) {k η s : ℝ} (hk : 0 < k) (hη : 0 < η) (hs : 0 < s) (h : 2 * C ^ 4 / k ^ 2 < s ^ 2) {U : HR} (hU : U ≠ 0) :
    0 < ELv P1 P2 k (mT P1 (s / η)) (mT P2 (s / η)) (s ^ 2 / k ^ 2) U := by
  have hσ : 0 ≤ s / η := by positivity
  have key : ∀ P : Prof c C, P.Mono → ∀ W : HS, k ^ 2 / 2 * ‖H1.toL2 (HS.p W)‖ ^ 2 + (s ^ 2 - 2 * C ^ 4 / k ^ 2) * ‖H1.toL2 (HS.x W)‖ ^ 2 ≤
      ESv P k (mT P (s / η)) (s ^ 2 / k ^ 2) W := by
    intro P hP W
    have a1 := pot_low P hP hk W
    have a2 : wq (mT P (s / η)) (wS P W) = s / η * wq P.r (wS P W) + wq P.V (wS P W) := by
      unfold wq
      rw [← integral_const_mul]
      refine Eq.trans ?_ (integral_add ((wq_int P.bddr _).const_mul _) (wq_int P.bddV _))
      apply integral_congr_ae; filter_upwards with x; unfold mT; ring
    have a3 := mul_nonneg hσ (wqr_nonneg P hP (wS P W))
    have a4 := Qr_int P k (HS.p W)
    have a5 : s ^ 2 * ‖H1.toL2 (HS.x W)‖ ^ 2 ≤ s ^ 2 / k ^ 2 * nk2 k (HS.x W) := by
      unfold nk2
      have : s ^ 2 / k ^ 2 * (‖H1.d (HS.x W)‖ ^ 2 + k ^ 2 * ‖H1.toL2 (HS.x W)‖ ^ 2) = s ^ 2 / k ^ 2 * ‖H1.d (HS.x W)‖ ^ 2 + s ^ 2 * ‖H1.toL2 (HS.x W)‖ ^ 2 := by
        field_simp
      rw [this]; have : 0 ≤ s ^ 2 / k ^ 2 * ‖H1.d (HS.x W)‖ ^ 2 := by positivity
      linarith
    unfold ESv; rw [a2, a4]; unfold nk2 at a5 ⊢
    nlinarith [sq_nonneg ‖H1.d (HS.p W)‖]
  have k1 := key P1 hP1 (HR.P U)
  have k2 := key P2 hP2 (HR.M U)
  have hd : 0 < s ^ 2 - 2 * C ^ 4 / k ^ 2 := by linarith
  have hz : ∀ W : HS, k ^ 2 / 2 * ‖H1.toL2 (HS.p W)‖ ^ 2 + (s ^ 2 - 2 * C ^ 4 / k ^ 2) * ‖H1.toL2 (HS.x W)‖ ^ 2 ≤ 0 → W = 0 := by
    intro W hW
    have b1 : 0 ≤ k ^ 2 / 2 * ‖H1.toL2 (HS.p W)‖ ^ 2 := by positivity
    have b2 : 0 ≤ (s ^ 2 - 2 * C ^ 4 / k ^ 2) * ‖H1.toL2 (HS.x W)‖ ^ 2 := by positivity
    have c1 : ‖H1.toL2 (HS.p W)‖ ^ 2 = 0 := (mul_eq_zero.1 (show k ^ 2 / 2 * ‖H1.toL2 (HS.p W)‖ ^ 2 = 0 by linarith)).resolve_left (by positivity)
    have c2 : ‖H1.toL2 (HS.x W)‖ ^ 2 = 0 := (mul_eq_zero.1 (show (s ^ 2 - 2 * C ^ 4 / k ^ 2) * ‖H1.toL2 (HS.x W)‖ ^ 2 = 0 by linarith)).resolve_left hd.ne'
    have d1 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 c1)
    have d2 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 c2)
    exact HS.ext' (H1.toL2_injective (by rw [d1]; simp)) (H1.toL2_injective (by rw [d2]; simp))
  by_contra hcon
  push Not at hcon
  unfold ELv at hcon
  have n1 : ∀ W : HS, 0 ≤ k ^ 2 / 2 * ‖H1.toL2 (HS.p W)‖ ^ 2 + (s ^ 2 - 2 * C ^ 4 / k ^ 2) * ‖H1.toL2 (HS.x W)‖ ^ 2 := fun W => by positivity
  exact hU (HR.ext_sides (by rw [map_zero]; exact hz _ (by linarith [n1 (HR.M U)])) (by rw [map_zero]; exact hz _ (by linarith [n1 (HR.P U)])))

variable {P1 P2} {F V r : ℝ → ℝ} (L : LP F V r P1 P2) (hP1 : P1.Mono) (hP2 : P2.Mono)
include L hP1 hP2

/-- the spectrum of `G^t` in the right half-plane consists of the zeros of `𝔪` -/
theorem specT {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) : z ∉ (GtR F V r k η).resolventSet ↔
    ∃ s : ℝ, 0 < s ∧ z = s ∧ Bar.m (Q0t P1 P2 k) (D1t P1 P2 η) (D2t k) HR.p0 s = 0 := by
  rw [Gt_resolventR L hP1 hP2 hk hη hz, ← (barL P1 P2 hP1 hP2 hk hη).ker_char hz, PtL_BT]
  push Not
  exact ⟨fun ⟨U, a, b⟩ => ⟨U, b, a⟩, fun ⟨U, a, b⟩ => ⟨U, b, a⟩⟩

/-- exclusion: if the energy at `s` is positive definite, there is no spectrum with `Re z ≥ s` -/
theorem exclT {k η s : ℝ} (hk : 0 < k) (hη : 0 < η) (hs : 0 < s)
    (h : ∀ U : HR, U ≠ 0 → 0 < ELv P1 P2 k (mT P1 (s / η)) (mT P2 (s / η)) (s ^ 2 / k ^ 2) U) :
    ∀ z : ℂ, s ≤ z.re → z ∈ (GtR F V r k η).resolventSet := by
  intro z hz
  have B := barL P1 P2 hP1 hP2 hk hη
  by_contra hcon
  obtain ⟨s', hs', rfl, h0⟩ := (specT L hP1 hP2 hk hη (hs.trans_le hz)).1 hcon
  rw [Complex.ofReal_re] at hz
  obtain ⟨⟨U, hU, e⟩, -⟩ := B.m_isLeast hs
  have hU0 : U ≠ 0 := fun h0 => by rw [h0, mem_setOf_eq, map_zero] at hU; exact zero_ne_one hU
  have h1 : 0 < Bar.m (Q0t P1 P2 k) (D1t P1 P2 η) (D2t k) HR.p0 s := by rw [← e, BE_ELv]; exact h U hU0
  have h2 := B.m_strictMono.monotoneOn hs hs' hz
  rw [h0] at h2; linarith

/-- existence: if the energy at `s` is negative somewhere, there is an eigenvalue beyond `s` -/
theorem existT {k η s : ℝ} (hk : 0 < k) (hη : 0 < η) (hs : 0 < s)
    (h : ∃ U : HR, ELv P1 P2 k (mT P1 (s / η)) (mT P2 (s / η)) (s ^ 2 / k ^ 2) U < 0) :
    ∃ γ : ℝ, s < γ ∧ (γ : ℂ) ∉ (GtR F V r k η).resolventSet := by
  have B := barL P1 P2 hP1 hP2 hk hη
  obtain ⟨U, hU⟩ := h
  have hC := P1.C_pos
  obtain ⟨d, hd, hco⟩ := B.co s hs
  have hp : HR.p0 U ≠ 0 := by
    intro h0
    have := hco U h0
    rw [show (⟪U, Q0t P1 P2 k U⟫).re + s * (⟪U, D1t P1 P2 η U⟫).re + s ^ 2 * (⟪U, D2t k U⟫).re = BE (Q0t P1 P2 k) (D1t P1 P2 η) (D2t k) s U from rfl, BE_ELv] at this
    have : 0 ≤ d * ‖U‖ ^ 2 := by positivity
    linarith
  have h1 : Bar.m (Q0t P1 P2 k) (D1t P1 P2 η) (D2t k) HR.p0 s < 0 := by
    obtain ⟨Us, b1, b2, b3, b4⟩ := B.exists_min hs
    have q := b3 U
    rw [BE_ELv P1 P2 k η s U] at q
    have hp2 : 0 < ‖HR.p0 U‖ ^ 2 := by positivity
    have q2 : BE (Q0t P1 P2 k) (D1t P1 P2 η) (D2t k) s Us < 0 := by
      by_contra hc; push Not at hc; have := mul_nonneg hp2.le hc; linarith
    exact lt_of_le_of_lt ((B.m_isLeast hs).2 ⟨Us, b1, rfl⟩) q2
  set s2 := s + 2 * C ^ 2 / k with hs2
  have hs20 : 0 < s2 := by positivity
  have h2 : 0 < Bar.m (Q0t P1 P2 k) (D1t P1 P2 η) (D2t k) HR.p0 s2 := by
    obtain ⟨⟨W, hW, e⟩, -⟩ := B.m_isLeast hs20
    have hW0 : W ≠ 0 := fun h0 => by rw [h0, mem_setOf_eq, map_zero] at hW; exact zero_ne_one hW
    rw [← e, BE_ELv]
    refine ELt_large P1 P2 hP1 hP2 hk hη hs20 ?_ hW0
    have a1 : (2 * C ^ 2 / k) ^ 2 ≤ s2 ^ 2 := by rw [hs2]; gcongr; linarith
    have a2 : (2 * C ^ 2 / k) ^ 2 = 2 * (2 * C ^ 4 / k ^ 2) := by field_simp
    have a3 : 0 < 2 * C ^ 4 / k ^ 2 := by positivity
    linarith
  obtain ⟨γ, g1, -, g3, -⟩ := B.zero_unique hs hs20 h1 h2
  exact ⟨γ, g1, (specT L hP1 hP2 hk hη (by exact hs.trans g1)).2 ⟨γ, hs.trans g1, rfl, g3⟩⟩

/-- all spectral points are real and bounded -/
theorem boundT {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) (h : z ∉ (GtR F V r k η).resolventSet) : ‖z‖ ≤ 2 * C ^ 2 / k := by
  have hC := P1.C_pos
  obtain ⟨s, hs, rfl, h0⟩ := (specT L hP1 hP2 hk hη hz).1 h
  rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
  by_contra hcon
  push Not at hcon
  have hs1 : 0 < 2 * C ^ 2 / k := by positivity
  refine h (exclT L hP1 hP2 hk hη hs1 (fun U hU => ELt_large P1 P2 hP1 hP2 hk hη hs1 ?_ hU) _ (hcon.le))
  have a2 : (2 * C ^ 2 / k) ^ 2 = 2 * (2 * C ^ 4 / k ^ 2) := by field_simp
  have a3 : 0 < 2 * C ^ 4 / k ^ 2 := by positivity
  linarith

/-- stability for `k² > C` -/
theorem stableT {k η : ℝ} (hk : 0 < k) (hη : 0 < η) (hkC : C ≤ k ^ 2) {z : ℂ} (hz : 0 < z.re) : z ∈ (GtR F V r k η).resolventSet := by
  refine exclT L hP1 hP2 hk hη hz (fun U hU => ?_) z le_rfl
  have B := barL P1 P2 hP1 hP2 hk hη
  have hσ : 0 ≤ z.re / η := by positivity
  have hQ : ∀ (P : Prof c C) (u : H1), 0 ≤ Qr P k u := fun P u => by
    have h2 := (abs_le.1 (Vq_abs_le P u)).2
    have h3 : Qr P k u = nk2 k u - Vq P u := rfl
    rw [h3]; unfold nk2; nlinarith [sq_nonneg ‖H1.d u‖, sq_nonneg ‖H1.toL2 u‖]
  have a1 := B.p1 U
  have a2 := B.p2 U
  have e := BE_ELv P1 P2 k η z.re U
  rw [← e]
  have h0 : 0 ≤ (⟪U, Q0t P1 P2 k U⟫).re := by
    rw [inner_Q0t, Qs_self, Qs_self, inner_mulL_self P1.bddV, inner_mulL_self P2.bddV]
    have b1 := wq_nonneg (fun x hx => hP1.V_nonneg x (le_of_lt hx)) (wS P1 (HR.P U))
    have b2 := wq_nonneg (fun x hx => hP2.V_nonneg x (le_of_lt hx)) (wS P2 (HR.M U))
    have b3 := hQ P1 (HS.p (HR.P U))
    have b4 := hQ P2 (HS.p (HR.M U))
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hz2 : 0 < z.re ^ 2 := by positivity
  have c1 := mul_nonneg hz.le a1
  have c2 := mul_nonneg hz2.le a2
  unfold BE
  rcases B.dp U hU with h | h
  · have := mul_pos hz h; linarith
  · have := mul_pos hz2 h; linarith

end

end Tearing
