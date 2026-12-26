import Tearing.Energy
import Tearing.Evol3

/-! # Multiplication operators, `L_N⁻¹`, and the operator `G^c` as unbounded part plus bounded part -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem H1.norm_le_add (u : H1) : ‖u‖ ≤ ‖H1.toL2 u‖ + ‖H1.d u‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [H1.norm_sq]; nlinarith [norm_nonneg (H1.toL2 u), norm_nonneg (H1.d u)]
theorem H1.toL2_le (u : H1) : ‖H1.toL2 u‖ ≤ ‖u‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2; rw [H1.norm_sq u]; nlinarith [sq_nonneg ‖H1.d u‖]
theorem H1.d_le (u : H1) : ‖H1.d u‖ ≤ ‖u‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2; rw [H1.norm_sq u]; nlinarith [sq_nonneg ‖H1.toL2 u‖]

theorem mulH_norm_le {m m' : ℝ → ℝ} (h : C1b m m') {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M') (b : ∀ x > 0, |m x| ≤ M) (b' : ∀ x > 0, |m' x| ≤ M') (u : H1) :
    ‖mulH h u‖ ≤ (2 * M + M') * ‖u‖ := by
  refine (H1.norm_le_add _).trans ?_
  rw [mulH_toL2, mulH_dL2]
  have h1 := mulL_norm_le h.bm hM b (H1.toL2 u)
  have h2 := mulL_norm_le h.bm' hM' b' (H1.toL2 u)
  have h3 := mulL_norm_le h.bm hM b (H1.d u)
  have h4 := H1.toL2_le u; have h5 := H1.d_le u
  calc _ ≤ M * ‖H1.toL2 u‖ + (M' * ‖H1.toL2 u‖ + M * ‖H1.d u‖) := add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3))
    _ ≤ M * ‖u‖ + (M' * ‖u‖ + M * ‖u‖) := by gcongr
    _ = _ := by ring

theorem mulH_add {m m' : ℝ → ℝ} (h : C1b m m') (u v : H1) : mulH h (u + v) = mulH h u + mulH h v :=
  H1.toL2_injective (by rw [mulH_toL2, map_add, map_add, map_add, mulH_toL2, mulH_toL2])
theorem mulH_smul {m m' : ℝ → ℝ} (h : C1b m m') (a : ℂ) (u : H1) : mulH h (a • u) = a • mulH h u :=
  H1.toL2_injective (by rw [mulH_toL2, map_smul, map_smul, map_smul, mulH_toL2])

open Classical in
/-- multiplication by `m` on `H¹` -/
def mH (m m' : ℝ → ℝ) : H1 →L[ℂ] H1 := if h : C1b m m' then
  LinearMap.mkContinuousOfExistsBound { toFun := mulH h, map_add' := mulH_add h, map_smul' := mulH_smul h } (by
    obtain ⟨M, hM⟩ := h.bm.bdd; obtain ⟨M', hM'⟩ := h.bm'.bdd
    exact ⟨_, fun u => mulH_norm_le h ((abs_nonneg _).trans (hM 1 one_pos)) ((abs_nonneg _).trans (hM' 1 one_pos)) hM hM' u⟩) else 0

theorem mH_eq {m m' : ℝ → ℝ} (h : C1b m m') (u : H1) : mH m m' u = mulH h u := by unfold mH; rw [dif_pos h]; rfl

theorem mH_norm {m m' : ℝ → ℝ} (h : C1b m m') {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M') (b : ∀ x > 0, |m x| ≤ M) (b' : ∀ x > 0, |m' x| ≤ M') : ‖mH m m'‖ ≤ 2 * M + M' :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by rw [mH_eq h]; exact mulH_norm_le h hM hM' b b' u

theorem mulL_norm {m : ℝ → ℝ} (h : BddM m) {M : ℝ} (hM : 0 ≤ M) (b : ∀ x > 0, |m x| ≤ M) : ‖mulL m‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM fun u => mulL_norm_le h hM b u

theorem BddM.lin {m n : ℝ → ℝ} (h : BddM m) (h' : BddM n) (a : ℝ) : BddM (fun x => m x + a * n x) := by
  refine ⟨h.meas.add (h'.meas.const_mul a), ?_⟩
  obtain ⟨M, hM⟩ := h.bdd; obtain ⟨M', hM'⟩ := h'.bdd
  refine ⟨M + |a| * M', fun x hx => (abs_add_le _ _).trans ?_⟩
  rw [abs_mul]; exact add_le_add (hM x hx) (mul_le_mul_of_nonneg_left (hM' x hx) (abs_nonneg a))

theorem mulL_lin {m n : ℝ → ℝ} (h : BddM m) (h' : BddM n) (a : ℝ) : mulL (fun x => m x + a * n x) = mulL m + (a : ℂ) • mulL n := by
  ext1 g; apply Lp.ext
  filter_upwards [mulL_ae (h.lin h' a) g, mulL_ae h g, mulL_ae h' g, Lp.coeFn_add (mulL m g) ((a:ℂ) • mulL n g), Lp.coeFn_smul (a:ℂ) (mulL n g)] with x e1 e2 e3 e4 e5
  rw [add_apply, smul_apply, e1, e4, Pi.add_apply, e5, Pi.smul_apply, e2, e3, smul_eq_mul]; push_cast; ring

theorem C1b.lin {m m' n n' : ℝ → ℝ} (h : C1b m m') (h' : C1b n n') (a : ℝ) : C1b (fun x => m x + a * n x) (fun x => m' x + a * n' x) :=
  ⟨h.bm.lin h'.bm a, h.bm'.lin h'.bm' a, h.cont.add (continuous_const.mul h'.cont), h.cont'.add (continuous_const.mul h'.cont'),
    fun x hx => (h.der x hx).add ((h'.der x hx).const_mul a)⟩

theorem mH_lin {m m' n n' : ℝ → ℝ} (h : C1b m m') (h' : C1b n n') (a : ℝ) : mH (fun x => m x + a * n x) (fun x => m' x + a * n' x) = mH m m' + (a : ℂ) • mH n n' := by
  ext1 u; apply H1.toL2_injective
  rw [add_apply, smul_apply, mH_eq (h.lin h' a), mH_eq h, mH_eq h', map_add, map_smul, mulH_toL2, mulH_toL2, mulH_toL2, mulL_lin h.bm h'.bm]; rfl

/-! ### `L_N⁻¹` -/

/-- `L_N⁻¹ : H¹ → H¹`, solution operator of `-u'' + k²u = g`, `u'(0) = 0` -/
def LN (k : ℝ) : H1 →L[ℂ] H1 := (ContinuousLinearMap.inverse (LapOp k)).comp ((H1.toL2).adjoint.comp H1.toL2)

theorem LapOp_inverse {k : ℝ} (hk : 0 < k) (y : H1) : LapOp k (ContinuousLinearMap.inverse (LapOp k) y) = y := by
  let e : H1 ≃L[ℂ] H1 := ContinuousLinearEquiv.ofBijective (LapOp k)
    (LinearMap.ker_eq_bot.2 (LapOp_bij hk).1) (LinearMap.range_eq_top.2 (LapOp_bij hk).2)
  have h : ((e : H1 →L[ℂ] H1)) = LapOp k := by ext x; rfl
  rw [← h, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply y

theorem ipk_LN {k : ℝ} (hk : 0 < k) (g v : H1) : ipk k (LN k g) v = ⟪H1.toL2 v, H1.toL2 g⟫ := by
  rw [← inner_LapOp]
  simp only [LN, ContinuousLinearMap.comp_apply]
  rw [LapOp_inverse hk]; exact ContinuousLinearMap.adjoint_inner_right _ _ _

theorem LN_eq {k : ℝ} (hk : 0 < k) (g v : H1) : ⟪v, LN k g⟫ = ⟪H1.toL2 v, H1.toL2 g⟫ + (1 - (k:ℂ) ^ 2) * ⟪H1.toL2 v, H1.toL2 (LN k g)⟫ := by
  have h1 := ipk_LN hk g v
  have h2 := inner_LapOp 1 (LN k g) v
  have h3 : ⟪v, LN k g⟫ = ⟪H1.d v, H1.d (LN k g)⟫ + ⟪H1.toL2 v, H1.toL2 (LN k g)⟫ := by
    have : ⟪v, LN k g⟫ = ⟪H1.toL2 v, H1.toL2 (LN k g)⟫ + ⟪H1.d v, H1.d (LN k g)⟫ := by
      change inner ℂ (v : WithLp 2 (L2 × L2)) (LN k g : WithLp 2 (L2 × L2)) = _
      rw [WithLp.prod_inner_apply]; rfl
    rw [this, add_comm]
  unfold ipk at h1; rw [h3]; linear_combination h1

theorem LN_symm2 {k : ℝ} (hk : 0 < k) (u v : H1) : ⟪H1.toL2 (LN k u), H1.toL2 v⟫ = ⟪H1.toL2 u, H1.toL2 (LN k v)⟫ := by
  have h1 := ipk_LN hk v (LN k u)
  have h2 := ipk_LN hk u (LN k v)
  rw [← h1, ← inner_conj_symm (H1.toL2 u), ← h2]
  unfold ipk; simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, inner_conj_symm]

theorem LN_pos {k : ℝ} (hk : 0 < k) : (LN k).IsPositive := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · change ⟪LN k u, v⟫ = ⟪u, LN k v⟫
    rw [LN_eq hk v u, ← inner_conj_symm, LN_eq hk u v]
    simp only [map_add, map_mul, map_sub, map_one, map_pow, Complex.conj_ofReal, inner_conj_symm]
    rw [LN_symm2 hk]
  · change 0 ≤ (⟪LN k u, u⟫).re
    rw [← inner_conj_symm, Complex.conj_re, LN_eq hk u u]
    set y := LN k u with hy
    -- `k²‖y‖² ≤ Re⟨y,u⟩`
    have h1 := ipk_LN hk u y
    rw [← hy, ipk_self] at h1
    have h2 : (⟪H1.toL2 u, H1.toL2 y⟫).re = nk2 k y := by rw [← inner_conj_symm, Complex.conj_re, ← h1, Complex.ofReal_re]
    have h2' : (⟪H1.toL2 u, H1.toL2 y⟫).im = 0 := by rw [← inner_conj_symm, Complex.conj_im, ← h1, Complex.ofReal_im, neg_zero]
    have h3 : nk2 k y ≤ ‖H1.toL2 u‖ * ‖H1.toL2 y‖ := by rw [← h2]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h4 : k ^ 2 * ‖H1.toL2 y‖ ^ 2 ≤ nk2 k y := by unfold nk2; nlinarith [sq_nonneg ‖H1.d y‖]
    have h5 : k ^ 2 * nk2 k y ≤ ‖H1.toL2 u‖ ^ 2 := by
      have a1 : k ^ 2 * ‖H1.toL2 y‖ ≤ ‖H1.toL2 u‖ := by
        by_contra hcon; push Not at hcon
        have hp : 0 < ‖H1.toL2 y‖ := by
          rcases (norm_nonneg (H1.toL2 y)).eq_or_lt with h | h
          · rw [← h, mul_zero] at hcon; exact absurd (norm_nonneg _) (not_le.2 hcon)
          · exact h
        nlinarith
      nlinarith [norm_nonneg (H1.toL2 u), mul_le_mul_of_nonneg_left h3 (sq_nonneg k)]
    have h6 : (⟪H1.toL2 u, H1.toL2 u⟫).re = ‖H1.toL2 u‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    have h7 : ((1 - (k:ℂ) ^ 2) * ⟪H1.toL2 u, H1.toL2 y⟫).re = (1 - k ^ 2) * nk2 k y := by
      rw [show (1 - (k:ℂ) ^ 2) = ((1 - k ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, h2]
    rw [Complex.add_re, h6, h7]
    nlinarith [nk2_nonneg k y]

theorem LN_inj {k : ℝ} (hk : 0 < k) : Function.Injective (LN k) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have h1 := ipk_LN hk u u
  rw [hu] at h1
  have h2 : ipk k 0 u = 0 := by simp [ipk]
  rw [h2] at h1
  exact H1.toL2_injective (by rw [map_zero]; exact inner_self_eq_zero.1 h1.symm)

/-- `y = L_N⁻¹ w` is a strong solution -/
theorem LN_strong {k : ℝ} (hk : 0 < k) (w : H1) : ∃ y1 y2 : H1, H1.toL2 y1 = H1.d (LN k w) ∧ H1.toL2 y2 = H1.d y1 ∧ H1.f y1 0 = 0 ∧ w = (k:ℂ) ^ 2 • LN k w - y2 := by
  set y := LN k w with hy
  have hw : ∀ v : H1, ⟪H1.d v, H1.d y⟫ = ⟪H1.toL2 v, H1.toL2 (w - (k:ℂ) ^ 2 • y)⟫ := fun v => by
    have := ipk_LN hk w v
    unfold ipk at this; rw [map_sub, map_smul, inner_sub_right, inner_smul_right]; linear_combination this
  obtain ⟨y1, r1, r2⟩ := regularity (u := y) (g := H1.toL2 (w - (k:ℂ) ^ 2 • y)) fun v => hw v
  refine ⟨y1, (k:ℂ) ^ 2 • y - w, r1, ?_, regularity_neumann r1 fun v => by rw [r2, neg_neg]; exact hw v, by abel⟩
  rw [r2, ← map_neg, neg_sub]

/-! ### the bounded part of the operator -/

/-- `φ ↦ k F φ` -/
def AO (k : ℝ) (m m' : ℝ → ℝ) : H10 →L[ℂ] H1 := (k:ℂ) • (mH m m').comp H10.subtypeL
/-- `ψ ↦ -k L_D⁻¹ ((F'ψ - Fψ')' + k² F ψ)` -/
def BO (k : ℝ) (m m' : ℝ → ℝ) : H1 →L[ℂ] H10 :=
  -(k:ℂ) • ((LDdx k).comp ((mulL m').comp H1.toL2 - (mulL m).comp H1.d) + (k:ℂ) ^ 2 • (LDinv k).comp ((mulL m).comp H1.toL2))

theorem ipk_BO {k : ℝ} (hk : 0 < k) (m m' : ℝ → ℝ) (y : H1) (v : H10) :
    ipk k (BO k m m' y : H1) v = (k:ℂ) * ⟪H1.d (v:H1), mulL m' (H1.toL2 y) - mulL m (H1.d y)⟫ - (k:ℂ) ^ 3 * ⟪H1.toL2 (v:H1), mulL m (H1.toL2 y)⟫ := by
  have e : (BO k m m' y : H1) = -(k:ℂ) • ((LDdx k (mulL m' (H1.toL2 y) - mulL m (H1.d y)) : H1) + (k:ℂ) ^ 2 • (LDinv k (mulL m (H1.toL2 y)) : H1)) := by
    simp only [BO, smul_apply, add_apply, ContinuousLinearMap.comp_apply, sub_apply, Submodule.coe_smul, Submodule.coe_add]
  have h1 := ipk_LDdx hk (mulL m' (H1.toL2 y) - mulL m (H1.d y)) v
  have h2 := ipk_LDinv hk (mulL m (H1.toL2 y)) v
  rw [e]
  have h3 : ∀ (a b : H1), ipk k (-(k:ℂ) • (a + (k:ℂ) ^ 2 • b)) v = -(k:ℂ) * (ipk k a v + (k:ℂ) ^ 2 * ipk k b v) := fun a b => by
    simp only [ipk, map_smul, map_add, inner_smul_right, inner_add_right]; ring
  rw [h3, h1, h2]; ring

variable {c C : ℝ}

theorem BO_eq (P : Prof c C) {k : ℝ} (hk : 0 < k) {ψ ψ1 : H1} (h1 : H1.toL2 ψ1 = H1.d ψ) :
    BO k P.F P.F1 ψ = -(k:ℂ) • LDinv k (mulL P.F ((k:ℂ) ^ 2 • H1.toL2 ψ - H1.d ψ1 - mulL P.V (H1.toL2 ψ))) := by
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have key : (-(1 / k) : ℂ) • BO k P.F P.F1 ψ = LDinv k (mulL P.F ((k:ℂ) ^ 2 • H1.toL2 ψ - H1.d ψ1 - mulL P.V (H1.toL2 ψ))) := by
    refine LDinv_unique hk fun v => ?_
    have e1 : ipk k (((-(1 / k) : ℂ) • BO k P.F P.F1 ψ : H10) : H1) v = -(1 / k) * ipk k (BO k P.F P.F1 ψ : H1) v := by
      simp only [ipk, Submodule.coe_smul, map_smul, inner_smul_right]; ring
    rw [e1, ipk_BO hk]
    have hv : H1.f (v:H1) 0 = 0 := v.2
    have a1 := H1.ibp_inner (mulH P.C1F ψ1) (v:H1)
    have a2 := H1.ibp_inner (mulH P.C1F1 ψ) (v:H1)
    rw [hv, map_zero, zero_mul, neg_zero, mulH_toL2, mulH_dL2, h1] at a1
    rw [hv, map_zero, zero_mul, neg_zero, mulH_toL2, mulH_dL2] at a2
    have a3 : mulL (fun x => -(P.V x * P.F x)) (H1.toL2 ψ) = -mulL P.F (mulL P.V (H1.toL2 ψ)) := by
      apply Lp.ext
      filter_upwards [mulL_ae P.C1F1.bm' (H1.toL2 ψ), mulL_ae P.bddF (mulL P.V (H1.toL2 ψ)),
        mulL_ae P.bddV (H1.toL2 ψ), Lp.coeFn_neg (mulL P.F (mulL P.V (H1.toL2 ψ)))] with x a b c d
      rw [a, d, Pi.neg_apply, b, c]; push_cast; ring
    rw [a3] at a2
    simp only [map_sub, map_smul, inner_add_right, inner_sub_right, inner_smul_right, inner_neg_right] at a1 a2 ⊢
    have ek : -(1 / (k:ℂ)) * k = -1 := by field_simp
    have ek3 : -(1 / (k:ℂ)) * k ^ 3 = -k ^ 2 := by field_simp
    linear_combination (⟪H1.d (v:H1), mulL P.F1 (H1.toL2 ψ)⟫ - ⟪H1.d (v:H1), mulL P.F (H1.d ψ)⟫) * ek - ⟪H1.toL2 (v:H1), mulL P.F (H1.toL2 ψ)⟫ * ek3 + a1 - a2
  rw [← key, smul_smul]
  have : -(k:ℂ) * -(1 / k) = 1 := by field_simp
  rw [this, one_smul]

/-- the graph of `G^c` through `L_N⁻¹` and the bounded operators -/
theorem GcG_mem (P : Prof c C) {k η : ℝ} (hk : 0 < k) (w : H1) (φ : H10) :
    ((LN k w, φ), (-((η:ℂ) • w) + AO k P.F P.F1 φ, BO k P.F P.F1 (LN k w))) ∈ GcG P.F P.V k η := by
  obtain ⟨y1, y2, h1, h2, h3, h4⟩ := LN_strong hk w
  refine ⟨y1, y2, h1, h2, h3, ?_, ?_⟩
  · simp only
    have e : H1.toL2 w = (k:ℂ) ^ 2 • H1.toL2 (LN k w) - H1.toL2 y2 := by conv_lhs => rw [h4, map_sub, map_smul]
    rw [← e]
    simp only [AO, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_neg, map_smul]
    rw [mH_eq P.C1F, mulH_toL2, neg_smul]; rfl
  · simp only; rw [h2]; exact BO_eq P hk h1

end

end Tearing
