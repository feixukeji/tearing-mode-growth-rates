import Tearing.WL1

/-! # The linearised operators on the whole line -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- bounded measurable functions on the line -/
structure BddR (m : ℝ → ℝ) : Prop where
  meas : AEStronglyMeasurable m (volume : Measure ℝ)
  bdd : ∃ K, ∀ x, |m x| ≤ K

theorem memLp_mulR {m : ℝ → ℝ} (hm : BddR m) (g : LLn) : MemLp (fun x => (m x : ℂ) * g x) 2 (volume : Measure ℝ) := by
  obtain ⟨K, hK⟩ := hm.bdd
  refine MemLp.of_le_mul (c := K) (LLn.memLp g)
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm.meas).mul (LLn.memLp g).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)

open Classical in
/-- multiplication by `m` on `L²(ℝ)` (zero if `m` is not bounded and measurable) -/
def mulR (m : ℝ → ℝ) : LLn →L[ℂ] LLn :=
  if hm : BddR m then
    LinearMap.mkContinuous
      { toFun := fun g => (memLp_mulR hm g).toLp _
        map_add' := fun g h => by
          apply Lp.ext
          filter_upwards [(memLp_mulR hm (g + h)).coeFn_toLp,
            Lp.coeFn_add ((memLp_mulR hm g).toLp _) ((memLp_mulR hm h).toLp _),
            (memLp_mulR hm g).coeFn_toLp, (memLp_mulR hm h).coeFn_toLp,
            Lp.coeFn_add g h] with x a b c d e
          rw [a, b, Pi.add_apply, c, d, e, Pi.add_apply]; ring
        map_smul' := fun a g => by
          apply Lp.ext
          filter_upwards [(memLp_mulR hm (a • g)).coeFn_toLp,
            Lp.coeFn_smul a ((memLp_mulR hm g).toLp _),
            (memLp_mulR hm g).coeFn_toLp,
            Lp.coeFn_smul a g] with x h1 h2 h3 h4
          rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul]; ring }
      (|hm.bdd.choose|) (fun g => by
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        filter_upwards [(memLp_mulR hm g).coeFn_toLp] with x hx
        change ‖((memLp_mulR hm g).toLp _ : LLn) x‖ ≤ _
        rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hm.bdd.choose_spec x).trans (le_abs_self _)) (norm_nonneg _))
  else 0

theorem mulR_ae {m : ℝ → ℝ} (hm : BddR m) (g : LLn) : (mulR m g : ℝ → ℂ) =ᵐ[volume] fun x => (m x : ℂ) * g x := by
  unfold mulR; rw [dif_pos hm]
  exact (memLp_mulR hm g).coeFn_toLp

theorem resP_mulR {m m1 : ℝ → ℝ} (hm : BddR m) (hm1 : BddM m1) (h : ∀ x > 0, m x = m1 x) (g : LLn) :
    resP (mulR m g) = mulL m1 (resP g) := by
  apply Lp.ext
  filter_upwards [resP_ae (mulR m g), ae_restrict_of_ae (mulR_ae hm g), mulL_ae hm1 (resP g), resP_ae g, ae_μp_pos] with x a b c d hx
  rw [a, b, c, d, h x hx]
theorem resM_mulR {m m1 : ℝ → ℝ} (hm : BddR m) (hm1 : BddM m1) (h : ∀ x > 0, m (-x) = m1 x) (g : LLn) :
    resM (mulR m g) = mulL m1 (resM g) := by
  apply Lp.ext
  filter_upwards [resM_ae (mulR m g), ae_restrict_of_ae (ae_neg (mulR_ae hm g)), mulL_ae hm1 (resM g), resM_ae g, ae_μp_pos] with x a b c d hx
  rw [a, b, c, d, h x hx]

theorem mulR_symm {m : ℝ → ℝ} (hm : BddR m) (f g : LLn) : ⟪mulR m f, g⟫ = ⟪f, mulR m g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulR_ae hm f, mulR_ae hm g] with x a b
  rw [a, b]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

/-! ### Forms on `H¹(ℝ)` -/

/-- `⟨u,v⟩_k = ∫_ℝ (u' v̄' + k² u v̄)` -/
def ipR (k : ℝ) (u v : H1R) : ℂ := ⟪H1R.d v, H1R.d u⟫ + (k:ℂ) ^ 2 * ⟪H1R.toL v, H1R.toL u⟫

theorem ipR_eq (k : ℝ) (u v : H1R) : ipR k u v = ipk k (H1R.RP u) (H1R.RP v) + ipk k (H1R.RM u) (H1R.RM v) := by
  unfold ipR ipk
  rw [LLn.inner_eq, LLn.inner_eq]
  simp only [H1R.toL2_RP, H1R.d_RP, H1R.toL2_RM, H1R.d_RM, inner_neg_neg]; ring

theorem ipR_smul_left (k : ℝ) (a : ℂ) (u v : H1R) : ipR k (a • u) v = a * ipR k u v := by
  simp only [ipR, map_smul, inner_smul_right]; ring
theorem ipR_sub_left (k : ℝ) (u u' v : H1R) : ipR k (u - u') v = ipR k u v - ipR k u' v := by
  simp only [ipR, map_sub, inner_sub_right]; ring

/-- the operator on `H¹(ℝ)` representing `⟨·,·⟩_k` -/
def LapR (k : ℝ) : H1R →L[ℂ] H1R :=
  (H1R.d).adjoint.comp H1R.d + ((k:ℂ) ^ 2) • (H1R.toL).adjoint.comp H1R.toL

theorem inner_LapR (k : ℝ) (u v : H1R) : ⟪v, LapR k u⟫ = ipR k u v := by
  simp only [LapR, add_apply, ContinuousLinearMap.comp_apply, smul_apply, inner_add_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, ipR]

theorem LapR_bij {k : ℝ} (hk : 0 < k) : Function.Bijective (LapR k) := by
  apply bijective_of_coercive _ (c := min 1 (k ^ 2)) (lt_min one_pos (by positivity))
  intro v
  rw [inner_LapR, ipR_eq, ipk_self, ipk_self, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (nk2_nonneg _ _) (nk2_nonneg _ _)), H1R.norm_sides, mul_add]
  exact add_le_add (nk2_ge _) (nk2_ge _)

/-- `L^{-1} : L²(ℝ) → H¹(ℝ)`, the solution operator of `-u'' + k² u = g` on the line. -/
def LRinv (k : ℝ) : LLn →L[ℂ] H1R := (ContinuousLinearMap.inverse (LapR k)).comp (H1R.toL).adjoint

theorem LapR_inverse {k : ℝ} (hk : 0 < k) (y : H1R) : LapR k (ContinuousLinearMap.inverse (LapR k) y) = y := by
  let e : H1R ≃L[ℂ] H1R := ContinuousLinearEquiv.ofBijective (LapR k)
    (LinearMap.ker_eq_bot.2 (LapR_bij hk).1) (LinearMap.range_eq_top.2 (LapR_bij hk).2)
  have h : ((e : H1R →L[ℂ] H1R)) = LapR k := by ext x; rfl
  rw [← h, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply y

theorem ipR_LRinv {k : ℝ} (hk : 0 < k) (g : LLn) (v : H1R) : ipR k (LRinv k g) v = ⟪H1R.toL v, g⟫ := by
  rw [← inner_LapR]
  simp only [LRinv, ContinuousLinearMap.comp_apply]
  rw [LapR_inverse hk, ContinuousLinearMap.adjoint_inner_right]

theorem LRinv_unique {k : ℝ} (hk : 0 < k) {g : LLn} {u : H1R} (h : ∀ v : H1R, ipR k u v = ⟪H1R.toL v, g⟫) : u = LRinv k g := by
  apply (LapR_bij hk).1
  apply ext_inner_left ℂ
  intro v
  rw [inner_LapR, inner_LapR, h, ipR_LRinv hk]

/-! ### The operators -/

/-- State space `H¹(ℝ) × H¹(ℝ)` of the pairs `(ψ, φ)`. -/
abbrev XcR := H1R × H1R

/-- Graph of the linearised operator with constant resistivity on the whole line:
`G(ψ,φ) = (-η L ψ + k F φ, -k L^{-1} F M ψ)` on `H³(ℝ) × H¹(ℝ)`, `L = -∂² + k²`, `M = L - V`.
Here `ψ1 = ψ'`, `ψ2 = ψ''`. -/
def GcGR (F V : ℝ → ℝ) (k η : ℝ) : Submodule ℂ (XcR × XcR) where
  carrier := {p | ∃ ψ1 ψ2 : H1R, H1R.toL ψ1 = H1R.d p.1.1 ∧ H1R.toL ψ2 = H1R.d ψ1 ∧
    H1R.toL p.2.1 = -(η:ℂ) • ((k:ℂ) ^ 2 • H1R.toL p.1.1 - H1R.toL ψ2) +
      (k:ℂ) • mulR F (H1R.toL p.1.2) ∧
    p.2.2 = -(k:ℂ) • LRinv k (mulR F ((k:ℂ) ^ 2 • H1R.toL p.1.1 - H1R.toL ψ2 -
      mulR V (H1R.toL p.1.1)))}
  zero_mem' := ⟨0, 0, by simp, by simp, by simp, by simp⟩
  add_mem' := by
    rintro p q ⟨a1, a2, h1, h2, h4, h5⟩ ⟨b1, b2, g1, g2, g4, g5⟩
    refine ⟨a1 + b1, a2 + b2, ?_, ?_, ?_, ?_⟩
    · simp only [map_add, h1, g1, Prod.fst_add]
    · simp only [map_add, h2, g2]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, h4, g4]
      simp only [smul_sub, smul_add]; abel
    · simp only [Prod.fst_add, Prod.snd_add, map_add, h5, g5, map_sub, smul_sub, smul_add, map_smul]
      abel
  smul_mem' := by
    rintro a p ⟨a1, a2, h1, h2, h4, h5⟩
    refine ⟨a • a1, a • a2, ?_, ?_, ?_, ?_⟩
    · simp only [map_smul, h1, Prod.smul_fst]
    · simp only [map_smul, h2]
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, h4]
      simp only [smul_sub, smul_add, smul_smul]; ring_nf
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, h5, map_sub, smul_sub, smul_smul]
      ring_nf

theorem GcGR_single (F V : ℝ → ℝ) (k η : ℝ) : ∀ x ∈ GcGR F V k η, x.1 = 0 → x.2 = 0 := by
  rintro ⟨⟨ψ, φ⟩, ⟨a, b⟩⟩ ⟨ψ1, ψ2, h1, h2, h4, h5⟩ h0
  simp only [Prod.mk_eq_zero] at h0
  obtain ⟨rfl, rfl⟩ := h0
  have e1 : ψ1 = 0 := H1R.toL_injective (by rw [h1]; simp)
  have e2 : ψ2 = 0 := H1R.toL_injective (by rw [h2, e1]; simp)
  subst e1 e2
  have e3 : a = 0 := H1R.toL_injective (h4.trans (by simp))
  have e4 : b = 0 := h5.trans (by simp)
  rw [e3, e4]; rfl

/-- The linearised operator `G^c` on the whole line. -/
def GcR (F V : ℝ → ℝ) (k η : ℝ) : XcR →ₗ.[ℂ] XcR := (GcGR F V k η).toLinearPMap

/-- State space of the triples `(ψ, ξ, φ)`. -/
abbrev XtR := H1R × H1R × H1R

/-- Graph of the linearised operator with transported resistivity on the whole line,
`G(ψ,ξ,φ) = (k F φ - (η/r)(L ψ - V F ξ), k φ, -k L^{-1} F M ψ)`, on the domain where `ψ ∈ H²(ℝ)` and
`r^{-1}(L ψ - V F ξ) ∈ H¹(ℝ)`. -/
def GtGR (F V r : ℝ → ℝ) (k η : ℝ) : Submodule ℂ (XtR × XtR) where
  carrier := {p | ∃ ψ1 : H1R, H1R.toL ψ1 = H1R.d p.1.1 ∧
    mulR r (H1R.toL p.2.1) = mulR r ((k:ℂ) • mulR F (H1R.toL p.1.2.2)) -
      (η:ℂ) • ((k:ℂ) ^ 2 • H1R.toL p.1.1 - H1R.d ψ1 - mulR V (mulR F (H1R.toL p.1.2.1))) ∧
    p.2.2.1 = (k:ℂ) • p.1.2.2 ∧
    p.2.2.2 = -(k:ℂ) • LRinv k (mulR F ((k:ℂ) ^ 2 • H1R.toL p.1.1 - H1R.d ψ1 -
      mulR V (H1R.toL p.1.1)))}
  zero_mem' := ⟨0, by simp, by simp, by simp, by simp⟩
  add_mem' := by
    rintro p q ⟨a1, h1, h3, h4, h5⟩ ⟨b1, g1, g3, g4, g5⟩
    refine ⟨a1 + b1, ?_, ?_, ?_, ?_⟩
    · simp only [map_add, h1, g1, Prod.fst_add]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, h3, g3]
      simp only [map_add, smul_add, smul_sub]; abel
    · simp only [Prod.fst_add, Prod.snd_add, h4, g4, smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, h5, g5]
      simp only [map_add, map_sub, map_smul, smul_add, smul_sub]; abel
  smul_mem' := by
    rintro a p ⟨a1, h1, h3, h4, h5⟩
    refine ⟨a • a1, ?_, ?_, ?_, ?_⟩
    · simp only [map_smul, h1, Prod.smul_fst]
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, h3]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, h4]; module
    · simp only [Prod.smul_fst, Prod.smul_snd, h5]
      simp only [map_sub, map_smul]; module

/-- The linearised operator `G^t` on the whole line. -/
def GtR (F V r : ℝ → ℝ) (k η : ℝ) : XtR →ₗ.[ℂ] XtR := (GtGR F V r k η).toLinearPMap

/-! ### Profiles on the line -/

/-- `F` on the line is given by two half-line profiles: `F(x) = F₊(x)`, `F(-x) = -F₋(x)` for `x > 0`, and
`V`, `r` accordingly; `F₊'(0) = F₋'(0)`. -/
structure LP {c C : ℝ} (F V r : ℝ → ℝ) (P1 P2 : Prof c C) : Prop where
  bF : BddR F
  bV : BddR V
  br : BddR r
  F1 : ∀ x > 0, F x = P1.F x
  F2 : ∀ x > 0, F (-x) = -P2.F x
  V1 : ∀ x > 0, V x = P1.V x
  V2 : ∀ x > 0, V (-x) = P2.V x
  r1 : ∀ x > 0, r x = P1.r x
  r2 : ∀ x > 0, r (-x) = P2.r x
  hb : P1.b = P2.b

variable {c C : ℝ} {F V r : ℝ → ℝ} {P1 P2 : Prof c C} (L : LP F V r P1 P2)
include L

theorem LP.resP_F (g : LLn) : resP (mulR F g) = mulL P1.F (resP g) := resP_mulR L.bF P1.bddF L.F1 g
theorem LP.resM_F (g : LLn) : resM (mulR F g) = -mulL P2.F (resM g) := by
  have h : BddM (fun x => -P2.F x) := ⟨P2.bddF.meas.neg, by obtain ⟨K, hK⟩ := P2.bddF.bdd; exact ⟨K, fun x hx => by rw [abs_neg]; exact hK x hx⟩⟩
  rw [resM_mulR L.bF h L.F2 g]
  apply Lp.ext
  filter_upwards [mulL_ae h (resM g), Lp.coeFn_neg (mulL P2.F (resM g)), mulL_ae P2.bddF (resM g)] with x a b c
  rw [a, b, Pi.neg_apply, c]; push_cast; ring
theorem LP.resP_V (g : LLn) : resP (mulR V g) = mulL P1.V (resP g) := resP_mulR L.bV P1.bddV L.V1 g
theorem LP.resM_V (g : LLn) : resM (mulR V g) = mulL P2.V (resM g) := resM_mulR L.bV P2.bddV L.V2 g
theorem LP.resP_r (g : LLn) : resP (mulR r g) = mulL P1.r (resP g) := resP_mulR L.br P1.bddr L.r1 g
theorem LP.resM_r (g : LLn) : resM (mulR r g) = mulL P2.r (resM g) := resM_mulR L.br P2.bddr L.r2 g

/-- products `F ξ` stay in `H¹(ℝ)` -/
theorem LP.mulF (ξ : H1R) : ∃ u : H1R, H1R.toL u = mulR F (H1R.toL ξ) := by
  obtain ⟨u, u1, u2⟩ := H1R.glue (mulH P1.C1F (H1R.RP ξ)) (-mulH P2.C1F (H1R.RM ξ)) (by
    rw [H1.f_neg_apply, mulH_f _ _ le_rfl, mulH_f _ _ le_rfl, P1.F0, P2.F0]; simp)
  refine ⟨u, LLn.ext2 ?_ ?_⟩
  · rw [← H1R.toL2_RP, u1, mulH_toL2, L.resP_F]; rfl
  · rw [← H1R.toL2_RM, u2, map_neg, mulH_toL2, L.resM_F]; rfl

omit L

theorem GtGR_single (hr : ∀ g : LLn, mulR r g = 0 → g = 0) (k η : ℝ) :
    ∀ x ∈ GtGR F V r k η, x.1 = 0 → x.2 = 0 := by
  rintro ⟨⟨ψ, ξ, φ⟩, ⟨a, b, d⟩⟩ ⟨ψ1, h1, h3, h4, h5⟩ h0
  simp only [Prod.mk_eq_zero] at h0
  obtain ⟨rfl, rfl, rfl⟩ := h0
  have e1 : ψ1 = 0 := H1R.toL_injective (by rw [h1]; simp)
  subst e1
  have e3 : a = 0 := H1R.toL_injective ((hr _ (h3.trans (by simp))).trans (map_zero _).symm)
  have e4 : b = 0 := h4.trans (by simp)
  have e5 : d = 0 := h5.trans (by simp)
  rw [e3, e4, e5]; rfl

/-! ### Weak forms -/

/-- `w = ψ - F ξ` -/
def wR (F : ℝ → ℝ) (ψ ξ : H1R) : LLn := H1R.toL ψ - mulR F (H1R.toL ξ)

/-- `Q(ψ,χ) = ⟨ψ,χ⟩_k - ∫ V ψ χ̄` -/
def QsR (V : ℝ → ℝ) (k : ℝ) (ψ χ : H1R) : ℂ := ipR k ψ χ - ⟪H1R.toL χ, mulR V (H1R.toL ψ)⟫

/-- strong form of `M ψ = -G` -/
def StrongR (V : ℝ → ℝ) (k : ℝ) (ψ : H1R) (G : LLn) (ψ1 : H1R) : Prop :=
  H1R.toL ψ1 = H1R.d ψ ∧ (k:ℂ) ^ 2 • H1R.toL ψ - H1R.d ψ1 - mulR V (H1R.toL ψ) = -G

/-- Weak form of a general system `M ψ = -G`, `L X = F G`. -/
theorem weak_iffR (hF : BddR F) {k : ℝ} (hk : 0 < k) (ψ X : H1R) (G : LLn) :
    (∀ χ ζ : H1R, QsR V k ψ χ + ⟪wR F χ ζ, G⟫ + ipR k X ζ = 0) ↔
      (∃ ψ1, StrongR V k ψ G ψ1) ∧ X = LRinv k (mulR F G) := by
  constructor
  · intro h
    have w1 : ∀ χ : H1R, ⟪H1R.d χ, H1R.d ψ⟫ =
        ⟪H1R.toL χ, mulR V (H1R.toL ψ) - (k:ℂ) ^ 2 • H1R.toL ψ - G⟫ := by
      intro χ
      have := h χ 0
      simp only [QsR, ipR, wR, map_zero, sub_zero, inner_zero_left, mul_zero, add_zero] at this
      simp only [inner_sub_right, inner_smul_right]
      linear_combination this
    obtain ⟨ψ1, r1, r2⟩ := H1R.regularity (u := ψ) w1
    refine ⟨⟨ψ1, r1, ?_⟩, ?_⟩
    · rw [r2]; abel
    · apply LRinv_unique hk
      intro ζ
      have := h 0 ζ
      have e0 : QsR V k ψ 0 = 0 := by simp [QsR, ipR]
      rw [e0] at this
      simp only [wR, map_zero, zero_sub, inner_neg_left] at this
      rw [mulR_symm hF] at this
      linear_combination this
  · rintro ⟨⟨ψ1, h1, hM⟩, rfl⟩ χ ζ
    have i1 := H1R.ibp_inner ψ1 χ
    rw [h1] at i1
    have i2 : ⟪H1R.toL χ, (k:ℂ) ^ 2 • H1R.toL ψ - H1R.d ψ1 - mulR V (H1R.toL ψ)⟫ =
        -⟪H1R.toL χ, G⟫ := by rw [hM, inner_neg_right]
    simp only [inner_sub_right, inner_smul_right] at i2
    rw [ipR_LRinv hk]
    simp only [QsR, ipR, wR, inner_sub_left]
    rw [mulR_symm hF]
    linear_combination i1 + i2

/-- the pencil of `G^t` -/
def PtR (F V r : ℝ → ℝ) (k η : ℝ) (z : ℂ) (ψ ξ χ ζ : H1R) : ℂ :=
  QsR V k ψ χ + ⟪wR F χ ζ, (z / η) • mulR r (wR F ψ ξ) + mulR V (wR F ψ ξ)⟫ + z ^ 2 / k ^ 2 * ipR k ξ ζ
/-- the pencil of `G^c` -/
def PcR (F V : ℝ → ℝ) (k η : ℝ) (z : ℂ) (ψ ξ χ ζ : H1R) : ℂ :=
  QsR V k ψ χ + ⟪wR F χ ζ, (z / η) • wR F ψ ξ + mulR V (H1R.toL ψ)⟫ + z ^ 2 / k ^ 2 * ipR k ξ ζ

theorem Gt_weakR (hF : BddR F) (hr : ∀ g : LLn, mulR r g = 0 → g = 0) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : z ≠ 0)
    (ψ ξ φ f1 f2 f3 : H1R) :
    ((ψ, ξ, φ), z • (ψ, ξ, φ) - (f1, f2, f3)) ∈ GtGR F V r k η ↔
      φ = (1 / k : ℂ) • (z • ξ - f2) ∧ ∀ χ ζ : H1R, PtR F V r k η z ψ ξ χ ζ =
        ⟪wR F χ ζ, (1 / η : ℂ) • mulR r (H1R.toL f1 - mulR F (H1R.toL f2))⟫ +
        1 / k ^ 2 * ipR k (z • f2 + (k:ℂ) • f3) ζ := by
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  set s1 : LLn := (1 / η : ℂ) • mulR r (H1R.toL f1 - mulR F (H1R.toL f2)) with hs1
  set G : LLn := (z / η) • mulR r (wR F ψ ξ) + mulR V (wR F ψ ξ) - s1 with hG
  set X : H1R := (1 / k ^ 2 : ℂ) • (z ^ 2 • ξ - (z • f2 + (k:ℂ) • f3)) with hX
  have e1 : (∀ χ ζ : H1R, PtR F V r k η z ψ ξ χ ζ = ⟪wR F χ ζ, s1⟫ +
      1 / k ^ 2 * ipR k (z • f2 + (k:ℂ) • f3) ζ) ↔
      ∀ χ ζ : H1R, QsR V k ψ χ + ⟪wR F χ ζ, G⟫ + ipR k X ζ = 0 := by
    refine forall₂_congr fun χ ζ => ?_
    have : ipR k X ζ = z ^ 2 / k ^ 2 * ipR k ξ ζ -
        1 / k ^ 2 * ipR k (z • f2 + (k:ℂ) • f3) ζ := by
      simp only [hX, ipR_smul_left, ipR_sub_left]; ring
    rw [this, hG, inner_sub_right]; unfold PtR
    constructor <;> intro h <;> linear_combination h
  rw [e1, weak_iffR hF hk]
  constructor
  · rintro ⟨ψ1, h1, h3, h4, h5⟩
    simp only [Prod.smul_mk, Prod.mk_sub_mk] at h1 h3 h4 h5
    have hφ : φ = (1 / k : ℂ) • (z • ξ - f2) := by
      rw [h4, smul_smul, one_div, inv_mul_cancel₀ hkc, one_smul]
    have hM : (k:ℂ) ^ 2 • H1R.toL ψ - H1R.d ψ1 - mulR V (H1R.toL ψ) = -G := by
      have h3' : (η:ℂ) • ((k:ℂ) ^ 2 • H1R.toL ψ - H1R.d ψ1 - mulR V (H1R.toL ψ)) = (η:ℂ) • -G := by
        have a1 : (k:ℂ) • H1R.toL φ = z • H1R.toL ξ - H1R.toL f2 := by
          rw [← map_smul, ← h4]; simp
        have a2 : (k:ℂ) • mulR F (H1R.toL φ) = z • mulR F (H1R.toL ξ) -
            mulR F (H1R.toL f2) := by rw [← map_smul, a1, map_sub, map_smul]
        rw [a2] at h3
        have a3 : (η:ℂ) • ((k:ℂ) ^ 2 • H1R.toL ψ - H1R.d ψ1 - mulR V (mulR F (H1R.toL ξ))) =
          mulR r (z • mulR F (H1R.toL ξ) - mulR F (H1R.toL f2)) -
            mulR r (H1R.toL (z • ψ - f1)) := by rw [h3]; abel
        have a4 : (η:ℂ) • ((k:ℂ) ^ 2 • H1R.toL ψ - H1R.d ψ1 - mulR V (H1R.toL ψ)) =
            (η:ℂ) • ((k:ℂ) ^ 2 • H1R.toL ψ - H1R.d ψ1 - mulR V (mulR F (H1R.toL ξ))) -
            (η:ℂ) • mulR V (wR F ψ ξ) := by simp only [wR, map_sub]; module
        rw [a4, a3, hG, hs1]
        simp only [wR, map_sub, map_smul, smul_sub, smul_add, smul_neg, smul_smul, neg_sub]
        have b1 : (η:ℂ) * (z / η) = z := by field_simp
        have b2 : (η:ℂ) * (1 / η) = 1 := by field_simp
        rw [b1, b2]; module
      exact smul_right_injective _ hηc h3'
    refine ⟨hφ, ⟨ψ1, h1, hM⟩, ?_⟩
    rw [hM, map_neg, map_neg, smul_neg, neg_smul, neg_neg] at h5
    have : LRinv k (mulR F G) = (1 / k : ℂ) • (z • φ - f3) := by
      rw [h5, smul_smul, one_div, inv_mul_cancel₀ hkc, one_smul]
    rw [this, hX, hφ]
    simp only [smul_sub, smul_smul, smul_add]
    have b1 : (1 / k ^ 2 * k : ℂ) = 1 / k := by field_simp
    have b2 : (1 / k * (z * (1 / k * z)) : ℂ) = 1 / k ^ 2 * z ^ 2 := by field_simp
    have b3 : (1 / k * (z * (1 / k)) : ℂ) = 1 / k ^ 2 * z := by field_simp
    rw [b1, b2, b3]; abel
  · rintro ⟨hφ, ⟨ψ1, h1, hM⟩, hXX⟩
    refine ⟨ψ1, h1, ?_, ?_, ?_⟩
    · simp only [Prod.smul_mk, Prod.mk_sub_mk]
      have a4 : (η:ℂ) • ((k:ℂ) ^ 2 • H1R.toL ψ - H1R.d ψ1 - mulR V (mulR F (H1R.toL ξ))) =
          (η:ℂ) • -G + (η:ℂ) • mulR V (wR F ψ ξ) := by
        rw [← hM]; simp only [wR, map_sub]; module
      rw [a4, hG, hs1, hφ]
      simp only [wR, map_sub, map_smul, smul_sub, smul_add, smul_neg, smul_smul, neg_sub]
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

/-- Weak form of the (inhomogeneous) eigenvalue equation. -/
theorem Gc_weakR (L : LP F V r P1 P2) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : z ≠ 0) (ψ φ a b : H1R) :
    ((ψ, φ), z • (ψ, φ) - (a, b)) ∈ GcGR F V k η ↔
      ∀ χ ζ : H1R, PcR F V k η z ψ ((k / z : ℂ) • φ) χ ζ =
        1 / η * ⟪wR F χ ζ, H1R.toL a⟫ + 1 / k * ipR k b ζ := by
  have hF := L.bF
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  constructor
  · rintro ⟨ψ1, ψ2, h1, h2, h4, h5⟩ χ ζ
    simp only [Prod.smul_mk, Prod.mk_sub_mk] at h1 h4 h5
    set m : LLn := (k:ℂ) ^ 2 • H1R.toL ψ - H1R.toL ψ2 - mulR V (H1R.toL ψ) with hm
    have i1 : ⟪H1R.d χ, H1R.d ψ⟫ = -⟪H1R.toL χ, H1R.toL ψ2⟫ := by
      have := H1R.ibp_inner ψ1 χ
      rw [h1, ← h2] at this
      exact eq_neg_of_add_eq_zero_left this
    have i2 : QsR V k ψ χ = ⟪H1R.toL χ, m⟫ := by
      simp only [QsR, ipR, hm, inner_sub_right, inner_smul_right, i1]; ring
    have i3 : z * ipR k φ ζ - ipR k b ζ = -(k:ℂ) * ⟪H1R.toL ζ, mulR F m⟫ := by
      rw [← ipR_LRinv hk, ← ipR_smul_left, ← ipR_smul_left, ← ipR_sub_left, h5]
    have i4 : (z / η) • wR F ψ ((k / z : ℂ) • φ) + mulR V (H1R.toL ψ) =
        (1 / η : ℂ) • H1R.toL a - m := by
      have e1 : z • wR F ψ ((k / z : ℂ) • φ) = H1R.toL a - (η:ℂ) • (m + mulR V (H1R.toL ψ)) := by
        have e2 : z • wR F ψ ((k / z : ℂ) • φ) =
            z • H1R.toL ψ - (k:ℂ) • mulR F (H1R.toL φ) := by
          simp only [wR, map_smul, smul_sub, smul_smul]
          rw [mul_div_cancel₀ _ hz]
        have e3 : z • H1R.toL ψ - H1R.toL a = -(η:ℂ) • ((k:ℂ) ^ 2 • H1R.toL ψ - H1R.toL ψ2) +
          (k:ℂ) • mulR F (H1R.toL φ) := by rw [← h4]; simp
        rw [e2, hm, sub_eq_iff_eq_add.1 e3]
        simp only [neg_smul]; abel_nf
      have e4 : (z / η) • wR F ψ ((k / z : ℂ) • φ) =
          (1 / η : ℂ) • (z • wR F ψ ((k / z : ℂ) • φ)) := by
        rw [smul_smul]; congr 1; ring
      rw [e4, e1, smul_sub, smul_smul, one_div, inv_mul_cancel₀ hηc, one_smul]; abel
    unfold PcR
    rw [i2, i4, ipR_smul_left]
    simp only [wR, inner_sub_left, inner_sub_right, inner_smul_right]
    rw [mulR_symm hF (H1R.toL ζ) m]
    have i6 : z * ipR k φ ζ = ipR k b ζ - (k:ℂ) * ⟪H1R.toL ζ, mulR F m⟫ := by
      linear_combination i3
    have i7 : z ^ 2 / (k:ℂ) ^ 2 * (k / z * ipR k φ ζ) = 1 / k * (z * ipR k φ ζ) := by
      field_simp
    rw [i7, i6]
    field_simp; ring
  · intro h
    set ξ : H1R := (k / z : ℂ) • φ with hξ
    obtain ⟨Fξ, hFξ⟩ := L.mulF ξ
    set g : H1R := (1 / η : ℂ) • a - (z / η : ℂ) • (ψ - Fξ) - (k:ℂ) ^ 2 • ψ with hg
    have hgL : H1R.toL g = (1 / η : ℂ) • H1R.toL a - (z / η : ℂ) • wR F ψ ξ -
        (k:ℂ) ^ 2 • H1R.toL ψ := by
      simp only [hg, map_sub, map_smul, wR, hFξ]
    have w1 : ∀ χ : H1R, ⟪H1R.d χ, H1R.d ψ⟫ = ⟪H1R.toL χ, H1R.toL g⟫ := by
      intro χ
      have := h χ 0
      have e0 : ipR k ξ 0 = 0 := by simp [ipR]
      have e1 : ipR k b 0 = 0 := by simp [ipR]
      have e2 : wR F χ 0 = H1R.toL χ := by simp [wR]
      unfold PcR at this
      rw [e0, e1, e2] at this
      simp only [QsR, ipR, inner_add_right, inner_smul_right, mul_zero, add_zero] at this
      rw [hgL]
      simp only [inner_sub_right, inner_smul_right]
      linear_combination this
    obtain ⟨ψ1, r1, r2⟩ := H1R.regularity (u := ψ) w1
    refine ⟨ψ1, -g, r1, by rw [r2, map_neg], ?_, ?_⟩
    · simp only [Prod.smul_mk, Prod.mk_sub_mk, map_sub, map_smul, map_neg]
      rw [hgL]
      have e2 : z • wR F ψ ξ = z • H1R.toL ψ - (k:ℂ) • mulR F (H1R.toL φ) := by
        simp only [hξ, wR, map_smul, smul_sub, smul_smul]
        rw [mul_div_cancel₀ _ hz]
      have e3 : (z / η : ℂ) • wR F ψ ξ = (1 / η : ℂ) • (z • H1R.toL ψ - (k:ℂ) • mulR F (H1R.toL φ)) := by
        rw [← e2, smul_smul]; congr 1; ring
      rw [e3]
      have e4 : (k:ℂ) ^ 2 • H1R.toL ψ - -((1 / η : ℂ) • H1R.toL a - (1 / η : ℂ) • (z • H1R.toL ψ -
          (k:ℂ) • mulR F (H1R.toL φ)) - (k:ℂ) ^ 2 • H1R.toL ψ) =
          (1 / η : ℂ) • (H1R.toL a - (z • H1R.toL ψ - (k:ℂ) • mulR F (H1R.toL φ))) := by
        module
      rw [e4, smul_smul]
      have : -(η:ℂ) * (1 / η) = -1 := by field_simp
      rw [this]; simp only [neg_smul, one_smul]; abel
    · simp only [Prod.smul_mk, Prod.mk_sub_mk]
      set m : LLn := (k:ℂ) ^ 2 • H1R.toL ψ - H1R.toL (-g) - mulR V (H1R.toL ψ) with hm
      have hmw : (z / η : ℂ) • wR F ψ ξ + mulR V (H1R.toL ψ) = (1 / η : ℂ) • H1R.toL a - m := by
        rw [hm, map_neg, hgL]; abel
      have u1 : (-(1 / k) : ℂ) • (z • φ - b) = LRinv k (mulR F m) := by
        apply LRinv_unique hk
        intro ζ
        have := h 0 ζ
        unfold PcR at this
        rw [hmw] at this
        have e0 : QsR V k ψ 0 = 0 := by simp [QsR, ipR]
        have e2 : wR F 0 ζ = -mulR F (H1R.toL ζ) := by simp [wR]
        have i7 : z ^ 2 / (k:ℂ) ^ 2 * (k / z * ipR k φ ζ) = 1 / k * (z * ipR k φ ζ) := by
          field_simp
        rw [e0, e2, hξ, ipR_smul_left, i7] at this
        simp only [inner_neg_left, inner_sub_right, inner_smul_right] at this
        rw [mulR_symm hF (H1R.toL ζ) m] at this
        rw [ipR_smul_left, ipR_sub_left, ipR_smul_left]
        linear_combination -this
      rw [← u1, smul_smul]
      have : -(k:ℂ) * -(1 / k) = 1 := by field_simp
      rw [this, one_smul]

end

end Tearing
