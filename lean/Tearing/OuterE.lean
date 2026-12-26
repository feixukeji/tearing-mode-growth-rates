import Tearing.Outer

/-! # The outer solution `e_k`, its slope `D(k)` and the splitting of `Q` -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

namespace H1

/-- If the weak derivative is a.e. equal to a continuous function, it is the classical derivative. -/
theorem hasDerivAt_of_cont {u : H1} {g : ℝ → ℂ} (hg : Continuous g) (h : (d u : ℝ → ℂ) =ᵐ[μp] g)
    {x : ℝ} (hx : 0 < x) : HasDerivAt (f u) (g x) x := by
  have h1 : HasDerivAt (fun y => f u 0 + ∫ t in (0:ℝ)..y, g t) (g x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add _
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [f_eq_int u (le_of_lt hy)]
  congr 1
  have := prim_congr h y
  rwa [prim_of_nonneg _ (le_of_lt hy), prim_of_nonneg _ (le_of_lt hy)] at this

theorem hasDerivAt {ψ ψ1 : H1} (h : toL2 ψ1 = d ψ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (f ψ) (f ψ1 x) x :=
  hasDerivAt_of_cont (f_continuous ψ1) (by rw [← h]; exact ae_eq ψ1) hx

end H1

variable {c C : ℝ} (P : Prof c C)

/-- operator representing `Q` -/
def QOp (k : ℝ) : H1 →L[ℂ] H1 := LapOp k - (H1.toL2).adjoint.comp ((mulL P.V).comp H1.toL2)

theorem inner_QOp (k : ℝ) (ψ χ : H1) : ⟪χ, QOp P k ψ⟫ = Qs P k ψ χ := by
  simp only [QOp, sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right,
    inner_LapOp, ContinuousLinearMap.adjoint_inner_right, Qs]

theorem ipk_conj (k : ℝ) (u v : H1) : conj (ipk k u v) = ipk k v u := by
  simp only [ipk, map_add, map_mul, map_pow, Complex.conj_ofReal, inner_conj_symm]

theorem Qs_conj (k : ℝ) (ψ χ : H1) : conj (Qs P k ψ χ) = Qs P k χ ψ := by
  simp only [Qs, map_sub, ipk_conj, inner_conj_symm]
  rw [mulL_symm P.bddV]

/-- The data of the outer solution: `e(0) = 1`, `e₁ = e'`, `e₁' = (k² - V) e`, `e` real. -/
structure OuterSol (k : ℝ) (e e1 : H1) : Prop where
  e0 : H1.f e 0 = 1
  h1 : H1.toL2 e1 = H1.d e
  h2 : H1.d e1 = (k:ℂ) ^ 2 • H1.toL2 e - mulL P.V (H1.toL2 e)
  re : ∀ x, 0 ≤ x → (H1.f e x).im = 0
  re1 : ∀ x, 0 ≤ x → (H1.f e1 x).im = 0

theorem Qs_J (k : ℝ) (ψ χ : H1) : Qs P k (H1.J ψ) χ = conj (Qs P k ψ (H1.J χ)) := by
  have hJ : ∀ u v : H1, ⟪H1.d v, H1.d (H1.J u)⟫ = conj ⟪H1.d (H1.J v), H1.d u⟫ := by
    intro u v
    rw [L2.inner_eq, L2.inner_eq, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [H1.J_d u, H1.J_d v] with x a b
    rw [a, b]; simp
  have hJ0 : ∀ u : H1, (H1.toL2 (H1.J u) : ℝ → ℂ) =ᵐ[μp] fun x => conj (H1.toL2 u x) := by
    intro u
    filter_upwards [H1.ae_eq (H1.J u), H1.ae_eq u, ae_μp_pos] with x a b h
    rw [a, b, H1.J_f u h.le]
  have hJ1 : ∀ u v : H1, ⟪H1.toL2 v, H1.toL2 (H1.J u)⟫ = conj ⟪H1.toL2 (H1.J v), H1.toL2 u⟫ := by
    intro u v
    rw [L2.inner_eq, L2.inner_eq, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [hJ0 u, hJ0 v] with x a b
    rw [a, b]; simp
  have hJ2 : ∀ u v : H1, ⟪H1.toL2 v, mulL P.V (H1.toL2 (H1.J u))⟫ =
      conj ⟪H1.toL2 (H1.J v), mulL P.V (H1.toL2 u)⟫ := by
    intro u v
    rw [mulL_add_inner P.bddV, mulL_add_inner P.bddV, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [hJ0 u, hJ0 v] with x a b
    rw [a, b]; simp
  simp only [Qs, ipk, map_sub, map_add, map_mul, map_pow, Complex.conj_ofReal, hJ, hJ1, hJ2]

theorem Qs_zero_unique {k : ℝ} (hk : 0 < k) {e e' : H1} (h0 : H1.f e 0 = H1.f e' 0)
    (h : ∀ v : H10, Qs P k e v = 0) (h' : ∀ v : H10, Qs P k e' v = 0) : e = e' := by
  have hm : e - e' ∈ H10 := by rw [mem_H10, H1.f_sub, h0, sub_self]
  have h1 := h ⟨e - e', hm⟩
  have h2 := h' ⟨e - e', hm⟩
  have h3 : Qs P k (e - e') (e - e') = 0 := by
    rw [← inner_QOp, map_sub, inner_sub_right, inner_QOp, inner_QOp, h1, h2, sub_zero]
  rw [Qs_self] at h3
  have h4 : Qr P k (e - e') = 0 := by exact_mod_cast h3
  have h5 := Qr_coercive P hk ⟨e - e', hm⟩
  have h6 := nk2_ge (k := k) (e - e')
  have hC := P.C_pos
  have h7 : 0 < k ^ 2 / (k ^ 2 + C) := by positivity
  have h8 : 0 < min 1 (k ^ 2) := lt_min one_pos (by positivity)
  simp only at h5
  rw [h4] at h5
  have h9 : nk2 k (e - e') ≤ 0 := by nlinarith [nk2_nonneg k (e - e')]
  have h10 : ‖e - e'‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖e - e'‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h10 (sq_nonneg _))))

theorem exists_outer {k : ℝ} (hk : 0 < k) : ∃ e e1 : H1, OuterSol P k e e1 := by
  have hC := P.C_pos
  obtain ⟨D, hD0, hD, -⟩ := constrained_solution (QOp P k) (H1.ev 0) (fun u => ‖u‖)
    (fun u => norm_nonneg u) one_pos (fun u => by rw [one_mul])
    (c := k ^ 2 / (k ^ 2 + C) * min 1 (k ^ 2))
    (mul_pos (by positivity) (lt_min one_pos (by positivity)))
    (fun u hu => by
      rw [inner_QOp, Qs_self, Complex.norm_real]
      refine le_trans ?_ (le_abs_self _)
      refine le_trans ?_ (Qr_coercive P hk ⟨u, hu⟩)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (nk2_ge u) (by positivity))
    (Ua := H1.expE one_pos)
  set e : H1 := H1.expE one_pos + D with he
  have e0 : H1.f e 0 = 1 := by
    have : H1.f D 0 = 0 := hD0
    rw [he, H1.f_add, this, H1.expE_f one_pos le_rfl]; simp
  have hw : ∀ v : H10, Qs P k e v = 0 := fun v => by rw [← inner_QOp]; exact hD v v.2
  have hJe : H1.J e = e := by
    apply Qs_zero_unique P hk _ (fun v => ?_) hw
    · rw [H1.J_f e le_rfl, e0, map_one]
    · rw [Qs_J]
      have : H1.J (v:H1) ∈ H10 := by
        rw [mem_H10, H1.J_f _ le_rfl, show H1.f (v:H1) 0 = 0 from v.2, map_zero]
      rw [hw ⟨_, this⟩, map_zero]
  obtain ⟨e1, r1, r2⟩ := regularity (u := e) (g := mulL P.V (H1.toL2 e) - (k:ℂ) ^ 2 • H1.toL2 e)
    (fun v => by
      have := hw v
      simp only [Qs, ipk] at this
      rw [inner_sub_right, inner_smul_right]
      linear_combination this)
  have hre : ∀ x, 0 ≤ x → (H1.f e x).im = 0 := fun x hx => by
    have := H1.J_f e hx
    rw [hJe] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  refine ⟨e, e1, e0, r1, by rw [r2, neg_sub], hre, ?_⟩
  -- the derivative of a real function is real
  have hJ1 : H1.J e1 = e1 := by
    apply H1.toL2_injective
    apply Lp.ext
    have a1 : (H1.d (H1.J e) : ℝ → ℂ) =ᵐ[μp] fun x => conj (H1.d e x) := H1.J_d e
    rw [hJe] at a1
    filter_upwards [H1.ae_eq (H1.J e1), H1.ae_eq e1, a1, ae_μp_pos] with x b1 b2 b3 b4
    rw [b1, H1.J_f e1 b4.le, ← b2, r1]; exact b3.symm
  intro x hx
  have := H1.J_f e1 hx
  rw [hJ1] at this
  exact Complex.conj_eq_iff_im.1 this.symm

open Classical in
/-- the outer solution `e_k` -/
def Prof.e (k : ℝ) : H1 := if h : 0 < k then (exists_outer P h).choose else 0
open Classical in
/-- its derivative -/
def Prof.e1 (k : ℝ) : H1 := if h : 0 < k then (exists_outer P h).choose_spec.choose else 0

theorem Prof.outer {k : ℝ} (hk : 0 < k) : OuterSol P k (P.e k) (P.e1 k) := by
  unfold Prof.e Prof.e1; rw [dif_pos hk, dif_pos hk]
  exact (exists_outer P hk).choose_spec.choose_spec

/-- `D(k) = e_k'(0)` -/
def Prof.D (k : ℝ) : ℝ := (H1.f (P.e1 k) 0).re

theorem Prof.e1_zero {k : ℝ} (hk : 0 < k) : H1.f (P.e1 k) 0 = (P.D k : ℂ) := by
  apply Complex.ext
  · simp [Prof.D]
  · simp [(P.outer hk).re1 0 le_rfl]

/-- `Q(e_k, χ) = -D(k) χ̄(0)` for all `χ ∈ H¹`. -/
theorem Qs_e {k : ℝ} (hk : 0 < k) (χ : H1) :
    Qs P k (P.e k) χ = -(P.D k : ℂ) * conj (H1.f χ 0) := by
  have h := P.outer hk
  have h1 := H1.ibp_inner (P.e1 k) χ
  rw [h.h1, h.h2, P.e1_zero hk] at h1
  simp only [Qs, ipk]
  simp only [inner_sub_right, inner_smul_right] at h1
  linear_combination h1

/-- uniqueness of `e_k` -/
theorem Prof.e_unique {k : ℝ} (hk : 0 < k) {u : H1} (h0 : H1.f u 0 = 1)
    (h : ∀ v : H10, Qs P k u v = 0) : u = P.e k := by
  apply Qs_zero_unique P hk _ h (fun v => ?_)
  · rw [h0, (P.outer hk).e0]
  · rw [Qs_e P hk, show H1.f (v:H1) 0 = 0 from v.2]; simp

/-- **Lemma 2.1 (b)**, equation (2.1):
`Q(ψ) = -D(k) |ψ(0)|² + Q(ψ - ψ(0) e_k)`. -/
theorem Q_split {k : ℝ} (hk : 0 < k) (ψ : H1) :
    Qr P k ψ = -P.D k * ‖H1.f ψ 0‖ ^ 2 + Qr P k (ψ - H1.f ψ 0 • P.e k) := by
  set p := H1.f ψ 0 with hp
  set χ := ψ - p • P.e k with hχ
  have h0 : H1.f χ 0 = 0 := by rw [hχ, H1.f_sub, H1.f_smul, (P.outer hk).e0, ← hp]; ring
  have hψ : ψ = p • P.e k + χ := by rw [hχ]; abel
  have e1 : Qs P k (P.e k) χ = 0 := by rw [Qs_e P hk, h0]; simp
  have e2 : Qs P k χ (P.e k) = 0 := by rw [← Qs_conj, e1, map_zero]
  have e3 : Qs P k (P.e k) (P.e k) = -(P.D k : ℂ) := by rw [Qs_e P hk, (P.outer hk).e0]; simp
  have e4 : Qs P k ψ ψ = p * conj p * -(P.D k : ℂ) + Qs P k χ χ := by
    nth_rewrite 1 2 [hψ]
    simp only [← inner_QOp, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right]
    simp only [inner_QOp, e1, e2, e3]; ring
  rw [Qs_self, Qs_self, Complex.mul_conj, Complex.normSq_eq_norm_sq] at e4
  have : Qr P k ψ = ‖p‖ ^ 2 * -P.D k + Qr P k χ := by exact_mod_cast e4
  rw [this]; ring

end

end Tearing
