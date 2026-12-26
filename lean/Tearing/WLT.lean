import Tearing.WLP
import Tearing.Fast2
import Tearing.MainT

/-! # Theorem 11.1: sheets that are not odd, on the whole line, without parity restriction -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Tearing

noncomputable section

/-- `F₋(x) = -F(-x)` -/
def Fm (F : ℝ → ℝ) (x : ℝ) : ℝ := -F (-x)

/-- the conditions listed in **(H)**, on the half-line `x ≥ 0` -/
structure HalfH (F : ℝ → ℝ) (B : ℝ) : Prop where
  deriv_pos : ∀ x, 0 ≤ x → 0 < deriv F x
  deriv2_nonpos : ∀ x, 0 ≤ x → iteratedDeriv 2 F x ≤ 0
  lim : Tendsto F atTop (𝓝 B)
  decay : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x, 0 ≤ x → |Vof F x| + |deriv (Vof F) x| ≤ C * Real.exp (-c * |x|)

/-- the hypotheses of Theorem 11.1: `F ∈ C^∞(ℝ)` has exactly one zero, at `0`, `F'(0) > 0`, `F''(0) = 0`, and both
`F₊(x) = F(x)` and `F₋(x) = -F(-x)`, `x ≥ 0`, satisfy the conditions of (H) on the half-line, with limits `B₊`, `B₋` -/
structure HypL (F : ℝ → ℝ) (Bp Bm : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  zero : ∀ x, F x = 0 ↔ x = 0
  b_pos : 0 < deriv F 0
  d2 : iteratedDeriv 2 F 0 = 0
  plus : HalfH F Bp
  minus : HalfH (Fm F) Bm

/-- `B_e = (2B₊²B₋²/(B₊²+B₋²))^{1/2}` -/
def Bef (Bp Bm : ℝ) : ℝ := √(2 * Bp ^ 2 * Bm ^ 2 / (Bp ^ 2 + Bm ^ 2))

/-- the tearing index on the line, `Δ'(k) = e₊'(0) + e₋'(0)` (`DeltaP` is twice the one-sided slope) -/
def DeltaL (F : ℝ → ℝ) (k : ℝ) : ℝ := (DeltaP F k + DeltaP (Fm F) k) / 2

/-- `γ_F = (Δ'(k)/I)^{4/5}(kb)^{2/5}η^{3/5}` on the line -/
def gFKRL (F : ℝ → ℝ) (k η : ℝ) : ℝ := (DeltaL F k / Ifkr) ^ (4/5:ℝ) * (k * deriv F 0) ^ (2/5:ℝ) * η ^ (3/5:ℝ)

/-- growth rates of the operators on the whole line -/
def GrCL (F : ℝ → ℝ) (k η : ℝ) : ℝ := growth (GcR F (Vof F) k η)
def GrTL (F : ℝ → ℝ) (k η : ℝ) : ℝ := growth (GtR F (Vof F) (rF F) k η)

/-! ### From the hypotheses to the two profiles -/

theorem Fm_deriv (F : ℝ → ℝ) (x : ℝ) : deriv (Fm F) x = deriv F (-x) := by
  have : Fm F = fun x => -(fun y => F (-y)) x := rfl
  rw [this, deriv.fun_neg, deriv_comp_neg, neg_neg]

theorem Fm_deriv2 (F : ℝ → ℝ) (x : ℝ) : deriv (deriv (Fm F)) x = -deriv (deriv F) (-x) := by
  have : deriv (Fm F) = fun y => (deriv F) (-y) := funext (Fm_deriv F)
  rw [this, deriv_comp_neg]

theorem Fm_deriv3 (F : ℝ → ℝ) (x : ℝ) : deriv (deriv (deriv (Fm F))) x = deriv (deriv (deriv F)) (-x) := by
  have : deriv (deriv (Fm F)) = fun y => -(fun z => (deriv (deriv F)) (-z)) y := funext (Fm_deriv2 F)
  rw [this, deriv.fun_neg, deriv_comp_neg, neg_neg]

theorem Vof_Fm (F : ℝ → ℝ) (x : ℝ) : Vof (Fm F) x = Vof F (-x) := by
  unfold Vof
  by_cases hx : x = 0
  · rw [if_pos hx, if_pos (by rw [hx, neg_zero]), HypG.it3, HypG.it3, Fm_deriv3, Fm_deriv, neg_zero]
  · rw [if_neg hx, if_neg (neg_ne_zero.2 hx), HypG.it2, HypG.it2, Fm_deriv2, Fm, neg_div_neg_eq]

/-- monotone limits are positive -/
theorem HalfH.toG {F : ℝ → ℝ} {B : ℝ} (hs : ContDiff ℝ ∞ F) (hz : ∀ x, F x = 0 ↔ x = 0) (h2 : iteratedDeriv 2 F 0 = 0) (h : HalfH F B) : HypG F B := by
  have hd : Differentiable ℝ F := hs.differentiable (by simp)
  have hm : StrictMonoOn F (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0) hd.continuous.continuousOn fun x hx => by
    rw [interior_Ici] at hx; exact h.deriv_pos x (le_of_lt hx)
  have h0 : F 0 = 0 := (hz 0).2 rfl
  have hpos : ∀ x, 0 < x → 0 < F x := fun x hx => by have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx; rwa [h0] at this
  refine ⟨hs, h0, by rw [← HypG.it2]; exact h2, fun x hx hF => hx ((hz x).1 hF), hpos, h.deriv_pos 0 le_rfl, h.lim, ?_, h.decay⟩
  refine lt_of_lt_of_le (hpos 1 one_pos) (ge_of_tendsto h.lim ?_)
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact hm.monotoneOn (mem_Ici.2 zero_le_one) (mem_Ici.2 (zero_le_one.trans hx)) hx

/-- a profile of class `(c, C)` is of class `(c', C')` for `c' ≤ c`, `C ≤ C'` -/
def Prof.weak {c C c' C' : ℝ} (P : Prof c C) (h0 : 0 < c') (h1 : c' ≤ c) (h2 : C ≤ C') : Prof c' C' :=
  have hC := P.C_pos
  have hC' : 0 < C' := by linarith
  have he : ∀ x : ℝ, 0 ≤ x → C * Real.exp (-(c * x)) ≤ C' * Real.exp (-(c' * x)) := fun x hx => by gcongr
  { F := P.F, F1 := P.F1, V := P.V, b := P.b, B := P.B
    F_cont := P.F_cont, F1_cont := P.F1_cont, V_cont := P.V_cont, F0 := P.F0, F1_0 := P.F1_0, hF := P.hF, hF1 := P.hF1
    c_pos := h0, c_le := h1.trans P.c_le, C_ge := P.C_ge.trans h2, b_ge := h1.trans P.b_ge
    F_ge := fun x hx => (mul_le_mul_of_nonneg_right h1 (le_min hx zero_le_one)).trans (P.F_ge x hx)
    F_le := fun x hx => (P.F_le x hx).trans h2
    F_lim := fun x hx => (P.F_lim x hx).trans (he x hx)
    F1_dec := fun x hx => (P.F1_dec x hx).trans (he x hx)
    V_dec := fun x hx => (P.V_dec x hx).trans (he x hx) }

theorem half_mono {F : ℝ → ℝ} {B c C : ℝ} (h : HalfH F B) (g : HypG F B) (P : Prof c C) (p2 : P.F1 = deriv F) (p3 : P.V = Vof F) : P.Mono := by
  refine ⟨fun x hx => by rw [p2]; exact h.deriv_pos x hx, fun x hx => ?_⟩
  have hpos : ∀ y, 0 < y → 0 ≤ P.V y := fun y hy => by
    rw [p3]; unfold Vof; rw [if_neg hy.ne']
    exact div_nonneg (by linarith [h.deriv2_nonpos y hy.le]) (g.F_pos y hy).le
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]
    have t : Tendsto P.V (𝓝[>] (0:ℝ)) (𝓝 (P.V 0)) := P.V_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto t ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using hpos y hy
  · exact hpos x h0

theorem HypL.exists_profs {F : ℝ → ℝ} {Bp Bm : ℝ} (h : HypL F Bp Bm) : ∃ (c C : ℝ) (P1 P2 : Prof c C), LP F (Vof F) (rF F) P1 P2 ∧ P1.Mono ∧ P2.Mono ∧
    P1.b = deriv F 0 ∧ P1.B = Bp ∧ P2.B = Bm ∧ P1.V = Vof F ∧ P2.V = Vof (Fm F) := by
  have g1 := h.plus.toG h.smooth h.zero h.d2
  have g2 : HypG (Fm F) Bm := h.minus.toG (h.smooth.comp contDiff_neg).neg
    (fun x => by unfold Fm; rw [neg_eq_zero, h.zero, neg_eq_zero]) (by rw [HypG.it2, Fm_deriv2, neg_zero, ← HypG.it2, h.d2, neg_zero])
  obtain ⟨c1, C1, Q1, p1, p2, p3, p4, p5, -⟩ := g1.exists_prof
  obtain ⟨c2, C2, Q2, q1, q2, q3, q4, q5, -⟩ := g2.exists_prof
  have m1 := half_mono h.plus g1 Q1 p2 p3
  have m2 := half_mono h.minus g2 Q2 q2 q3
  have c0 : 0 < min c1 c2 := lt_min Q1.c_pos Q2.c_pos
  set P1 := Q1.weak c0 (min_le_left _ _) (le_max_left C1 C2) with hP1
  set P2 := Q2.weak c0 (min_le_right _ _) (le_max_right C1 C2) with hP2
  have hC := P1.C_pos
  have hb2 : deriv (Fm F) 0 = deriv F 0 := by rw [Fm_deriv, neg_zero]
  have hV0 : Continuous (Vof F) := g1.V_cont
  have split : ∀ {m : ℝ → ℝ} {K : ℝ}, (∀ x, 0 ≤ x → |m x| ≤ K) → (∀ x, 0 ≤ x → |m (-x)| ≤ K) → ∀ x, |m x| ≤ K := fun {m K} a b x => by
    rcases le_total 0 x with hx | hx
    · exact a x hx
    · have := b (-x) (by linarith); rwa [neg_neg] at this
  have f1 : ∀ x, P1.F x = F x := fun x => congrFun p1 x
  have f2 : ∀ x, P2.F x = -F (-x) := fun x => congrFun q1 x
  have v1 : ∀ x, P1.V x = Vof F x := fun x => congrFun p3 x
  have v2 : ∀ x, P2.V x = Vof F (-x) := fun x => (congrFun q3 x).trans (Vof_Fm F x)
  have r1 : ∀ x, P1.r x = rF F x := fun x => by
    change Q1.F1 x / Q1.b = _; rw [p2, p4]; rfl
  have r2 : ∀ x, P2.r x = rF F (-x) := fun x => by
    change Q2.F1 x / Q2.b = _; rw [q2, q4, hb2, Fm_deriv]; rfl
  refine ⟨min c1 c2, max C1 C2, P1, P2, ⟨?_, ?_, ?_, fun x _ => (f1 x).symm, fun x _ => by rw [f2, neg_neg], fun x _ => (v1 x).symm, fun x _ => (v2 x).symm,
    fun x _ => (r1 x).symm, fun x _ => (r2 x).symm, ?_⟩, ⟨m1.1, m1.2⟩, ⟨m2.1, m2.2⟩, p4, p5, q5, p3, q3⟩
  · refine ⟨h.smooth.continuous.aestronglyMeasurable, max C1 C2, split (fun x hx => ?_) fun x hx => ?_⟩
    · rw [← f1, abs_of_nonneg (P1.F_nonneg hx)]; exact P1.F_le x hx
    · rw [← abs_neg, ← f2, abs_of_nonneg (P2.F_nonneg hx)]; exact P2.F_le x hx
  · refine ⟨hV0.aestronglyMeasurable, max C1 C2, split (fun x hx => ?_) fun x hx => ?_⟩
    · rw [← v1]; exact P1.V_le hx
    · rw [← v2]; exact P2.V_le hx
  · refine ⟨(g1.s1.continuous.div_const _).aestronglyMeasurable, max C1 C2 / min c1 c2, split (fun x hx => ?_) fun x hx => ?_⟩
    · rw [← r1]; exact P1.r_le hx
    · rw [← r2]; exact P2.r_le hx
  · change Q1.b = Q2.b; rw [p4, q4, hb2]

end

end Tearing
