import Tearing.NB13

/-! # From states to classical solutions -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate ContDiff

namespace Tearing

noncomputable section

variable {k : ℝ} (hk : 0 < k) {F F1 F2 F3 : ℝ → ℝ} {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η)

include hν hη in
theorem fd_dt {W : ℝ → H4} {T t : ℝ} (h : HasDerivWithinAt (fun t => LamI k (W t)) (Rhs hk F F1 F2 F3 ν η (W t)) (Icc 0 T) t) (i : Fin 4) (x y : ℝ) :
    HasDerivWithinAt (fun s => fd k (W s) i x y) (nu ν η i * lap (fd k (W t) i) x y + (ph k (P0 k (gg hk F F1 F2 F3 (W t)) i) x y).re) (Icc 0 T) t := by
  have h1 := (((evL hk x y).comp (pr i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h1
  have e1 : (fun s => fd k (W s) i x y) = Complex.reCLM ∘ (((evL hk x y).comp (pr i)).restrictScalars ℝ) ∘ fun t => LamI k (W t) := by
    funext s
    change (ev k (uh k (W s) i) x y).re = (evL hk x y (LamI k (W s) i)).re
    rw [evL_LamI]
  rw [e1]
  refine h2.congr_deriv ?_
  change (evL hk x y (Rhs hk F F1 F2 F3 ν η (W t) i)).re = _
  rw [evL_Rhs hk hν hη, fd_lap hk, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re]

theorem C2b.C2 (h1 : C2b F F1 F2) (h2 : C2b F1 F2 F3) : ContDiff ℝ 2 F := by
  have e1 : deriv F = F1 := funext fun x => (h1.d1 x).deriv
  have e2 : deriv F1 = F2 := funext fun x => (h1.d2 x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h1.d1 x).differentiableAt, by simp, ?_⟩
  rw [e1, contDiff_one_iff_deriv]
  exact ⟨fun x => (h1.d2 x).differentiableAt, by rw [e2]; exact h1.h2.1⟩

include hk in
/-- the magnetic field of a state -/
theorem bt_dx (h1 : C2b F F1 F2) (w : H4) (x y : ℝ) : HasDerivAt (fun x => F x + fd k w 3 x y) (F1 x + fx k w 3 x y) x := (h1.d1 x).add (fd_dx hk w 3 x y)
include hk in
theorem bt_dy (w : H4) (x y : ℝ) : HasDerivAt (fun y => F x + fd k w 3 x y) (fy k w 3 x y) y := (fd_dy hk w 3 x y).const_add _

include hk in
theorem cur_eq (h1 : C2b F F1 F2) (w : H4) : curJ (fd k w 2) (fun x y => F x + fd k w 3 x y) = fun x y => F1 x + fx k w 3 x y - fy k w 2 x y := by
  funext x y
  unfold curJ
  rw [fd_pY hk, show pX (fun x y => F x + fd k w 3 x y) x y = _ from (bt_dx hk h1 w x y).deriv]

include hν hη in
/-- **a trajectory of states gives a classical solution** -/
theorem classical (h1 : C2b F F1 F2) (h2 : C2b F1 F2 F3) {T : ℝ} {W : ℝ → H4} (hW : ∀ t ∈ Icc 0 T, cH (W t) = W t ∧ P0 k (W t) = W t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => LamI k (W t)) (Rhs hk F F1 F2 F3 ν η (W t)) (Icc 0 T) t) :
    IsMHD F k ν η T (fun t => fd k (W t) 0) (fun t => fd k (W t) 1) (fun t => fd k (W t) 2) (fun t x y => F x + fd k (W t) 3 x y)
      (fun t x y => prs k (gg hk F F1 F2 F3 (W t)) x y - F x ^ 2 / 2) := by
  have hF2 := h1.C2 h2
  have hFx : ContDiff ℝ 2 fun z : ℝ × ℝ => F z.1 := hF2.comp contDiff_fst
  -- derivatives of the electric field
  have hE : ∀ w : H4, P0 k w = w → ∀ x y, pY (emf F η (fd k w 0) (fd k w 1) (fd k w 2) (fun x y => F x + fd k w 3 x y)) x y =
      fy k w 0 x y * (F x + fd k w 3 x y) + fd k w 0 x y * fy k w 3 x y - (fy k w 1 x y * fd k w 2 x y + fd k w 1 x y * fy k w 2 x y) + η * lap (fd k w 2) x y := fun w hP x y => by
    have hd := (fd_div hk hP x y).2.2.1
    have e : (fun s => emf F η (fd k w 0) (fd k w 1) (fd k w 2) (fun x y => F x + fd k w 3 x y) x s) = fun s =>
        fd k w 0 x s * (F x + fd k w 3 x s) - fd k w 1 x s * fd k w 2 x s - η * (F1 x + fx k w 3 x s - fy k w 2 x s) + η * F1 x := by
      funext s; unfold emf; rw [cur_eq hk h1, (h1.d1 x).deriv]
    unfold pY; rw [e]
    have := ((((fd_dy hk w 0 x y).mul (bt_dy hk (F := F) w x y)).sub ((fd_dy hk w 1 x y).mul (fd_dy hk w 2 x y))).sub
      ((((fx_dy hk w 3 x y).const_add (F1 x)).sub (fy_dy hk w 2 x y)).const_mul η)).add_const (η * F1 x)
    refine this.deriv.trans ?_
    rw [fd_lap hk, hd]
    ring
  have hE' : ∀ w : H4, P0 k w = w → ∀ x y, pX (emf F η (fd k w 0) (fd k w 1) (fd k w 2) (fun x y => F x + fd k w 3 x y)) x y =
      fx k w 0 x y * (F x + fd k w 3 x y) + fd k w 0 x y * (F1 x + fx k w 3 x y) - (fx k w 1 x y * fd k w 2 x y + fd k w 1 x y * fx k w 2 x y) - η * lap (fd k w 3) x y := fun w hP x y => by
    have hd := (fd_div hk hP x y).2.2.2
    have e : (fun s => emf F η (fd k w 0) (fd k w 1) (fd k w 2) (fun x y => F x + fd k w 3 x y) s y) = fun s =>
        fd k w 0 s y * (F s + fd k w 3 s y) - fd k w 1 s y * fd k w 2 s y - η * (fx k w 3 s y - fy k w 2 s y) := by
      funext s; unfold emf; rw [cur_eq hk h1, (h1.d1 s).deriv]; ring
    unfold pX; rw [e]
    have := (((fd_dx hk w 0 x y).mul (bt_dx hk h1 w x y)).sub ((fd_dx hk w 1 x y).mul (fd_dx hk w 2 x y))).sub
      (((fx_dx hk w 3 x y).sub (fy_dx hk w 2 x y)).const_mul η)
    refine this.deriv.trans ?_
    rw [fd_lap hk, hd]
  refine ⟨fun t ht => ⟨fd_C2 hk _ 0, fd_C2 hk _ 1, fd_C2 hk _ 2, hFx.add (fd_C2 hk _ 3), ?_⟩, fun t ht x y => ?_, fun t ht x y => ?_, fun t ht x y => ?_,
    fun t ht x y => ?_, fun t ht x y => ?_, fun t ht x y => ?_, fun t ht x y => ?_⟩
  · exact (prs_C1 hk _).sub (((hFx.of_le (by norm_num)).pow 2).div_const 2)
  · refine ⟨fd_per hk _ 0 x y, fd_per hk _ 1 x y, fd_per hk _ 2 x y, ?_, ?_⟩
    · change F x + _ = F x + _; rw [fd_per hk]
    · change _ - _ = _ - _; rw [prs_per hk]
  · rw [fd_pX hk, fd_pY hk]; exact (fd_div hk (hW t ht).2 x y).1
  · rw [fd_pX hk, show pY (fun x y => F x + fd k (W t) 3 x y) x y = _ from (bt_dy hk (W t) x y).deriv]; exact (fd_div hk (hW t ht).2 x y).2.1
  · refine (fd_dt hk hν hη (hd t ht) 0 x y).congr_deriv ?_
    have g := (gg_ph hk h1 h2 (hW t ht).1 x y).1
    have q : pX (fun x y => prs k (gg hk F F1 F2 F3 (W t)) x y - F x ^ 2 / 2) x y = _ := ((prs_dx hk (gg hk F F1 F2 F3 (W t)) x y).sub (((h1.d1 x).pow 2).div_const 2)).deriv
    rw [q, g, cur_eq hk h1, fd_pX hk, fd_pY hk]
    change ν * _ + _ = _
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  · refine (fd_dt hk hν hη (hd t ht) 1 x y).congr_deriv ?_
    have g := (gg_ph hk h1 h2 (hW t ht).1 x y).2.1
    have q : pY (fun x y => prs k (gg hk F F1 F2 F3 (W t)) x y - F x ^ 2 / 2) x y = _ := ((prs_dy hk (gg hk F F1 F2 F3 (W t)) x y).sub_const (F x ^ 2 / 2)).deriv
    rw [q, g, cur_eq hk h1, fd_pX hk, fd_pY hk]
    change ν * _ + _ = _
    ring
  · refine (fd_dt hk hν hη (hd t ht) 2 x y).congr_deriv ?_
    have g := (gg_ph hk h1 h2 (hW t ht).1 x y).2.2.1
    rw [hE _ (hW t ht).2, (P0_h (gg_div hk h1 h2 (W t))).1, g]
    change η * _ + _ = _
    ring
  · refine ((fd_dt hk hν hη (hd t ht) 3 x y).const_add (F x)).congr_deriv ?_
    have g := (gg_ph hk h1 h2 (hW t ht).1 x y).2.2.2
    rw [hE' _ (hW t ht).2, (P0_h (gg_div hk h1 h2 (W t))).2, g]
    change η * _ + _ = _
    ring

include hk in
/-- `H²` distance between two states -/
theorem H2_dist {W : ℝ → H4} {T : ℝ} (hW : ContinuousOn W (Icc 0 T)) (i : Fin 4) {t0 : ℝ} (ht : t0 ∈ Icc 0 T) :
    Tendsto (fun t => H2sq k (fun x y => fd k (W t) i x y - fd k (W t0) i x y)) (𝓝[Icc 0 T] t0) (𝓝 0) := by
  have h1 : Tendsto (fun t => ENNReal.ofReal (12 * Real.pi / k * ‖W t - W t0‖ ^ 2)) (𝓝[Icc 0 T] t0) (𝓝 0) := by
    have h2 : Tendsto (fun t => 12 * Real.pi / k * ‖W t - W t0‖ ^ 2) (𝓝[Icc 0 T] t0) (𝓝 (12 * Real.pi / k * ‖W t0 - W t0‖ ^ 2)) :=
      (((hW t0 ht).sub continuousWithinAt_const).norm.pow 2).const_mul _
    rw [sub_self, norm_zero] at h2
    have := ENNReal.tendsto_ofReal h2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun t => ?_
  change H2sq k (fun x y => fd k (W t) i x y - fd k (W t0) i x y) ≤ _
  rw [← fd_sub hk]; exact H2sq_le hk _ i

end

end Tearing
