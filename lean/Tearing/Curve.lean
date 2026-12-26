import Tearing.Barston2

/-! # Families of constrained problems, and the real structure of the pencils -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

section abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- a-priori bound version of `constrained_solution`, with `N` dominating the norm on `ker ι` only -/
theorem constrained_solution' (T : H →L[ℂ] H) (ι : H →L[ℂ] ℂ) (N : H → ℝ) (hN0 : ∀ u, 0 ≤ N u)
    {d : ℝ} (hd : 0 < d) (hN : ∀ u, ι u = 0 → d * ‖u‖ ^ 2 ≤ N u ^ 2) {c : ℝ} (hc : 0 < c)
    (coer : ∀ u, ι u = 0 → c * N u ^ 2 ≤ ‖⟪u, T u⟫‖) {Ua : H} :
    ∃ D : H, ι D = 0 ∧ (∀ W, ι W = 0 → ⟪W, T (Ua + D)⟫ = 0) ∧
      ∀ r, 0 ≤ r → (∀ W, ι W = 0 → ‖⟪W, T Ua⟫‖ ≤ r * N W) → N D ≤ r / c := by
  obtain ⟨D, h1, h2, -⟩ := constrained_solution T ι (fun u => ‖u‖) (fun u => norm_nonneg u) one_pos
    (fun u => by rw [one_mul]) (mul_pos hc hd)
    (fun u hu => by
      refine le_trans ?_ (coer u hu)
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hN u hu) hc.le) (Ua := Ua)
  refine ⟨D, h1, h2, fun r hr h => ?_⟩
  have h3 := coer D h1
  have h4 := h2 D h1
  rw [map_add, inner_add_right] at h4
  rw [eq_neg_of_add_eq_zero_right h4, norm_neg] at h3
  have h5 := h3.trans (h D h1)
  rcases (hN0 D).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [le_div_iff₀ hc]
    exact le_of_mul_le_mul_right (by nlinarith : (N D * c) * N D ≤ r * N D) h0

/-- uniqueness for the constrained problem -/
theorem constrained_unique (T : H →L[ℂ] H) (ι : H →L[ℂ] ℂ) {d : ℝ} (hd : 0 < d)
    (coer : ∀ u, ι u = 0 → d * ‖u‖ ^ 2 ≤ ‖⟪u, T u⟫‖) {U U' : H} (h : ι U = ι U')
    (h1 : ∀ W, ι W = 0 → ⟪W, T U⟫ = 0) (h2 : ∀ W, ι W = 0 → ⟪W, T U'⟫ = 0) : U = U' := by
  have h0 : ι (U - U') = 0 := by rw [map_sub, h, sub_self]
  have h3 := coer _ h0
  rw [map_sub, inner_sub_right, h1 _ h0, h2 _ h0, sub_zero, norm_zero] at h3
  have h4 : ‖U - U'‖ ^ 2 ≤ 0 := by
    by_contra h5; push Not at h5; have := mul_pos hd h5; linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))))

/-- The kernel of `T` is nontrivial iff the scalar `⟪U, T U⟫` of the constrained solution vanishes. -/
theorem kernel_iff (T : H →L[ℂ] H) (ι : H →L[ℂ] ℂ) {d : ℝ} (hd : 0 < d)
    (coer : ∀ u, ι u = 0 → d * ‖u‖ ^ 2 ≤ ‖⟪u, T u⟫‖) {U : H} (h : ι U = 1)
    (h1 : ∀ W, ι W = 0 → ⟪W, T U⟫ = 0) :
    (∃ V : H, V ≠ 0 ∧ ∀ W, ⟪W, T V⟫ = 0) ↔ ⟪U, T U⟫ = 0 := by
  constructor
  · rintro ⟨V, hV, hk⟩
    have h2 : V = ι V • U := constrained_unique T ι hd coer (by rw [map_smul, h]; simp) (fun W _ => hk W)
      (fun W hW => by rw [map_smul, inner_smul_right, h1 W hW, mul_zero])
    have h3 : ι V ≠ 0 := fun h0 => hV (by rw [h2, h0, zero_smul])
    have h4 := hk U
    rw [h2, map_smul, inner_smul_right] at h4
    exact (mul_eq_zero.1 h4).resolve_left h3
  · intro h0
    refine ⟨U, fun hU => by rw [hU, map_zero] at h; exact zero_ne_one h, fun W => ?_⟩
    have h5 : W = (W - ι W • U) + ι W • U := by abel
    have h6 : ι (W - ι W • U) = 0 := by rw [map_sub, map_smul, h]; simp
    rw [h5, inner_add_left, h1 _ h6, inner_smul_left, h0]; simp

/-- solution curve of a continuous family of constrained problems -/
theorem solution_curve (T : ℝ → H →L[ℂ] H) (S : Set ℝ) (hT : ContinuousOn T S) (ι : H →L[ℂ] ℂ) {Ua : H}
    (hUa : ι Ua = 1) (hco : ∀ s ∈ S, ∃ d > 0, ∀ u, ι u = 0 → d * ‖u‖ ^ 2 ≤ ‖⟪u, T s u⟫‖) :
    ∃ U : ℝ → H, (∀ s ∈ S, ι (U s) = 1 ∧ ∀ W, ι W = 0 → ⟪W, T s (U s)⟫ = 0) ∧
      ContinuousOn (fun s => ⟪U s, T s (U s)⟫) S := by
  have hex : ∀ s : ℝ, ∃ V : H, s ∈ S → ι V = 1 ∧ ∀ W, ι W = 0 → ⟪W, T s V⟫ = 0 := by
    intro s
    by_cases hs : s ∈ S
    · obtain ⟨d, hd, h⟩ := hco s hs
      obtain ⟨D, h1, h2, -⟩ := constrained_solution (T s) ι (fun u => ‖u‖) (fun u => norm_nonneg u) one_pos
        (fun u => by rw [one_mul]) hd h (Ua := Ua)
      exact ⟨Ua + D, fun _ => ⟨by rw [map_add, hUa, h1, add_zero], h2⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose U hU using hex
  refine ⟨U, hU, ?_⟩
  have hUc : ContinuousOn U S := by
    intro s hs
    obtain ⟨d, hd, h⟩ := hco s hs
    obtain ⟨hs1, hs2⟩ := hU s hs
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    -- operator closeness needed
    set e := min (d / 2) (d * ε / (4 * (‖U s‖ + 1))) with he
    have he0 : 0 < e := lt_min (by positivity) (by positivity)
    obtain ⟨δ, hδ, h3⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hT s hs) e he0
    refine ⟨δ, hδ, fun t ht hd2 => ?_⟩
    have h4 := h3 ht hd2
    rw [dist_eq_norm] at h4 ⊢
    obtain ⟨ht1, ht2⟩ := hU t ht
    set D := U t - U s with hD
    have h5 : ι D = 0 := by rw [hD, map_sub, ht1, hs1, sub_self]
    have h6 := h D h5
    have h7 : ⟪D, T s D⟫ = -⟪D, (T t - T s) (U t)⟫ := by
      nth_rewrite 2 [hD]
      rw [map_sub, inner_sub_right, hs2 D h5, sub_apply, inner_sub_right, ht2 D h5]; ring
    rw [h7, norm_neg] at h6
    have h8 : ‖⟪D, (T t - T s) (U t)⟫‖ ≤ ‖D‖ * (e * (‖U s‖ + ‖D‖)) := by
      refine (norm_inner_le_norm _ _).trans ?_
      gcongr
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have : U t = U s + D := by rw [hD]; abel
      gcongr
      rw [this]; exact norm_add_le _ _
    rcases (norm_nonneg D).eq_or_lt with h0 | h0
    · rw [← h0]; exact hε
    · have h9 : d * ‖D‖ ≤ e * (‖U s‖ + ‖D‖) := by
        have : (d * ‖D‖) * ‖D‖ ≤ (e * (‖U s‖ + ‖D‖)) * ‖D‖ := by nlinarith
        exact le_of_mul_le_mul_right this h0
      have e1 : e ≤ d / 2 := min_le_left _ _
      have e2 : e ≤ d * ε / (4 * (‖U s‖ + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at e2
      have e3 := mul_le_mul_of_nonneg_right e1 h0.le
      have : d * ‖D‖ < d * ε := by nlinarith [norm_nonneg (U s)]
      exact lt_of_mul_lt_mul_left this hd.le
  exact hUc.inner (𝕜 := ℂ) (hT.clm_apply hUc)

end abstract

/-! ### complex conjugation -/

theorem J_mem {u : H1} (h : u ∈ H10) : H1.J u ∈ H10 := by
  rw [mem_H10, H1.J_f _ le_rfl, show H1.f u 0 = 0 from h, map_zero]

/-- conjugation on pairs -/
def HH.J (U : HH) : HH := HH.mk (H1.J (HH.p1 U)) ⟨H1.J (HH.x U), J_mem (HH.x_mem U)⟩

@[simp] theorem HH.p1_J (U : HH) : HH.p1 (HH.J U) = H1.J (HH.p1 U) := rfl
@[simp] theorem HH.x_J (U : HH) : HH.x (HH.J U) = H1.J (HH.x U) := rfl
theorem HH.p0_J (U : HH) : HH.p0 (HH.J U) = conj (HH.p0 U) := H1.J_f _ le_rfl

theorem J_toL2 (u : H1) : (H1.toL2 (H1.J u) : ℝ → ℂ) =ᵐ[μp] fun x => conj ((H1.toL2 u : ℝ → ℂ) x) := by
  filter_upwards [H1.ae_eq (H1.J u), H1.ae_eq u, ae_μp_pos] with x a b hx
  rw [a, b, H1.J_f u hx.le]

theorem H1.J_J (u : H1) : H1.J (H1.J u) = u := by
  apply H1.eq_of_f; intro x hx
  rw [H1.J_f _ hx.le, H1.J_f _ hx.le]; simp

theorem HH.J_J (U : HH) : HH.J (HH.J U) = U := HH.ext' (by simp [H1.J_J]) (by simp [H1.J_J])

theorem inner_conj_ae {f g f' g' : L2} (h1 : (f' : ℝ → ℂ) =ᵐ[μp] fun x => conj (f x))
    (h2 : (g' : ℝ → ℂ) =ᵐ[μp] fun x => conj (g x)) : ⟪f', g'⟫ = conj ⟪f, g⟫ := by
  rw [L2.inner_eq, L2.inner_eq, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [h1, h2] with x a b
  rw [a, b]; simp

variable {c C : ℝ} (P : Prof c C)

theorem ipk_JJ (k : ℝ) (u v : H1) : ipk k (H1.J u) (H1.J v) = conj (ipk k u v) := by
  unfold ipk
  rw [inner_conj_ae (H1.J_d v) (H1.J_d u), inner_conj_ae (J_toL2 v) (J_toL2 u)]
  simp

theorem mulL_J {m : ℝ → ℝ} (hm : BddM m) {f f' : L2} (h : (f' : ℝ → ℂ) =ᵐ[μp] fun x => conj (f x)) :
    (mulL m f' : ℝ → ℂ) =ᵐ[μp] fun x => conj (mulL m f x) := by
  filter_upwards [mulL_ae hm f', mulL_ae hm f, h] with x a b d
  rw [a, b, d]; simp

theorem wL_J (U : HH) : (wL P (HH.J U) : ℝ → ℂ) =ᵐ[μp] fun x => conj (wL P U x) := by
  simp only [wL_apply, HH.p1_J, HH.x_J, wv]
  filter_upwards [Lp.coeFn_sub (H1.toL2 (H1.J (HH.p1 U))) (mulL P.F (H1.toL2 (H1.J (HH.x U)))),
    Lp.coeFn_sub (H1.toL2 (HH.p1 U)) (mulL P.F (H1.toL2 (HH.x U))), J_toL2 (HH.p1 U),
    mulL_J P.bddF (J_toL2 (HH.x U))] with x a b d e
  rw [a, b, Pi.sub_apply, Pi.sub_apply, d, e, map_sub]

theorem PcOp_J (k η : ℝ) (z : ℂ) (U W : HH) :
    ⟪HH.J W, PcOp P k η (conj z) (HH.J U)⟫ = conj ⟪W, PcOp P k η z U⟫ := by
  rw [inner_PcOp, inner_PcOp]
  simp only [Pc, Qs, ← wL_apply, inner_add_right, inner_smul_right, HH.p1_J, HH.x_J, ipk_JJ]
  have w1 := wL_J P W
  have w2 := wL_J P U
  simp only [wL_apply, HH.p1_J, HH.x_J] at w1 w2
  rw [inner_conj_ae w1 w2, inner_conj_ae w1 (mulL_J P.bddV (J_toL2 (HH.p1 U))),
    inner_conj_ae (J_toL2 (HH.p1 W)) (mulL_J P.bddV (J_toL2 (HH.p1 U)))]
  simp [wL_apply]

theorem PcOp_continuous (k η : ℝ) : Continuous fun s : ℝ => PcOp P k η s := by
  have e : (fun s : ℝ => PcOp P k η s) = fun s : ℝ => penOp P k 0 (mulL P.V) 0 +
      ((s:ℂ) / η) • (wL P).adjoint.comp (wL P) +
      ((s:ℂ) ^ 2 / k ^ 2) • (HH.x).adjoint.comp ((LapOp k).comp HH.x) := by
    funext s
    apply ContinuousLinearMap.ext; intro U
    apply ext_inner_left ℂ; intro W
    rw [PcOp, inner_penOp]
    simp only [add_apply, smul_apply, inner_add_right, inner_penOp, inner_smul_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_LapOp, zero_apply,
      inner_zero_right, zero_mul]
    have h1 : (1 : L2 →L[ℂ] L2) (wL P U) = wL P U := rfl
    rw [h1]; ring
  rw [e]
  fun_prop

end

end Tearing
