import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Fredholm operators: compact perturbations, and the punctured neighbourhood theorem -/

open Filter Topology Set Function
open scoped InnerProductSpace

namespace Tearing

noncomputable section

section comp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- compact operators on a Hilbert space are limits of finite rank operators -/
theorem finite_rank_approx {K : H →L[ℂ] H} (hK : IsCompactOperator K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : H →L[ℂ] H, F.toLinearMap.HasFiniteRange ∧ ‖K - F‖ ≤ ε := by
  have hc := hK.isCompact_closure_image_closedBall (𝕜₁ := ℂ) 1
  obtain ⟨t, ht, htc⟩ := Metric.totallyBounded_iff.1 hc.totallyBounded ε hε
  let V : Submodule ℂ H := Submodule.span ℂ t
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ ht
  refine ⟨V.starProjection.comp K, ?_, ?_⟩
  · refine LinearMap.HasFiniteRange.comp_right (u := K.toLinearMap) (v := V.starProjection.toLinearMap) ?_
    unfold LinearMap.HasFiniteRange
    have h1 : V.starProjection.toLinearMap.range ≤ V := by rintro _ ⟨x, rfl⟩; exact V.starProjection_apply_mem x
    exact Submodule.fg_iff_finiteDimensional _ |>.2 (Submodule.finiteDimensional_of_le h1)
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm (𝕜 := ℂ) hε.le fun x hx => ?_
    have h1 : K x ∈ closure (K '' Metric.closedBall 0 1) := subset_closure ⟨x, by simp [hx], rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (htc h1)
    have h2 : ‖K x - V.starProjection (K x)‖ ≤ ‖K x - y‖ := by
      rw [V.starProjection_minimal]
      exact ciInf_le ⟨0, forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨y, Submodule.subset_span hy⟩ : V)
    refine h2.trans ?_
    rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hxy).le

theorem fred_one_add_compact {K : H →L[ℂ] H} (hK : IsCompactOperator K) : (1 + K).IsFredholm := by
  obtain ⟨F, hF, hKF⟩ := finite_rank_approx hK (ε := 1 / 2) (by norm_num)
  have hu : IsUnit (1 + (K - F)) := by
    have := isUnit_one_sub_of_norm_lt_one (x := -(K - F)) (by rw [norm_neg]; linarith)
    rwa [sub_neg_eq_add] at this
  have hi : (1 + (K - F)).IsInvertible := by
    obtain ⟨u, hu⟩ := hu
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℂ H u, by rw [← hu]; rfl⟩
  have h := hi.isFredholm.add_hasFiniteRange hF
  have e : 1 + (K - F) + F = 1 + K := by abel
  rwa [e] at h

theorem index_one_add_compact {K : H →L[ℂ] H} (hK : IsCompactOperator K) : (1 + K).index = 0 := by
  let T : ℝ → H →L[ℂ] H := fun t => 1 + (t : ℂ) • K
  have hT : ∀ t, (T t).IsFredholm := fun t => fred_one_add_compact (hK.smul (t : ℂ))
  have hc : Continuous T := by fun_prop
  have hco : ContinuousOn (fun t => (T t).index) univ :=
    (ContinuousLinearMap.index_continuousOn_isFredholm (𝕜 := ℂ)).comp hc.continuousOn fun t _ => hT t
  have h := isPreconnected_univ.constant hco (x := (1:ℝ)) (y := 0) trivial trivial
  have e1 : T 1 = 1 + K := by simp [T]
  have e0 : T 0 = 1 := by simp [T]
  simp only [e1, e0] at h
  rw [h]; exact LinearMap.index_id

/-- a compact perturbation of a bijective operator is Fredholm of index zero -/
theorem fred_compact_pert {A K : H →L[ℂ] H} (hA : Bijective A) (hK : IsCompactOperator K) : (A + K).IsFredholm ∧ (A + K).index = 0 := by
  let Ae : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.2 hA.1) (LinearMap.range_eq_top.2 hA.2)
  let T : H →L[ℂ] H := (Ae.symm : H →L[ℂ] H).comp K
  have hT : IsCompactOperator T := hK.clm_comp (Ae.symm : H →L[ℂ] H)
  have e : A + K = (Ae : H →L[ℂ] H) ∘L (1 + T) := by
    ext x
    simp only [T, add_apply, ContinuousLinearMap.comp_apply, map_add]
    congr 1
    exact (Ae.apply_symm_apply (K x)).symm
  have h1 := fred_one_add_compact hT
  rw [e]
  refine ⟨Ae.isFredholm.comp h1, ?_⟩
  rw [ContinuousLinearMap.IsFredholm.index_comp Ae.isFredholm h1, index_one_add_compact hT, add_zero]
  exact LinearMap.index_of_bijective Ae.bijective

end comp

section punct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- on a Banach space: finite dimensional kernel and closed range of finite codimension suffice -/
theorem fred_of {A : E →L[ℂ] E} (h1 : FiniteDimensional ℂ A.ker) (h2 : IsClosed (A.range : Set E)) (h3 : FiniteDimensional ℂ (E ⧸ A.range)) :
    A.IsFredholm where
  isStrictMap := by
    have : CompleteSpace A.range := h2.completeSpace_coe
    exact (A.codRestrict A.range fun x => ⟨x, rfl⟩).isQuotientMap (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
  isClosed_range := h2
  finite_ker := h1
  finite_coker := h3
  closedComplemented_ker := Submodule.ClosedComplemented.of_finiteDimensional _

theorem fred_pow {A : E →L[ℂ] E} (hA : A.IsFredholm) : ∀ n : ℕ, (A ^ n).IsFredholm
  | 0 => by rw [pow_zero]; exact ContinuousLinearMap.IsFredholm.id
  | n + 1 => by rw [pow_succ]; exact (fred_pow hA n).comp hA

/-- the intersection of the ranges of the powers -/
def Mr (A : E →L[ℂ] E) : Submodule ℂ E := ⨅ n : ℕ, (A ^ n).range

theorem mem_Mr {A : E →L[ℂ] E} {x : E} : x ∈ Mr A ↔ ∀ n : ℕ, ∃ y, (A ^ n) y = x := by
  unfold Mr; rw [Submodule.mem_iInf]; rfl

theorem range_anti (A : E →L[ℂ] E) {m n : ℕ} (h : m ≤ n) : (A ^ n).range ≤ (A ^ m).range := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(A ^ j) x, by rw [pow_add]; rfl⟩

/-- the subspaces `ker A ∩ ran Aⁿ` stabilise -/
theorem ker_stab {A : E →L[ℂ] E} (hA : A.IsFredholm) : ∃ N, ∀ n, N ≤ n → A.ker ⊓ (A ^ n).range = A.ker ⊓ (A ^ N).range := by
  have := hA.finite_ker
  let f : ℕ →o (Submodule ℂ A.ker)ᵒᵈ := ⟨fun n => OrderDual.toDual ((A ^ n).range.comap A.ker.subtype), fun m n h => Submodule.comap_mono (range_anti A h)⟩
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes f
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have h' : (A ^ N).range.comap A.ker.subtype = (A ^ n).range.comap A.ker.subtype := h
  rw [← Submodule.map_comap_subtype, ← Submodule.map_comap_subtype, h']

theorem Mr_surj {A : E →L[ℂ] E} (hA : A.IsFredholm) {y : E} (hy : y ∈ Mr A) : ∃ x ∈ Mr A, A x = y := by
  obtain ⟨N, hN⟩ := ker_stab hA
  rw [mem_Mr] at hy
  have h1 : ∀ n, ∃ x, x ∈ (A ^ n).range ∧ A x = y := fun n => by
    obtain ⟨u, hu⟩ := hy (n + 1)
    exact ⟨(A ^ n) u, ⟨u, rfl⟩, by rw [← hu, pow_succ']; rfl⟩
  obtain ⟨x, hx, hxy⟩ := h1 N
  refine ⟨x, ?_, hxy⟩
  unfold Mr; rw [Submodule.mem_iInf]; intro n
  rcases le_total n N with h | h
  · exact range_anti A h hx
  · obtain ⟨x', hx', hxy'⟩ := h1 n
    have h2 : x - x' ∈ A.ker ⊓ (A ^ N).range := ⟨show A (x - x') = 0 by rw [map_sub, hxy, hxy', sub_self], Submodule.sub_mem _ hx (range_anti A h hx')⟩
    rw [← hN n h] at h2
    have := Submodule.add_mem _ h2.2 hx'
    rwa [sub_add_cancel] at this

theorem Mr_map {A : E →L[ℂ] E} {x : E} (hx : x ∈ Mr A) : A x ∈ Mr A := by
  rw [mem_Mr] at hx ⊢
  intro n; obtain ⟨u, hu⟩ := hx n
  refine ⟨A u, ?_⟩
  rw [← hu]
  exact congrArg (fun T : E →L[ℂ] E => T u) ((Commute.refl A).pow_left n).eq

theorem Mr_closed {A : E →L[ℂ] E} (hA : A.IsFredholm) : IsClosed (Mr A : Set E) := by
  unfold Mr; rw [Submodule.coe_iInf]; exact isClosed_iInter fun n => (fred_pow hA n).isClosed_range

/-- `A` as an operator on `⋂ ran Aⁿ` -/
def AM (A : E →L[ℂ] E) : Mr A →L[ℂ] Mr A := (A.comp (Mr A).subtypeL).codRestrict (Mr A) fun x => Mr_map x.2

theorem AM_coe (A : E →L[ℂ] E) (x : Mr A) : (AM A x : E) = A x := rfl

/-- if `ker A ∩ ⋂ ran Aⁿ ≠ 0`, then `A - ε` is not injective for small `ε` -/
theorem punct_not_inj {A : E →L[ℂ] E} (hA : A.IsFredholm) {x0 : E} (h0 : x0 ≠ 0) (hk : A x0 = 0) (hM : x0 ∈ Mr A) :
    ∀ᶠ ε : ℂ in 𝓝 0, ∃ x, x ≠ 0 ∧ A x = ε • x := by
  have : CompleteSpace (Mr A) := (Mr_closed hA).completeSpace_coe
  have hs : Surjective (AM A) := fun y => by
    obtain ⟨x, hx, hxy⟩ := Mr_surj hA y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  obtain ⟨C, C0, hC⟩ := (AM A).exists_preimage_norm_le hs
  choose g hg1 hg2 using hC
  let u : ℕ → Mr A := fun n => Nat.rec ⟨x0, hM⟩ (fun _ v => g v) n
  have u0 : u 0 = ⟨x0, hM⟩ := rfl
  have us : ∀ n, u (n + 1) = g (u n) := fun n => rfl
  have ub : ∀ n, ‖u n‖ ≤ C ^ n * ‖x0‖ := by
    intro n; induction n with
    | zero => rw [u0, pow_zero, one_mul]; rfl
    | succ n ih =>
      rw [us]; refine (hg2 _).trans ?_
      calc _ ≤ C * (C ^ n * ‖x0‖) := by gcongr
        _ = _ := by ring
  have hx0 : 0 < ‖x0‖ := norm_pos_iff.2 h0
  have hball : ∀ᶠ ε : ℂ in 𝓝 0, ‖ε‖ < 1 / (4 * C) := by
    have := Metric.ball_mem_nhds (0:ℂ) (show 0 < 1 / (4 * C) by positivity)
    filter_upwards [this] with ε hε; simpa using hε
  filter_upwards [hball] with ε hε
  have hq : ‖ε‖ * C ≤ 1 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hε; linarith
  have hb : ∀ n, ‖ε ^ n • u n‖ ≤ (1 / 4) ^ n * ‖x0‖ := fun n => by
    rw [norm_smul, norm_pow]
    calc _ ≤ ‖ε‖ ^ n * (C ^ n * ‖x0‖) := by gcongr; exact ub n
      _ = (‖ε‖ * C) ^ n * ‖x0‖ := by ring
      _ ≤ _ := by gcongr
  have hgs : Summable fun n : ℕ => (1 / 4 : ℝ) ^ n * ‖x0‖ := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hsum : Summable fun n => ε ^ n • u n := Summable.of_norm_bounded hgs hb
  set x := ∑' n, ε ^ n • u n with hx
  have e1 : x = u 0 + ∑' n, ε ^ (n + 1) • u (n + 1) := by rw [hx, hsum.tsum_eq_zero_add]; simp
  have hsum' : Summable fun n => ε ^ (n + 1) • u (n + 1) := (summable_nat_add_iff 1).2 hsum
  have e2 : AM A x = ε • x := by
    have h1 : AM A (u 0) = 0 := Subtype.ext hk
    rw [e1, map_add, h1, zero_add, ContinuousLinearMap.map_tsum _ hsum', ← e1, hx, ← hsum.tsum_const_smul]
    refine tsum_congr fun n => ?_
    rw [map_smul, us, hg1, pow_succ', mul_smul]
  refine ⟨x, fun hx' => ?_, congrArg Subtype.val e2⟩
  have hx'' : x = 0 := Subtype.ext hx'
  rw [hx'', eq_comm] at e1
  have h2 : ‖∑' n, ε ^ (n + 1) • u (n + 1)‖ ≤ 1 / 3 * ‖x0‖ := by
    have g1 : HasSum (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1) * ‖x0‖) (1 / 3 * ‖x0‖) := by
      have := ((hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 4)).mul_right ‖x0‖
      convert! this using 1
      · funext n; ring
      · norm_num
    exact tsum_of_norm_bounded g1 fun n => hb (n + 1)
  have h3 : ‖u 0‖ = ‖∑' n, ε ^ (n + 1) • u (n + 1)‖ := by rw [eq_neg_of_add_eq_zero_left e1, norm_neg]
  have h4 : ‖u 0‖ = ‖x0‖ := rfl
  linarith

/-- otherwise `A - ε` is injective for small `ε ≠ 0` and the kernels of the powers of `A` stabilise -/
theorem punct_inj {A : E →L[ℂ] E} (hA : A.IsFredholm) (h : ∀ x ∈ Mr A, A x = 0 → x = 0) :
    (∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ x, A x = ε • x → x = 0) ∧ ∃ N, ∀ n x, (A ^ n) x = 0 → (A ^ N) x = 0 := by
  constructor
  · have : CompleteSpace (Mr A) := (Mr_closed hA).completeSpace_coe
    have hs : Surjective (AM A) := fun y => by
      obtain ⟨x, hx, hxy⟩ := Mr_surj hA y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hinj : Injective (AM A) := by
      rw [injective_iff_map_eq_zero]
      exact fun x hx => Subtype.ext (h x x.2 (congrArg Subtype.val hx))
    obtain ⟨C, C0, hC⟩ := (AM A).exists_preimage_norm_le hs
    have hb : ∀ x : Mr A, ‖x‖ ≤ C * ‖AM A x‖ := fun x => by
      obtain ⟨x', h1, h2⟩ := hC (AM A x)
      rwa [hinj h1] at h2
    have hball : ∀ᶠ ε : ℂ in 𝓝 0, ‖ε‖ < 1 / (2 * C) := by
      have := Metric.ball_mem_nhds (0:ℂ) (show 0 < 1 / (2 * C) by positivity)
      filter_upwards [this] with ε hε; simpa using hε
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with ε hε hε0 x hx
    have hε0 : ε ≠ 0 := hε0
    have hp : ∀ n : ℕ, (A ^ n) x = ε ^ n • x := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ']; change A ((A ^ n) x) = _
        rw [ih, map_smul, hx, smul_smul, pow_succ]
    have hxM : x ∈ Mr A := mem_Mr.2 fun n => ⟨(ε ^ n)⁻¹ • x, by rw [map_smul, hp, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hε0), one_smul]⟩
    have h1 := hb ⟨x, hxM⟩
    have h2 : ‖AM A ⟨x, hxM⟩‖ = ‖ε‖ * ‖x‖ := by
      rw [← norm_smul, ← hx]; rfl
    have h3 : ‖(⟨x, hxM⟩ : Mr A)‖ = ‖x‖ := rfl
    rw [h2, h3] at h1
    have h4 : C * ‖ε‖ ≤ 1 / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hε; linarith
    have h5 : C * (‖ε‖ * ‖x‖) ≤ 1 / 2 * ‖x‖ := by rw [← mul_assoc]; gcongr
    exact norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg x))
  · obtain ⟨N, hN⟩ := ker_stab hA
    have hbot : ∀ n, N ≤ n → ∀ x, A x = 0 → x ∈ (A ^ n).range → x = 0 := fun n hn x hx hxn => by
      have hm : ∀ m, N ≤ m → x ∈ (A ^ m).range := fun m hm => by
        have : x ∈ A.ker ⊓ (A ^ n).range := ⟨hx, hxn⟩
        rw [hN n hn, ← hN m hm] at this; exact this.2
      refine h x ?_ hx
      unfold Mr; rw [Submodule.mem_iInf]
      intro m
      exact range_anti A (le_max_left m N) (hm _ (le_max_right m N))
    refine ⟨N, fun n x hx => ?_⟩
    rcases le_total n N with h1 | h1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [add_comm, pow_add]; change (A ^ j) ((A ^ n) x) = 0; rw [hx, map_zero]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      induction j with
      | zero => exact hx
      | succ j ih =>
        refine ih ?_ (Nat.le_add_right _ _)
        refine hbot (N + j) (Nat.le_add_right _ _) _ ?_ ⟨x, rfl⟩
        rw [← add_assoc, pow_succ'] at hx; exact hx

end punct

end

end Tearing
