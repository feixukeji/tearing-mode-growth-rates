import Tearing.H1
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Multiplication operators and compactness -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

/-- a real function that is measurable and bounded on the half-line -/
structure BddM (m : ℝ → ℝ) : Prop where
  meas : AEStronglyMeasurable m μp
  bdd : ∃ K, ∀ x > 0, |m x| ≤ K

theorem BddM.of_continuous {m : ℝ → ℝ} (h : Continuous m) (hb : ∃ K, ∀ x > 0, |m x| ≤ K) : BddM m :=
  ⟨h.aestronglyMeasurable, hb⟩

theorem memLp_mul {m : ℝ → ℝ} (hm : BddM m) {g : ℝ → ℂ} (hg : MemLp g 2 μp) :
    MemLp (fun x => (m x : ℂ) * g x) 2 μp := by
  obtain ⟨K, hK⟩ := hm.bdd
  refine MemLp.of_le_mul (c := K) hg
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm.meas).mul hg.aestronglyMeasurable) ?_
  refine ae_μp fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hK x hx) (norm_nonneg _)

theorem L2.norm_le_of_ae {f g : L2} {K : ℝ} (hK : 0 ≤ K) (h : ∀ᵐ x ∂μp, ‖f x‖ ≤ K * ‖g x‖) :
    ‖f‖ ≤ K * ‖g‖ := Lp.norm_le_mul_norm_of_ae_le_mul h

theorem L2.norm_le_add {f g h : L2} {a : ℝ} (ha : 0 ≤ a)
    (H : ∀ᵐ x ∂μp, ‖f x‖ ≤ a * ‖g x‖ + ‖h x‖) : ‖f‖ ≤ a * ‖g‖ + ‖h‖ := by
  have mg : MemLp (fun x => a * ‖g x‖) 2 μp := (L2.memLp g).norm.const_mul a
  have mh : MemLp (fun x => ‖h x‖) 2 μp := (L2.memLp h).norm
  have h1 : eLpNorm f 2 μp ≤ eLpNorm (fun x => a * ‖g x‖) 2 μp + eLpNorm (fun x => ‖h x‖) 2 μp := by
    refine le_trans (eLpNorm_mono_ae (g := fun x => a * ‖g x‖ + ‖h x‖)
      (L2.memLp f).aestronglyMeasurable ?_) (eLpNorm_add_le (by norm_num))
    filter_upwards [H] with x hx
    rwa [Real.norm_of_nonneg (by positivity)]
  have h2 : eLpNorm (fun x => a * ‖g x‖) 2 μp = ENNReal.ofReal a * eLpNorm g 2 μp := by
    have := eLpNorm_const_smul a (fun x => ‖g x‖) 2 μp
    rw [eLpNorm_norm _ (L2.memLp g).aestronglyMeasurable] at this
    rw [← Real.enorm_of_nonneg ha]
    exact this
  rw [h2, eLpNorm_norm _ (L2.memLp h).aestronglyMeasurable] at h1
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def]
  have fg := (L2.memLp g).eLpNorm_ne_top
  have fh := (L2.memLp h).eLpNorm_ne_top
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top fg, fh⟩)
    h1).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fg) fh, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha]

open Classical in
/-- multiplication by `m` on `L²(0,∞)` (zero if `m` is not bounded and measurable) -/
def mulL (m : ℝ → ℝ) : L2 →L[ℂ] L2 :=
  if hm : BddM m then
    LinearMap.mkContinuous
      { toFun := fun g => (memLp_mul hm (L2.memLp g)).toLp _
        map_add' := fun g h => by
          apply Lp.ext
          filter_upwards [(memLp_mul hm (L2.memLp (g + h))).coeFn_toLp,
            Lp.coeFn_add ((memLp_mul hm (L2.memLp g)).toLp _) ((memLp_mul hm (L2.memLp h)).toLp _),
            (memLp_mul hm (L2.memLp g)).coeFn_toLp, (memLp_mul hm (L2.memLp h)).coeFn_toLp,
            Lp.coeFn_add g h] with x a b c d e
          rw [a, b, Pi.add_apply, c, d, e, Pi.add_apply]; ring
        map_smul' := fun a g => by
          apply Lp.ext
          filter_upwards [(memLp_mul hm (L2.memLp (a • g))).coeFn_toLp,
            Lp.coeFn_smul a ((memLp_mul hm (L2.memLp g)).toLp _),
            (memLp_mul hm (L2.memLp g)).coeFn_toLp,
            Lp.coeFn_smul a g] with x h1 h2 h3 h4
          rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul]; ring }
      (|hm.bdd.choose|) (fun g => by
        apply L2.norm_le_of_ae (abs_nonneg _)
        filter_upwards [(memLp_mul hm (L2.memLp g)).coeFn_toLp, ae_μp_pos] with x hx h0
        change ‖((memLp_mul hm (L2.memLp g)).toLp _ : L2) x‖ ≤ _
        rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hm.bdd.choose_spec x h0).trans (le_abs_self _))
          (norm_nonneg _))
  else 0

theorem mulL_ae {m : ℝ → ℝ} (hm : BddM m) (g : L2) :
    (mulL m g : ℝ → ℂ) =ᵐ[μp] fun x => (m x : ℂ) * g x := by
  unfold mulL; rw [dif_pos hm]
  exact (memLp_mul hm (L2.memLp g)).coeFn_toLp

theorem mulL_norm_le {m : ℝ → ℝ} (hm : BddM m) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x > 0, |m x| ≤ K)
    (g : L2) : ‖mulL m g‖ ≤ K * ‖g‖ := by
  apply L2.norm_le_of_ae hK0
  filter_upwards [mulL_ae hm g, ae_μp_pos] with x hx h0
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hK x h0) (norm_nonneg _)

/-- the inner product of `L²` as an integral `∫ g ḡ'` -/
theorem L2.inner_eq (f g : L2) : ⟪f, g⟫_ℂ = ∫ x in Ioi (0:ℝ), g x * conj (f x) := by
  rw [L2.inner_def]; congr 1

theorem mulL_symm {m : ℝ → ℝ} (hm : BddM m) (f g : L2) : ⟪mulL m f, g⟫_ℂ = ⟪f, mulL m g⟫_ℂ := by
  rw [L2.inner_eq, L2.inner_eq]
  apply integral_congr_ae
  filter_upwards [mulL_ae hm f, mulL_ae hm g] with x a b
  rw [a, b, map_mul, Complex.conj_ofReal]; ring

/-! ### Compactness of decaying multipliers `H¹ → L²` -/

theorem isCompact_smulRight (l : H1 →L[ℂ] ℂ) (e : L2) :
    IsCompactOperator (l.smulRight e) := by
  have h1 : IsCompactOperator l := isCompactOperator_of_locallyCompactSpace_dom l
  exact h1.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ e)

theorem isCompactOperator_sum {ι : Type*} (s : Finset ι) (T : ι → H1 →L[ℂ] L2)
    (h : ∀ i ∈ s, IsCompactOperator (T i)) : IsCompactOperator (∑ i ∈ s, T i : H1 →L[ℂ] L2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : H1 → L2))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

set_option maxHeartbeats 1000000 in
/-- Multiplication by a function that tends to zero at infinity is compact from `H¹` to `L²`. -/
theorem compact_mul {m : ℝ → ℝ} (hm : BddM m) (h0 : Tendsto m atTop (𝓝 0)) :
    IsCompactOperator ((mulL m).comp H1.toL2) := by
  obtain ⟨K, hK⟩ := hm.bdd
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 1 one_pos)
  -- finite rank approximations
  let cell : ℕ → ℕ → Set ℝ := fun n j => Ico ((j:ℝ) / (n+1)^2) (((j:ℝ)+1) / (n+1)^2)
  have hcm : ∀ n j, MeasurableSet (cell n j) := fun n j => measurableSet_Ico
  have he : ∀ n j, MemLp ((cell n j).indicator fun x => (m x : ℂ)) 2 μp := by
    intro n j
    have h1 : MemLp ((cell n j).indicator fun _ => (1:ℂ)) 2 μp :=
      memLp_indicator_const 2 (hcm n j).nullMeasurableSet 1 (Or.inr (by
        refine ne_of_lt ((Measure.restrict_apply_le _ _).trans_lt ?_)
        simp [cell]))
    refine (memLp_mul hm h1).ae_eq (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ cell n j <;> simp [hx]
  let e : ℕ → ℕ → L2 := fun n j => (he n j).toLp _
  let T : ℕ → H1 →L[ℂ] L2 := fun n =>
    ∑ j ∈ Finset.range ((n+1)^3), (H1.ev ((j:ℝ) / ((n:ℝ)+1)^2)).smulRight (e n j)
  have hTc : ∀ n, IsCompactOperator (T n) := fun n =>
    isCompactOperator_sum _ _ fun j _ => isCompact_smulRight _ _
  -- pointwise description
  have hT : ∀ n (u : H1), ∀ᵐ x ∂μp, T n u x =
      ∑ j ∈ Finset.range ((n+1)^3), H1.f u ((j:ℝ) / (n+1)^2) *
        (cell n j).indicator (fun x => (m x : ℂ)) x := by
    intro n u
    have h1 : T n u = ∑ j ∈ Finset.range ((n+1)^3), H1.f u ((j:ℝ) / (n+1)^2) • e n j := by
      simp [T]
    rw [h1]
    have h2 := Lp.coeFn_finsetSum (Finset.range ((n+1)^3))
      (fun j => H1.f u ((j:ℝ) / (n+1)^2) • e n j) (μ := μp) (p := 2)
    have h3 : ∀ᵐ x ∂μp, ∀ j : ℕ, (H1.f u ((j:ℝ) / (n+1)^2) • e n j : L2) x =
        H1.f u ((j:ℝ) / (n+1)^2) * (cell n j).indicator (fun x => (m x : ℂ)) x := by
      rw [ae_all_iff]; intro j
      filter_upwards [Lp.coeFn_smul (H1.f u ((j:ℝ) / (n+1)^2)) (e n j), (he n j).coeFn_toLp] with x a b
      rw [a, Pi.smul_apply, smul_eq_mul]; congr 1
    filter_upwards [h2, h3] with x a b
    rw [a, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => b j
  -- error bound
  have herr : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ u : H1, ∀ᵐ x ∂μp,
      ‖mulL m (H1.toL2 u) x - T n u x‖ ≤ δ * ‖H1.toL2 u x‖ +
        (Ioc (0:ℝ) (n+1)).indicator (fun _ => K / (n+1) * ‖u‖) x := by
    intro δ hδ
    obtain ⟨R, hR⟩ := eventually_atTop.1 (h0.eventually (Metric.ball_mem_nhds 0 hδ))
    obtain ⟨N, hN⟩ := exists_nat_ge R
    filter_upwards [eventually_ge_atTop N] with n hn u
    have hn1 : (0:ℝ) < n + 1 := by positivity
    filter_upwards [hT n u, mulL_ae hm (H1.toL2 u), H1.ae_eq u, ae_μp_pos] with x h1 h2 h3 hx
    rw [h1, h2, h3]
    rcases lt_or_ge x (n+1) with hxn | hxn
    · -- `x` lies in exactly one cell
      set j := ⌊x * (n+1)^2⌋₊ with hj
      have hx2 : 0 ≤ x * (n+1)^2 := by positivity
      have hjl := Nat.floor_le hx2
      have hju := Nat.lt_floor_add_one (x * (n+1)^2)
      rw [← hj] at hjl hju
      have hjr : j ∈ Finset.range ((n+1)^3) := by
        rw [Finset.mem_range, hj, Nat.floor_lt hx2]
        push_cast
        calc x * ((n:ℝ)+1)^2 < ((n:ℝ)+1) * ((n:ℝ)+1)^2 := by gcongr
          _ = ((n:ℝ)+1)^3 := by ring
      have hxc : x ∈ cell n j := ⟨by rw [div_le_iff₀ (by positivity)]; exact hjl,
        by rw [lt_div_iff₀ (by positivity)]; exact hju⟩
      have huniq : ∀ i ∈ Finset.range ((n+1)^3), i ≠ j → H1.f u ((i:ℝ) / (n+1)^2) *
          (cell n i).indicator (fun x => (m x : ℂ)) x = 0 := by
        intro i _ hij
        have : x ∉ cell n i := by
          rintro ⟨a, b⟩
          rw [div_le_iff₀ (by positivity)] at a
          rw [lt_div_iff₀ (by positivity)] at b
          apply hij
          rw [hj]; symm
          rw [Nat.floor_eq_iff hx2]; exact ⟨a, b⟩
        rw [indicator_of_notMem this, mul_zero]
      rw [Finset.sum_eq_single_of_mem j hjr huniq, indicator_of_mem hxc,
        indicator_of_mem (⟨hx, hxn.le⟩ : x ∈ Ioc (0:ℝ) (n+1))]
      have h4 : ‖H1.f u x - H1.f u ((j:ℝ) / (n+1)^2)‖ ≤ 1 / (n+1) * ‖u‖ := by
        have hd := H1.f_sub_le u (x := (j:ℝ) / (n+1)^2) (y := x) (by positivity) hxc.1
        have h5 : √(x - (j:ℝ) / (n+1)^2) ≤ 1 / (n+1) := by
          rw [Real.sqrt_le_left (by positivity)]
          have := hxc.2
          rw [add_div] at this
          rw [div_pow, one_pow]; linarith
        have h6 : ‖H1.d u‖ ≤ ‖u‖ := by
          apply le_of_sq_le_sq _ (norm_nonneg _)
          rw [H1.norm_sq]; linarith [sq_nonneg ‖H1.toL2 u‖]
        exact hd.trans (by gcongr)
      have h7 : (m x : ℂ) * H1.f u x - H1.f u ((j:ℝ) / (n+1)^2) * m x =
          m x * (H1.f u x - H1.f u ((j:ℝ) / (n+1)^2)) := by ring
      rw [h7, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |m x| * _ ≤ K * (1 / (n+1) * ‖u‖) := by gcongr; exact hK x hx
        _ = 0 + K / (n+1) * ‖u‖ := by ring
        _ ≤ _ := by gcongr; positivity
    · have hz : ∑ j ∈ Finset.range ((n+1)^3), H1.f u ((j:ℝ) / (n+1)^2) *
          (cell n j).indicator (fun x => (m x : ℂ)) x = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have : x ∉ cell n i := by
          rintro ⟨a, b⟩
          rw [lt_div_iff₀ (by positivity)] at b
          have h8 : ((i:ℝ) + 1) ≤ (n+1)^3 := by
            exact_mod_cast Finset.mem_range.1 hi
          have : (n+1:ℝ) * (n+1)^2 ≤ x * (n+1)^2 := by gcongr
          nlinarith
        rw [indicator_of_notMem this, mul_zero]
      rw [hz, sub_zero, norm_mul, Complex.norm_real]
      have h9 : ‖m x‖ ≤ δ := by
        have := hR x (hN.trans (by
          have : (N:ℝ) ≤ n := by exact_mod_cast hn
          linarith))
        rw [Real.norm_eq_abs, ← Real.dist_0_eq_abs]; exact le_of_lt this
      have h10 : 0 ≤ (Ioc (0:ℝ) (n+1)).indicator (fun _ => K / (n+1) * ‖u‖) x :=
        indicator_nonneg (fun _ _ => by positivity) _
      calc ‖m x‖ * ‖H1.f u x‖ ≤ δ * ‖H1.f u x‖ := by gcongr
        _ ≤ _ := by linarith
  -- operator norm convergence
  refine isCompactOperator_of_tendsto (F := T) (l := atTop) ?_ (Eventually.of_forall hTc)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2 : ∀ᶠ n : ℕ in atTop, K / √(n+1) < ε / 4 := by
    have : Tendsto (fun n : ℕ => K / √((n:ℝ)+1)) atTop (𝓝 0) := by
      apply Tendsto.div_atTop tendsto_const_nhds
      exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [herr (ε/4) (by positivity), h2] with n h3 h4
  rw [Real.dist_eq, sub_zero, abs_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (M := ε/2) (by positivity) ?_)
    (half_lt_self hε)
  intro u
  have hn1 : (0:ℝ) < n + 1 := by positivity
  have hind : MemLp ((Ioc (0:ℝ) (n+1)).indicator fun _ => ((K / (n+1) * ‖u‖ : ℝ) : ℂ)) 2 μp :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _ (Or.inr (by
      refine ne_of_lt ((Measure.restrict_apply_le _ _).trans_lt ?_); simp))
  set g : L2 := hind.toLp _ with hg
  have hgn : ‖g‖ ≤ K / √(n+1) * ‖u‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [L2.norm_sq]
    have : ∫ x in Ioi (0:ℝ), ‖g x‖ ^ 2 =
        ∫ x in Ioi (0:ℝ), (Ioc (0:ℝ) (n+1)).indicator (fun _ => (K / (n+1) * ‖u‖) ^ 2) x := by
      apply integral_congr_ae
      filter_upwards [hind.coeFn_toLp] with x hx
      rw [hg, hx]
      by_cases h : x ∈ Ioc (0:ℝ) (n+1)
      · rw [indicator_of_mem h, indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
    rw [this, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 (Ioc_sub' (b := (n:ℝ)+1) le_rfl), setIntegral_const]
    simp only [Real.volume_real_Ioc, sub_zero, smul_eq_mul]
    rw [max_eq_left hn1.le, mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt hn1.le]
    apply le_of_eq; field_simp
  have hA : ‖(T n - (mulL m).comp H1.toL2) u‖ ≤ ε / 4 * ‖H1.toL2 u‖ + ‖g‖ := by
    apply L2.norm_le_add (by positivity)
    have e1 : (T n - (mulL m).comp H1.toL2) u = T n u - mulL m (H1.toL2 u) := rfl
    rw [e1]
    filter_upwards [h3 u, Lp.coeFn_sub (T n u) (mulL m (H1.toL2 u)), hind.coeFn_toLp] with x a b c
    rw [b, Pi.sub_apply, norm_sub_rev, hg, c]
    refine a.trans (le_of_eq ?_)
    congr 1
    by_cases h : x ∈ Ioc (0:ℝ) (n+1)
    · rw [indicator_of_mem h, indicator_of_mem h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]
  have h6 : ‖H1.toL2 u‖ ≤ ‖u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [H1.norm_sq]; linarith [sq_nonneg ‖H1.d u‖]
  calc _ ≤ ε / 4 * ‖u‖ + ε / 4 * ‖u‖ := by
        refine hA.trans (add_le_add (by gcongr) (hgn.trans (by gcongr)))
    _ = ε / 2 * ‖u‖ := by ring

end

end Tearing
