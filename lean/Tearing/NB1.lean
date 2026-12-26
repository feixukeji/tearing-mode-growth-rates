import Tearing.Util
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Multiplication operators on `L²(μ)` and fibrewise operators on `L²(ℝ × ℤ)` -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Tearing

noncomputable section

section general

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- a bounded measurable multiplier -/
def BM (m : α → ℂ) (C : ℝ) : Prop := Measurable m ∧ ∀ x, ‖m x‖ ≤ C

variable {μ}

theorem BM.nonneg {m : α → ℂ} {C : ℝ} (h : BM m C) [Nonempty α] : 0 ≤ C := (norm_nonneg _).trans (h.2 (Classical.arbitrary α))

theorem BM.memLp {m : α → ℂ} {C : ℝ} (h : BM m C) {f : α → ℂ} (hf : MemLp f 2 μ) : MemLp (fun x => m x * f x) 2 μ :=
  MemLp.of_le_mul (c := C) hf (h.1.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h.2 x) (norm_nonneg _))

theorem BM.mul {m m' : α → ℂ} {C C' : ℝ} (h : BM m C) (h' : BM m' C') : BM (fun x => m x * m' x) (C * C') :=
  ⟨h.1.mul h'.1, fun x => by rw [norm_mul]; exact mul_le_mul (h.2 x) (h'.2 x) (norm_nonneg _) ((norm_nonneg _).trans (h.2 x))⟩
theorem BM.add {m m' : α → ℂ} {C C' : ℝ} (h : BM m C) (h' : BM m' C') : BM (fun x => m x + m' x) (C + C') :=
  ⟨h.1.add h'.1, fun x => norm_add_le_of_le (h.2 x) (h'.2 x)⟩
theorem BM.const (a : ℂ) : BM (fun _ : α => a) ‖a‖ := ⟨measurable_const, fun _ => le_rfl⟩
theorem BM.smul (a : ℂ) {m : α → ℂ} {C : ℝ} (h : BM m C) : BM (fun x => a * m x) (‖a‖ * C) := (BM.const a).mul h
theorem BM.mono {m : α → ℂ} {C C' : ℝ} (h : BM m C) (hC : C ≤ C') : BM m C' := ⟨h.1, fun x => (h.2 x).trans hC⟩

variable (μ)
open Classical in
/-- multiplication by `m` on `L²(μ)` (zero if `m` is not bounded and measurable) -/
def mG (m : α → ℂ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  if h : ∃ C, 0 ≤ C ∧ BM m C then LinearMap.mkContinuous
    { toFun := fun f => (h.choose_spec.2.memLp (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (h.choose_spec.2.memLp (Lp.memLp (f + g))), MemLp.coeFn_toLp (h.choose_spec.2.memLp (Lp.memLp f)),
          MemLp.coeFn_toLp (h.choose_spec.2.memLp (Lp.memLp g)), Lp.coeFn_add f g,
          Lp.coeFn_add ((h.choose_spec.2.memLp (Lp.memLp f)).toLp _) ((h.choose_spec.2.memLp (Lp.memLp g)).toLp _)] with x a1 a2 a3 a4 a5
        rw [a1, a5, Pi.add_apply, a2, a3, a4, Pi.add_apply, mul_add]
      map_smul' := fun a f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (h.choose_spec.2.memLp (Lp.memLp (a • f))), MemLp.coeFn_toLp (h.choose_spec.2.memLp (Lp.memLp f)),
          Lp.coeFn_smul a f, Lp.coeFn_smul a ((h.choose_spec.2.memLp (Lp.memLp f)).toLp _)] with x a1 a2 a3 a4
        rw [a1, a3, RingHom.id_apply, a4, Pi.smul_apply, Pi.smul_apply, a2, smul_eq_mul, smul_eq_mul]; ring }
    h.choose fun f => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [MemLp.coeFn_toLp (h.choose_spec.2.memLp (Lp.memLp f))] with x a1
      change ‖((h.choose_spec.2.memLp (Lp.memLp f)).toLp _ : Lp ℂ 2 μ) x‖ ≤ _
      rw [a1, norm_mul]; exact mul_le_mul_of_nonneg_right (h.choose_spec.2.2 x) (norm_nonneg _)
  else 0
variable {μ}

theorem mG_ae {m : α → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : BM m C) (f : Lp ℂ 2 μ) : (mG μ m f : α → ℂ) =ᵐ[μ] fun x => m x * f x := by
  have h' : ∃ C, 0 ≤ C ∧ BM m C := ⟨C, hC, h⟩
  unfold mG; rw [dif_pos h']
  exact MemLp.coeFn_toLp (h'.choose_spec.2.memLp (Lp.memLp f))

theorem mG_norm {m : α → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : BM m C) (f : Lp ℂ 2 μ) : ‖mG μ m f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mG_ae hC h f] with x a1
  rw [a1, norm_mul]; exact mul_le_mul_of_nonneg_right (h.2 x) (norm_nonneg _)

theorem mG_opNorm {m : α → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : BM m C) : ‖mG μ m‖ ≤ C := ContinuousLinearMap.opNorm_le_bound _ hC (mG_norm hC h)

theorem mG_mul {m m' : α → ℂ} {C C' : ℝ} (hC : 0 ≤ C) (h : BM m C) (hC' : 0 ≤ C') (h' : BM m' C') (f : Lp ℂ 2 μ) :
    mG μ m (mG μ m' f) = mG μ (fun x => m x * m' x) f := by
  apply Lp.ext
  filter_upwards [mG_ae hC h (mG μ m' f), mG_ae hC' h' f, mG_ae (mul_nonneg hC hC') (h.mul h') f] with x a1 a2 a3
  rw [a1, a2, a3, mul_assoc]

theorem mG_add {m m' : α → ℂ} {C C' : ℝ} (hC : 0 ≤ C) (h : BM m C) (hC' : 0 ≤ C') (h' : BM m' C') (f : Lp ℂ 2 μ) :
    mG μ (fun x => m x + m' x) f = mG μ m f + mG μ m' f := by
  apply Lp.ext
  filter_upwards [mG_ae hC h f, mG_ae hC' h' f, mG_ae (add_nonneg hC hC') (h.add h') f, Lp.coeFn_add (mG μ m f) (mG μ m' f)] with x a1 a2 a3 a4
  rw [a3, a4, Pi.add_apply, a1, a2, add_mul]

theorem mG_const (a : ℂ) (f : Lp ℂ 2 μ) : mG μ (fun _ => a) f = a • f := by
  apply Lp.ext
  filter_upwards [mG_ae (norm_nonneg a) (BM.const a) f, Lp.coeFn_smul a f] with x a1 a2
  rw [a1, a2, Pi.smul_apply, smul_eq_mul]

theorem mG_congr {m m' : α → ℂ} (h : ∀ x, m x = m' x) : mG μ m = mG μ m' := by rw [show m = m' from funext h]

theorem mG_smul (a : ℂ) {m : α → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : BM m C) (f : Lp ℂ 2 μ) : mG μ (fun x => a * m x) f = a • mG μ m f := by
  rw [← mG_mul (norm_nonneg a) (BM.const a) hC h, mG_const]

theorem norm_sq_int (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := @L2.inner_def α ℂ ℂ _ _ μ _ _ f f
  have h1 : (‖f‖ ^ 2 : ℝ) = RCLike.re (inner ℂ f f) := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [h1, h, ← integral_re (L2.integrable_inner f f)]
  congr 1; funext x; exact inner_self_eq_norm_sq (𝕜 := ℂ) (f x)

theorem sq_intN (f : Lp ℂ 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).1 (Lp.memLp f)

/-- strong continuity of a family of multiplication operators -/
theorem mG_cont {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {S : Set X} {m : X → α → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ t ∈ S, BM (m t) C)
    (hc : ∀ x, ContinuousOn (fun t => m t x) S) (f : Lp ℂ 2 μ) : ContinuousOn (fun t => mG μ (m t) f) S := by
  intro t0 ht0
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have key : Tendsto (fun t => ‖mG μ (m t) f - mG μ (m t0) f‖ ^ 2) (𝓝[S] t0) (𝓝 0) := by
    have e : ∀ᶠ t in 𝓝[S] t0, ∫ x, ‖(m t x - m t0 x) * f x‖ ^ 2 ∂μ = ‖mG μ (m t) f - mG μ (m t0) f‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [norm_sq_int]
      refine integral_congr_ae ?_
      filter_upwards [mG_ae hC (h t ht) f, mG_ae hC (h t0 ht0) f, Lp.coeFn_sub (mG μ (m t) f) (mG μ (m t0) f)] with x a1 a2 a3
      rw [a3, Pi.sub_apply, a1, a2, sub_mul]
    refine Tendsto.congr' e ?_
    have : ∫ x, (0:ℝ) ∂μ = 0 := integral_zero _ _
    rw [← this]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (2 * C) ^ 2 * ‖f x‖ ^ 2) ?_ ?_ ((sq_intN f).const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((((h t ht).1.sub (h t0 ht0).1).aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable).norm.pow 2)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_pow]
      gcongr
      exact (norm_sub_le _ _).trans (by linarith [(h t ht).2 x, (h t0 ht0).2 x])
    · refine Eventually.of_forall fun x => ?_
      have h1 := (((hc x t0 ht0).tendsto.sub_const (m t0 x)).mul_const (f x)).norm.pow 2
      simpa using h1
  have := key.sqrt
  simpa [Real.sqrt_sq] using this

/-- norm differentiability of a family of multiplication operators from a uniform second order estimate -/
theorem mG_deriv {m m' : ℝ → α → ℂ} {C K δ : ℝ} (t0 : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hδ : 0 < δ) (h : ∀ t, |t - t0| ≤ δ → BM (m t) C) (h' : BM (m' t0) C)
    (hd : ∀ t, |t - t0| ≤ δ → ∀ x, ‖m t x - m t0 x - (t - t0 : ℝ) * m' t0 x‖ ≤ K * (t - t0) ^ 2) :
    HasDerivAt (fun t => mG μ (m t)) (mG μ (m' t0)) t0 := by
  rw [hasDerivAt_iff_isLittleO]
  have hO : (fun t => mG μ (m t) - mG μ (m t0) - (t - t0) • mG μ (m' t0)) =O[𝓝 t0] fun t => (t - t0) ^ 2 := by
    refine Asymptotics.IsBigO.of_bound K ?_
    have : ∀ᶠ t in 𝓝 t0, |t - t0| ≤ δ := by
      have := Metric.closedBall_mem_nhds t0 hδ
      filter_upwards [this] with t ht; rwa [Metric.mem_closedBall, Real.dist_eq] at ht
    filter_upwards [this] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg (t - t0))]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have e : (mG μ (m t) - mG μ (m t0) - (t - t0) • mG μ (m' t0)) f = mG μ (m t) f - mG μ (m t0) f - ((t - t0 : ℝ) : ℂ) • mG μ (m' t0) f := by
      rw [Complex.coe_smul]; rfl
    rw [e]
    filter_upwards [mG_ae hC (h t ht) f, mG_ae hC (h t0 (by simp [hδ.le])) f, mG_ae hC h' f, Lp.coeFn_sub (mG μ (m t) f) (mG μ (m t0) f),
      Lp.coeFn_sub (mG μ (m t) f - mG μ (m t0) f) (((t - t0 : ℝ) : ℂ) • mG μ (m' t0) f), Lp.coeFn_smul ((t - t0 : ℝ) : ℂ) (mG μ (m' t0) f)] with x a1 a2 a3 a4 a5 a6
    rw [a5, Pi.sub_apply, a4, Pi.sub_apply, a6, Pi.smul_apply, a1, a2, a3, smul_eq_mul]
    have e2 : m t x * f x - m t0 x * f x - ((t - t0 : ℝ) : ℂ) * (m' t0 x * f x) = (m t x - m t0 x - ((t - t0 : ℝ) : ℂ) * m' t0 x) * f x := by ring
    rw [e2, norm_mul]; gcongr; exact hd t ht x
  refine hO.trans_isLittleO ?_
  have : (fun t : ℝ => (t - t0) ^ 2) =o[𝓝 t0] fun t => (t - t0) ^ 1 := by
    have h1 : Tendsto (fun t : ℝ => t - t0) (𝓝 t0) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
    exact (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) one_lt_two).comp_tendsto h1
  simpa using this

end general

/-! ### `L²(ℝ × ℤ)` -/

/-- the measure `dξ ⊗ (counting measure)` on `ℝ × ℤ` -/
abbrev μZ : Measure (ℝ × ℤ) := (volume : Measure ℝ).prod Measure.count
abbrev LG := Lp ℂ 2 μZ
abbrev LR := Lp ℂ 2 (volume : Measure ℝ)

theorem lint_G {f : ℝ × ℤ → ℝ≥0∞} (hf : AEMeasurable f μZ) : ∫⁻ p, f p ∂μZ = ∑' n : ℤ, ∫⁻ ξ, f (ξ, n) := by
  rw [lintegral_prod_symm f hf, lintegral_count]

/-- an a.e. statement on `ℝ × ℤ` is an a.e. statement on every fibre -/
theorem ae_G {p : ℝ × ℤ → Prop} : (∀ᵐ x ∂μZ, p x) ↔ ∀ n : ℤ, ∀ᵐ ξ : ℝ, p (ξ, n) := by
  constructor
  · intro h n
    have h1 := Measure.ae_ae_of_ae_prod h
    filter_upwards [h1] with ξ hξ
    have h2 : ∀ᵐ m : ℤ ∂Measure.count, p (ξ, m) := hξ
    rw [ae_iff, Measure.count_eq_zero_iff] at h2
    by_contra hc
    have : n ∈ {m : ℤ | ¬ p (ξ, m)} := hc
    rw [h2] at this; exact this
  · intro h
    rw [ae_iff]
    obtain ⟨t, ht⟩ : ∃ t : ℤ → Set ℝ, ∀ n, {ξ | ¬ p (ξ, n)} ⊆ t n ∧ MeasurableSet (t n) ∧ volume (t n) = 0 :=
      ⟨fun n => toMeasurable volume {ξ | ¬ p (ξ, n)}, fun n => ⟨subset_toMeasurable _ _, measurableSet_toMeasurable _ _, by rw [measure_toMeasurable]; exact h n⟩⟩
    refine measure_mono_null (t := ⋃ n : ℤ, t n ×ˢ {n}) ?_ (measure_iUnion_null fun n => ?_)
    · rintro ⟨ξ, n⟩ hx; exact mem_iUnion.2 ⟨n, (ht n).1 hx, rfl⟩
    · rw [Measure.prod_prod, (ht n).2.2, zero_mul]

theorem fib_meas {f : ℝ × ℤ → ℂ} (hf : AEStronglyMeasurable f μZ) (n : ℤ) : AEStronglyMeasurable (fun ξ => f (ξ, n)) volume := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨fun ξ => g (ξ, n), hg.comp_measurable (measurable_id.prodMk measurable_const), ae_G.1 hfg n⟩

theorem fib_lint {f : ℝ × ℤ → ℂ} (hf : AEStronglyMeasurable f μZ) : ∫⁻ p, ‖f p‖ₑ ^ 2 ∂μZ = ∑' n : ℤ, ∫⁻ ξ, ‖f (ξ, n)‖ₑ ^ 2 :=
  lint_G (hf.enorm.pow_const 2)

theorem eL2 {β : Type*} [MeasurableSpace β] {ν : Measure β} (f : β → ℂ) (hf : AEStronglyMeasurable f ν) : MemLp f 2 ν ↔ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν < ∞ := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hf]; simp

theorem fib_memLp {f : ℝ × ℤ → ℂ} (hf : MemLp f 2 μZ) (n : ℤ) : MemLp (fun ξ => f (ξ, n)) 2 volume := by
  have hm := hf.aestronglyMeasurable
  rw [eL2 _ (fib_meas hm n)]
  rw [eL2 _ hm, fib_lint hm] at hf
  exact lt_of_le_of_lt (ENNReal.le_tsum (f := fun n : ℤ => ∫⁻ ξ, ‖f (ξ, n)‖ₑ ^ 2) n) hf

theorem nsq {β : Type*} [MeasurableSpace β] {ν : Measure β} (f : Lp ℂ 2 ν) : ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  rw [norm_sq_int, ofReal_integral_eq_lintegral_ofReal (sq_intN f) (Eventually.of_forall fun x => sq_nonneg _)]
  congr 1; funext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- the fibre over `n` -/
def slice (n : ℤ) : LG →L[ℂ] LR := LinearMap.mkContinuous
  { toFun := fun f => (fib_memLp (Lp.memLp f) n).toLp _
    map_add' := fun f g => by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (fib_memLp (Lp.memLp (f + g)) n), MemLp.coeFn_toLp (fib_memLp (Lp.memLp f) n), MemLp.coeFn_toLp (fib_memLp (Lp.memLp g) n),
        ae_G.1 (Lp.coeFn_add f g) n, Lp.coeFn_add ((fib_memLp (Lp.memLp f) n).toLp _) ((fib_memLp (Lp.memLp g) n).toLp _)] with x a1 a2 a3 a4 a5
      rw [a1, a5, Pi.add_apply, a2, a3, a4, Pi.add_apply]
    map_smul' := fun a f => by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (fib_memLp (Lp.memLp (a • f)) n), MemLp.coeFn_toLp (fib_memLp (Lp.memLp f) n), ae_G.1 (Lp.coeFn_smul a f) n,
        Lp.coeFn_smul a ((fib_memLp (Lp.memLp f) n).toLp _)] with x a1 a2 a3 a4
      rw [a1, a3, RingHom.id_apply, a4, Pi.smul_apply, Pi.smul_apply, a2] }
  1 fun f => by
    have h1 : ENNReal.ofReal (‖(fib_memLp (Lp.memLp f) n).toLp _‖ ^ 2) ≤ ENNReal.ofReal (‖f‖ ^ 2) := by
      rw [nsq, nsq, fib_lint (Lp.memLp f).aestronglyMeasurable]
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (ENNReal.le_tsum (f := fun n : ℤ => ∫⁻ ξ, ‖f (ξ, n)‖ₑ ^ 2) n)
      filter_upwards [MemLp.coeFn_toLp (fib_memLp (Lp.memLp f) n)] with x a1
      rw [a1]
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h1)

theorem slice_ae (n : ℤ) (f : LG) : (slice n f : ℝ → ℂ) =ᵐ[volume] fun ξ => f (ξ, n) := MemLp.coeFn_toLp (fib_memLp (Lp.memLp f) n)

theorem slice_ext {f g : LG} (h : ∀ n, slice n f = slice n g) : f = g := by
  apply Lp.ext
  rw [EventuallyEq, ae_G]
  intro n
  filter_upwards [slice_ae n f, slice_ae n g] with x a1 a2
  rw [← a1, ← a2, h n]

theorem slice_nsq (f : LG) : ENNReal.ofReal (‖f‖ ^ 2) = ∑' n : ℤ, ENNReal.ofReal (‖slice n f‖ ^ 2) := by
  rw [nsq, fib_lint (Lp.memLp f).aestronglyMeasurable]
  refine tsum_congr fun n => ?_
  rw [nsq]
  refine lintegral_congr_ae ?_
  filter_upwards [slice_ae n f] with x a1; rw [a1]

/-- gluing fibres -/
theorem glue_memLp (g : ℤ → LR) (h : ∑' n : ℤ, ENNReal.ofReal (‖g n‖ ^ 2) < ∞) : MemLp (fun p : ℝ × ℤ => g p.2 p.1) 2 μZ := by
  have hm : Measurable (fun p : ℝ × ℤ => g p.2 p.1) := measurable_from_prod_countable_left fun n => (Lp.stronglyMeasurable (g n)).measurable
  rw [eL2 _ hm.aestronglyMeasurable, fib_lint hm.aestronglyMeasurable]
  refine lt_of_le_of_lt (le_of_eq (tsum_congr fun n => ?_)) h
  rw [nsq]

theorem lift_key (A : LR →L[ℂ] LR) (f : LG) : ∑' n : ℤ, ENNReal.ofReal (‖A (slice n f)‖ ^ 2) ≤ ENNReal.ofReal ((‖A‖ * ‖f‖) ^ 2) := by
  rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), slice_nsq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (by gcongr; exact A.le_opNorm _)

/-- a bounded operator on `L²(ℝ)` acting on every fibre, as a function -/
def liftF (A : LR →L[ℂ] LR) (f : LG) : LG := (glue_memLp (fun n => A (slice n f)) (lt_of_le_of_lt (lift_key A f) ENNReal.ofReal_lt_top)).toLp _

theorem slice_liftF (A : LR →L[ℂ] LR) (n : ℤ) (f : LG) : slice n (liftF A f) = A (slice n f) := by
  apply Lp.ext
  have h : (liftF A f : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p : ℝ × ℤ => (A (slice p.2 f)) p.1 := MemLp.coeFn_toLp _
  filter_upwards [slice_ae n (liftF A f), ae_G.1 h n] with x a1 a2
  rw [a1, a2]

/-- a bounded operator on `L²(ℝ)` acting on every fibre -/
def lift (A : LR →L[ℂ] LR) : LG →L[ℂ] LG := LinearMap.mkContinuous
  { toFun := liftF A
    map_add' := fun f g => slice_ext fun n => by simp only [slice_liftF, map_add]
    map_smul' := fun a f => slice_ext fun n => by simp only [slice_liftF, map_smul, RingHom.id_apply] }
  ‖A‖ fun f => by
    have h1 : ENNReal.ofReal (‖liftF A f‖ ^ 2) ≤ ENNReal.ofReal ((‖A‖ * ‖f‖) ^ 2) := by
      rw [slice_nsq]; simp only [slice_liftF]; exact lift_key A f
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h1)

theorem slice_lift (A : LR →L[ℂ] LR) (n : ℤ) (f : LG) : slice n (lift A f) = A (slice n f) := slice_liftF A n f

theorem slice_mG {m : ℝ × ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : BM m C) (n : ℤ) (f : LG) : slice n (mG μZ m f) = mG volume (fun ξ => m (ξ, n)) (slice n f) := by
  apply Lp.ext
  have h' : BM (fun ξ => m (ξ, n)) C := ⟨h.1.comp (measurable_id.prodMk measurable_const), fun ξ => h.2 _⟩
  filter_upwards [slice_ae n (mG μZ m f), ae_G.1 (mG_ae hC h f) n, mG_ae hC h' (slice n f), slice_ae n f] with x a1 a2 a3 a4
  rw [a1, a2, a3, a4]

end

end Tearing
