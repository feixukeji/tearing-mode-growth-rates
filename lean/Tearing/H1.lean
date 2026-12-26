import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Tearing.Util

/-!
# The Sobolev space `H¹(0,∞)` of complex valued functions

`H1` is the closed subspace of `L²(0,∞) × L²(0,∞)` of the pairs `(u, u')` for which `u` is
(almost everywhere) the function `x ↦ c + ∫₀ˣ u'`, i.e. absolutely continuous with derivative `u'`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

/-- Lebesgue measure on the half-line. -/
abbrev μp : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

/-- Complex `L²(0,∞)`. -/
abbrev L2 := Lp ℂ 2 μp

theorem ae_μp {p : ℝ → Prop} (h : ∀ x > 0, p x) : ∀ᵐ x ∂μp, p x :=
  (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall h)

theorem ae_μp_pos : ∀ᵐ x ∂μp, 0 < x := ae_μp fun _ h => h

theorem sub_ae {s t : Set ℝ} {μ : Measure ℝ} (h : s ⊆ t) : s ≤ᵐ[μ] t :=
  Eventually.of_forall fun _ hx => h hx

theorem Ioc_sub' {a b : ℝ} (ha : 0 ≤ a) : Ioc a b ⊆ Ioi 0 := fun _ h => lt_of_le_of_lt ha h.1

theorem notMem_Ioc {a b x : ℝ} (h : b < x) : x ∉ Ioc a b := fun h' => not_le.2 h h'.2

theorem Ioc_sub {x : ℝ} : Ioc (0 : ℝ) x ⊆ Ioi 0 := fun _ h => h.1

theorem memLp_Ioc {f : ℝ → ℂ} (hf : MemLp f 2 μp) {a b : ℝ} (ha : 0 ≤ a) :
    MemLp f 2 (volume.restrict (Ioc a b)) :=
  hf.mono_measure (Measure.restrict_mono (Ioc_sub' ha) le_rfl)

theorem intInt_of_memLp {f : ℝ → ℂ} (hf : MemLp f 2 μp) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable f volume a b := by
  constructor
  · exact (memLp_Ioc hf ha).integrable (by norm_num)
  · exact (memLp_Ioc hf hb).integrable (by norm_num)

theorem intInt_conj {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => conj (f x)) volume a b := by
  constructor
  · exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf.1
  · exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf.2

/-- squared `L²` norm as an integral -/
theorem L2.norm_sq (f : L2) : ‖f‖ ^ 2 = ∫ x in Ioi (0:ℝ), ‖f x‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : (∫ a in Ioi (0:ℝ), (⟪f a, f a⟫_ℂ)) = ((∫ x in Ioi (0:ℝ), ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1; ext x
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h2] at h
  have h' := congrArg Complex.re h
  norm_cast at h'

/-- Cauchy–Schwarz on a finite interval -/
theorem norm_integral_le_sqrt {f : ℝ → ℂ} (hf : MemLp f 2 μp) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ‖∫ t in a..b, f t‖ ≤ √(b - a) * √(∫ x in Ioi (0:ℝ), ‖f x‖ ^ 2) := by
  have h1 : ‖∫ t in a..b, f t‖ ≤ ∫ t in Ioc a b, ‖f t‖ := by
    rw [intervalIntegral.integral_of_le hab]; exact norm_integral_le_integral_norm _
  have hm := (memLp_Ioc hf ha (b := b)).norm
  have h2 : (∫ t in Ioc a b, ‖f t‖) ≤ √(b - a) * √(∫ t in Ioc a b, ‖f t‖ ^ 2) := by
    have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioc a b))
      (p := 2) (q := 2) (by constructor <;> norm_num) (f := fun _ => (1:ℝ)) (g := fun t => ‖f t‖)
      (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall fun _ => norm_nonneg _)
      (memLp_const 1) (by simpa using hm)
    simp only [one_mul, Real.one_rpow] at this
    refine this.trans (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    congr 2
    · simp [hab]
    · norm_num
  have h3 : (∫ t in Ioc a b, ‖f t‖ ^ 2) ≤ ∫ x in Ioi (0:ℝ), ‖f x‖ ^ 2 := by
    apply setIntegral_mono_set
    · exact hf.norm.integrable_sq
    · exact Eventually.of_forall fun _ => sq_nonneg _
    · exact sub_ae (Ioc_sub' ha)
  exact h1.trans (h2.trans (by gcongr))

theorem prim_mul_aux {u v : ℝ → ℂ} {X : ℝ} (hX : 0 ≤ X) (hu : IntervalIntegrable u volume 0 X)
    (hv : IntervalIntegrable v volume 0 X) :
    (∫ t in (0:ℝ)..X, u t) * (∫ t in (0:ℝ)..X, v t) =
      ∫ x in (0:ℝ)..X, (u x * (∫ t in (0:ℝ)..x, v t) + (∫ t in (0:ℝ)..x, u t) * v x) := by
  set ν : Measure ℝ := volume.restrict (Ioc 0 X) with hν
  have iu : Integrable u ν := (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).1 hu
  have iv : Integrable v ν := (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).1 hv
  have if_ : Integrable (fun p : ℝ × ℝ => u p.1 * v p.2) (ν.prod ν) := iu.mul_prod iv
  set S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1} with hS
  have mS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have key : ∫ p, u p.1 * v p.2 ∂(ν.prod ν) =
      ∫ p, S.indicator (fun p : ℝ × ℝ => u p.1 * v p.2) p ∂(ν.prod ν) +
      ∫ p, Sᶜ.indicator (fun p : ℝ × ℝ => u p.1 * v p.2) p ∂(ν.prod ν) := by
    rw [← integral_add (if_.indicator mS) (if_.indicator mS.compl)]
    congr 1; ext p
    exact (congrFun (Set.indicator_self_add_compl S (fun p : ℝ × ℝ => u p.1 * v p.2)) p).symm
  have e1 : ∫ p, S.indicator (fun p : ℝ × ℝ => u p.1 * v p.2) p ∂(ν.prod ν) =
      ∫ x in Ioc 0 X, u x * ∫ t in (0:ℝ)..x, v t := by
    rw [integral_prod _ (if_.indicator mS)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only
    rw [intervalIntegral.integral_of_le hx.1.le, ← integral_const_mul]
    have : (fun y => S.indicator (fun p : ℝ × ℝ => u p.1 * v p.2) (x, y)) =
        (Iic x).indicator (fun t => u x * v t) := by
      ext y; by_cases h : y ≤ x <;> simp [hS, Set.indicator, h]
    rw [this, integral_indicator measurableSet_Iic, hν, Measure.restrict_restrict measurableSet_Iic]
    congr 2
    ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, b.trans hx.2⟩
  have e2 : ∫ p, Sᶜ.indicator (fun p : ℝ × ℝ => u p.1 * v p.2) p ∂(ν.prod ν) =
      ∫ x in Ioc 0 X, (∫ t in (0:ℝ)..x, u t) * v x := by
    rw [integral_prod_symm _ (if_.indicator mS.compl)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only
    rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo (x := 0) (y := x), ← integral_mul_const]
    have : (fun y => Sᶜ.indicator (fun p : ℝ × ℝ => u p.1 * v p.2) (y, x)) =
        (Iio x).indicator (fun t => u t * v x) := by
      ext y; by_cases h : y < x
      · simp [hS, Set.indicator, h]
      · simp [hS, Set.indicator, h, not_lt.1 h]
    rw [this, integral_indicator measurableSet_Iio, hν, Measure.restrict_restrict measurableSet_Iio]
    congr 2
    ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, b.le.trans hx.2⟩
  have cV : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, v t) (uIcc 0 X) :=
    intervalIntegral.continuousOn_primitive_interval' hv (by simp)
  have cU : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, u t) (uIcc 0 X) :=
    intervalIntegral.continuousOn_primitive_interval' hu (by simp)
  rw [intervalIntegral.integral_add (hu.mul_continuousOn cV) (hv.continuousOn_mul cU)]
  rw [intervalIntegral.integral_of_le hX, intervalIntegral.integral_of_le hX,
    intervalIntegral.integral_of_le hX, intervalIntegral.integral_of_le hX, ← e1, ← e2, ← key,
    integral_prod_mul]

/-- Product rule for primitives of locally integrable functions. -/
theorem prim_mul {u v : ℝ → ℂ} {X : ℝ} (hX : 0 ≤ X) (hu : IntervalIntegrable u volume 0 X)
    (hv : IntervalIntegrable v volume 0 X) (c d : ℂ) :
    (c + ∫ t in (0:ℝ)..X, u t) * (d + ∫ t in (0:ℝ)..X, v t) = c * d +
      ∫ x in (0:ℝ)..X, (u x * (d + ∫ t in (0:ℝ)..x, v t) + (c + ∫ t in (0:ℝ)..x, u t) * v x) := by
  have cV : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, v t) (uIcc 0 X) :=
    intervalIntegral.continuousOn_primitive_interval' hv (by simp)
  have cU : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, u t) (uIcc 0 X) :=
    intervalIntegral.continuousOn_primitive_interval' hu (by simp)
  have : (fun x => u x * (d + ∫ t in (0:ℝ)..x, v t) + (c + ∫ t in (0:ℝ)..x, u t) * v x) =
      fun x => (u x * (∫ t in (0:ℝ)..x, v t) + (∫ t in (0:ℝ)..x, u t) * v x) +
        (u x * d + c * v x) := by ext x; ring
  rw [this, intervalIntegral.integral_add ((hu.mul_continuousOn cV).add (hv.continuousOn_mul cU))
    ((hu.mul_const d).add (hv.const_mul c)), ← prim_mul_aux hX hu hv,
    intervalIntegral.integral_add (hu.mul_const d) (hv.const_mul c),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  ring

/-! ### The space -/

theorem L2.memLp (f : L2) : MemLp f 2 μp := Lp.memLp f

theorem L2.intInt (g : L2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable g volume a b := intInt_of_memLp (L2.memLp g) ha hb

/-- primitive of an `L²(0,∞)` function, vanishing at `0` (frozen on the negative axis) -/
def prim (g : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t in (0:ℝ)..(max x 0), g t

theorem prim_congr {g h : ℝ → ℂ} (e : g =ᵐ[μp] h) (x : ℝ) : prim g x = prim h x := by
  unfold prim
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le (le_max_right _ _)]
  have := (ae_restrict_iff' measurableSet_Ioi).1 e
  filter_upwards [this] with t ht h1 using ht h1.1

theorem prim_zero_right (g : ℝ → ℂ) : prim g 0 = 0 := by simp [prim]

theorem prim_of_nonneg (g : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x) : prim g x = ∫ t in (0:ℝ)..x, g t := by
  simp [prim, hx]

theorem prim_add {g h : ℝ → ℂ} (hg : MemLp g 2 μp) (hh : MemLp h 2 μp) (x : ℝ) :
    prim (fun t => g t + h t) x = prim g x + prim h x :=
  intervalIntegral.integral_add (intInt_of_memLp hg le_rfl (le_max_right _ _))
    (intInt_of_memLp hh le_rfl (le_max_right _ _))

theorem prim_smul (c : ℂ) (g : ℝ → ℂ) (x : ℝ) : prim (fun t => c * g t) x = c * prim g x :=
  intervalIntegral.integral_const_mul _ _

theorem prim_sub_prim {g : ℝ → ℂ} (hg : MemLp g 2 μp) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    prim g y - prim g x = ∫ t in x..y, g t := by
  rw [prim_of_nonneg g hx, prim_of_nonneg g hy]
  exact intervalIntegral.integral_interval_sub_left (intInt_of_memLp hg le_rfl hy)
    (intInt_of_memLp hg le_rfl hx)

theorem norm_prim_sub_le {g : ℝ → ℂ} (hg : MemLp g 2 μp) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖prim g y - prim g x‖ ≤ √(y - x) * √(∫ x in Ioi (0:ℝ), ‖g x‖ ^ 2) := by
  rw [prim_sub_prim hg hx (hx.trans hxy)]; exact norm_integral_le_sqrt hg hx hxy

theorem prim_continuous {g : ℝ → ℂ} (hg : MemLp g 2 μp) : Continuous (prim g) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  set A := √(∫ x in Ioi (0:ℝ), ‖g x‖ ^ 2) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨(ε / (A + 1)) ^ 2, by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy
  have key : ∀ a b : ℝ, a ≤ b → ‖prim g b - prim g a‖ ≤ √|b - a| * A := by
    intro a b hab
    have e : ∀ c : ℝ, prim g c = prim g (max c 0) := by intro c; simp [prim]
    rw [e a, e b]
    refine (norm_prim_sub_le hg (le_max_right _ _) (max_le_max_right _ hab)).trans ?_
    gcongr
    refine (le_abs_self _).trans ((abs_max_sub_max_le_abs b a 0))
  have h2 : dist (prim g y) (prim g x) ≤ √|y - x| * A := by
    rw [dist_eq_norm]
    rcases le_total x y with h | h
    · exact key x y h
    · rw [norm_sub_rev, abs_sub_comm]; exact key y x h
  refine h2.trans_lt ?_
  have h3 : √|y - x| < ε / (A + 1) := by
    rw [Real.sqrt_lt' (by positivity)]; exact hy
  calc √|y - x| * A ≤ √|y - x| * (A + 1) := by gcongr; linarith
    _ < ε / (A + 1) * (A + 1) := by gcongr
    _ = ε := by field_simp

/-- If `c + prim g` is in `L²` then it is bounded by `(‖f‖² + ‖g‖²)^{1/2}` everywhere. -/
theorem norm_sq_le_of_prim {g : ℝ → ℂ} (hg : MemLp g 2 μp) {c : ℂ}
    (hf : MemLp (fun x => c + prim g x) 2 μp) {x : ℝ} (hx : 0 ≤ x) :
    ‖c + prim g x‖ ^ 2 ≤ 2 * √(∫ x in Ioi (0:ℝ), ‖c + prim g x‖ ^ 2) *
      √(∫ x in Ioi (0:ℝ), ‖g x‖ ^ 2) ∧ Tendsto (fun x => c + prim g x) atTop (𝓝 0) := by
  set f : ℝ → ℂ := fun x => c + prim g x with hfdef
  have ig : Integrable (fun t => conj (g t) * f t + conj (f t) * g t) μp :=
    (hg.star.integrable_mul hf).add (hf.star.integrable_mul hg)
  have hcp : ∀ y, 0 ≤ y → conj (f y) = conj c + ∫ t in (0:ℝ)..y, conj (g t) := by
    intro y hy
    simp only [hfdef, map_add, prim_of_nonneg g hy]
    congr 1
    rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hy, integral_conj]
  have h1 : ∀ y, 0 ≤ y → conj (f y) * f y = conj c * c +
      ∫ t in (0:ℝ)..y, (conj (g t) * f t + conj (f t) * g t) := by
    intro y hy
    have := prim_mul hy (u := fun t => conj (g t)) (v := g)
      (intInt_of_memLp hg.star le_rfl hy) (intInt_of_memLp hg le_rfl hy) (conj c) c
    rw [← hcp y hy, ← prim_of_nonneg g hy] at this
    rw [this]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hy] at ht
    simp only
    rw [← hcp t ht.1, ← prim_of_nonneg g ht.1]
  have h2 : ∀ y, 0 ≤ y → ∀ z, y ≤ z → ((‖f z‖ ^ 2 : ℝ) : ℂ) - ((‖f y‖ ^ 2 : ℝ) : ℂ) =
      ∫ t in y..z, (conj (g t) * f t + conj (f t) * g t) := by
    intro y hy z hz
    have ii : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable
        (fun t => conj (g t) * f t + conj (f t) * g t) volume a b := by
      intro a b ha hb
      constructor
      · exact ig.mono_measure (Measure.restrict_mono
          (Ioc_sub' ha) le_rfl)
      · exact ig.mono_measure (Measure.restrict_mono
          (Ioc_sub' hb) le_rfl)
    have e : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = conj w * w := by
      intro w; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [e, e, h1 z (hy.trans hz), h1 y hy, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (ii 0 z le_rfl (hy.trans hz)) (ii 0 y le_rfl hy)
  set M := 2 * √(∫ x in Ioi (0:ℝ), ‖f x‖ ^ 2) * √(∫ x in Ioi (0:ℝ), ‖g x‖ ^ 2) with hM
  have hfg : (∫ t in Ioi (0:ℝ), ‖f t‖ * ‖g t‖) ≤
      √(∫ x in Ioi (0:ℝ), ‖f x‖ ^ 2) * √(∫ x in Ioi (0:ℝ), ‖g x‖ ^ 2) := by
    have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μp)
      (p := 2) (q := 2) (by constructor <;> norm_num) (f := fun t => ‖f t‖) (g := fun t => ‖g t‖)
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa using hf.norm) (by simpa using hg.norm)
    refine this.trans (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    norm_num
  have iff_ : Integrable (fun t => ‖f t‖ * ‖g t‖) μp := hf.norm.integrable_mul hg.norm
  have h3 : ∀ y, 0 ≤ y → ∀ z, y ≤ z → |‖f z‖ ^ 2 - ‖f y‖ ^ 2| ≤
      2 * ∫ t in Ioi y, ‖f t‖ * ‖g t‖ := by
    intro y hy z hz
    have e := h2 y hy z hz
    have hs : Ioc y z ⊆ Ioi y := fun _ h => h.1
    have hs' : Ioi y ⊆ Ioi 0 := fun _ h => lt_of_le_of_lt hy h
    calc |‖f z‖ ^ 2 - ‖f y‖ ^ 2| = ‖((‖f z‖ ^ 2 : ℝ) : ℂ) - ((‖f y‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∫ t in Ioc y z, ‖conj (g t) * f t + conj (f t) * g t‖ := by
          rw [e, intervalIntegral.integral_of_le hz]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc y z, 2 * (‖f t‖ * ‖g t‖) := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          · exact ((iff_.mono_measure (Measure.restrict_mono (hs.trans hs') le_rfl)).const_mul 2)
          · refine Eventually.of_forall fun t => (norm_add_le _ _).trans (le_of_eq ?_)
            simp only [norm_mul, RCLike.norm_conj]; ring
      _ ≤ ∫ t in Ioi y, 2 * (‖f t‖ * ‖g t‖) := by
          apply setIntegral_mono_set
          · exact ((iff_.mono_measure (Measure.restrict_mono hs' le_rfl)).const_mul 2)
          · exact Eventually.of_forall fun _ => by positivity
          · exact sub_ae hs
      _ = _ := integral_const_mul _ _
  -- the limit is zero
  have h4 : Tendsto (fun x => ‖f x‖ ^ 2) atTop (𝓝 0) := by
    have hl := (intervalIntegral_tendsto_integral_Ioi (0:ℝ) (f := fun t => conj (g t) * f t +
      conj (f t) * g t) ig tendsto_id).const_add ((‖f 0‖ ^ 2 : ℝ) : ℂ)
    have hl' := (Complex.continuous_re.tendsto _).comp hl
    set L : ℝ := (((‖f 0‖ ^ 2 : ℝ) : ℂ) + ∫ t in Ioi (0:ℝ),
      (conj (g t) * f t + conj (f t) * g t)).re with hL
    have hN : Tendsto (fun x => ‖f x‖ ^ 2) atTop (𝓝 L) := by
      refine hl'.congr' ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
      simp only [Function.comp, id]
      rw [← h2 0 le_rfl y hy, add_sub_cancel, Complex.ofReal_re]
    have hL0 : 0 ≤ L := ge_of_tendsto' hN fun _ => sq_nonneg _
    rcases hL0.eq_or_lt with h | h
    · rwa [← h] at hN
    · exfalso
      obtain ⟨A, hA⟩ := eventually_atTop.1 (hN.eventually (lt_mem_nhds (half_lt_self h)))
      have i1 : IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioi (max A 0)) volume :=
        (hf.norm.integrable_sq).mono_measure (Measure.restrict_mono
          (Ioi_subset_Ioi (le_max_right _ _)) le_rfl)
      have i2 : IntegrableOn (fun _ => L / 2) (Ioi (max A 0)) volume := by
        refine Integrable.mono i1 aestronglyMeasurable_const ?_
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        exact (hA t ((le_max_left _ _).trans (le_of_lt ht))).le
      rw [integrableOn_const_iff] at i2
      rcases i2 with h' | h'
      · rw [enorm_eq_zero] at h'; linarith
      · simp at h'
  constructor
  · have h5 : Tendsto (fun z => |‖f z‖ ^ 2 - ‖f x‖ ^ 2|) atTop (𝓝 |0 - ‖f x‖ ^ 2|) :=
      (h4.sub_const _).abs
    have h6 := le_of_tendsto h5 (by
      filter_upwards [eventually_ge_atTop x] with z hz using h3 x hx z hz)
    rw [zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)] at h6
    refine h6.trans ?_
    have : (∫ t in Ioi x, ‖f t‖ * ‖g t‖) ≤ ∫ t in Ioi (0:ℝ), ‖f t‖ * ‖g t‖ := by
      apply setIntegral_mono_set iff_
      · exact Eventually.of_forall fun _ => by positivity
      · exact sub_ae (Ioi_subset_Ioi hx)
    calc _ ≤ 2 * (√(∫ x in Ioi (0:ℝ), ‖f x‖ ^ 2) * √(∫ x in Ioi (0:ℝ), ‖g x‖ ^ 2)) := by linarith
      _ = _ := by ring
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have := (Real.continuous_sqrt.tendsto _).comp h4
    simp only [Real.sqrt_zero] at this
    refine this.congr fun x => ?_
    simp

/-- The Sobolev space `H¹(0,∞)` as a submodule of `L² × L²`: the pairs `(u,u')` with
`u(x) = c + ∫₀ˣ u'` almost everywhere. -/
def H1sub : Submodule ℂ (WithLp 2 (L2 × L2)) where
  carrier := {p | ∃ c : ℂ, p.fst =ᵐ[μp] fun x => c + prim p.snd x}
  zero_mem' := by
    refine ⟨0, ?_⟩
    have h0 : ((0 : L2) : ℝ → ℂ) =ᵐ[μp] fun _ => 0 := Lp.coeFn_zero _ _ _
    filter_upwards [h0] with x hx
    have e : prim ((0 : WithLp 2 (L2 × L2)).snd) x = prim (fun _ => 0) x := prim_congr h0 x
    rw [e]
    simpa [prim] using hx
  add_mem' := by
    rintro p q ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    have h1 : ((p + q).fst : ℝ → ℂ) =ᵐ[μp] fun x => p.fst x + q.fst x := Lp.coeFn_add p.fst q.fst
    have h2 : ((p + q).snd : ℝ → ℂ) =ᵐ[μp] fun x => p.snd x + q.snd x := Lp.coeFn_add p.snd q.snd
    filter_upwards [h1, hc, hd] with x e1 e2 e3
    rw [e1, e2, e3, prim_congr h2, prim_add (L2.memLp _) (L2.memLp _)]
    ring
  smul_mem' := by
    rintro a p ⟨c, hc⟩
    refine ⟨a * c, ?_⟩
    have h1 : ((a • p).fst : ℝ → ℂ) =ᵐ[μp] fun x => a * p.fst x := Lp.coeFn_smul a p.fst
    have h2 : ((a • p).snd : ℝ → ℂ) =ᵐ[μp] fun x => a * p.snd x := Lp.coeFn_smul a p.snd
    filter_upwards [h1, hc] with x e1 e2
    rw [e1, e2, prim_congr h2, prim_smul]
    ring

/-- The Sobolev space `H¹(0,∞)`, with norm `(‖u‖² + ‖u'‖²)^{1/2}`. -/
abbrev H1 := H1sub

namespace H1

/-- The function as an element of `L²`. -/
def toL2 : H1 →L[ℂ] L2 := (WithLp.fstL 2 ℂ L2 L2).comp H1sub.subtypeL

/-- The derivative, as an element of `L²`. -/
def d : H1 →L[ℂ] L2 := (WithLp.sndL 2 ℂ L2 L2).comp H1sub.subtypeL

/-- the value at `0` -/
def tr0 (u : H1) : ℂ := u.2.choose

/-- The continuous representative (constant on the negative half-line). -/
def f (u : H1) (x : ℝ) : ℂ := tr0 u + prim (d u) x

theorem ae_eq (u : H1) : (toL2 u : ℝ → ℂ) =ᵐ[μp] f u := u.2.choose_spec

theorem f_zero (u : H1) : f u 0 = tr0 u := by simp [f, prim]

theorem f_continuous (u : H1) : Continuous (f u) :=
  continuous_const.add (prim_continuous (L2.memLp _))

theorem f_memLp (u : H1) : MemLp (f u) 2 μp := (memLp_congr_ae (ae_eq u)).1 (L2.memLp _)

theorem norm_sq (u : H1) : ‖u‖ ^ 2 = ‖toL2 u‖ ^ 2 + ‖d u‖ ^ 2 := by
  have : ‖u‖ = ‖(u : WithLp 2 (L2 × L2))‖ := rfl
  rw [this, WithLp.prod_norm_sq_eq_of_L2]; rfl

theorem norm_toL2_sq (u : H1) : ‖toL2 u‖ ^ 2 = ∫ x in Ioi (0:ℝ), ‖f u x‖ ^ 2 := by
  rw [L2.norm_sq]
  apply integral_congr_ae
  filter_upwards [ae_eq u] with x hx; rw [hx]

theorem f_norm_sq_le (u : H1) {x : ℝ} (hx : 0 ≤ x) : ‖f u x‖ ^ 2 ≤ 2 * ‖toL2 u‖ * ‖d u‖ := by
  have h := (norm_sq_le_of_prim (L2.memLp (d u)) (c := tr0 u) (f_memLp u) hx).1
  have e1 : √(∫ x in Ioi (0:ℝ), ‖tr0 u + prim (d u) x‖ ^ 2) = ‖toL2 u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (toL2 u)), norm_toL2_sq]; rfl
  have e2 : √(∫ x in Ioi (0:ℝ), ‖(d u : ℝ → ℂ) x‖ ^ 2) = ‖d u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (d u)), L2.norm_sq]
  rwa [e1, e2] at h

theorem f_tendsto (u : H1) : Tendsto (f u) atTop (𝓝 0) :=
  (norm_sq_le_of_prim (L2.memLp (d u)) (c := tr0 u) (f_memLp u) le_rfl).2

theorem f_neg (u : H1) {x : ℝ} (hx : x ≤ 0) : f u x = f u 0 := by simp [f, prim, hx]

/-- `|u(x)| ≤ ‖u‖_{H¹}` -/
theorem f_norm_le (u : H1) (x : ℝ) : ‖f u x‖ ≤ ‖u‖ := by
  have key : ∀ y, 0 ≤ y → ‖f u y‖ ≤ ‖u‖ := fun y hy => by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sq]
    refine (f_norm_sq_le u hy).trans ?_
    nlinarith [sq_nonneg (‖toL2 u‖ - ‖d u‖)]
  rcases le_total 0 x with h | h
  · exact key x h
  · rw [f_neg u h]; exact key 0 le_rfl

theorem f_sub_le (u : H1) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖f u y - f u x‖ ≤ √(y - x) * ‖d u‖ := by
  have h := norm_prim_sub_le (L2.memLp (d u)) hx hxy
  rw [← L2.norm_sq, Real.sqrt_sq (norm_nonneg _)] at h
  simpa [f] using h

theorem f_sub_zero_le (u : H1) {x : ℝ} (hx : 0 ≤ x) : ‖f u x - f u 0‖ ≤ √x * ‖d u‖ := by
  simpa using f_sub_le u le_rfl hx

/-- Constructor from functions: `v` is a primitive of `g`. -/
def mk (v g : ℝ → ℂ) (hv : MemLp v 2 μp) (hg : MemLp g 2 μp)
    (h : ∀ x > 0, v x = v 0 + ∫ t in (0:ℝ)..x, g t) : H1 :=
  ⟨WithLp.toLp 2 (hv.toLp v, hg.toLp g), v 0, by
    have h1 : ((hv.toLp v : L2) : ℝ → ℂ) =ᵐ[μp] v := hv.coeFn_toLp
    have h2 : ((hg.toLp g : L2) : ℝ → ℂ) =ᵐ[μp] g := hg.coeFn_toLp
    filter_upwards [h1, ae_μp_pos] with x hx h0
    change (hv.toLp v : L2) x = v 0 + prim (hg.toLp g : L2) x
    rw [hx, prim_congr h2, prim_of_nonneg g h0.le, h x h0]⟩

/-- Two functions, continuous on `[0,∞)`, that agree a.e. on `(0,∞)`, agree on `[0,∞)`. -/
theorem eqOn_of_ae {g h : ℝ → ℂ} (hg : ContinuousOn g (Ici 0)) (hh : ContinuousOn h (Ici 0))
    (e : g =ᵐ[μp] h) : ∀ x, 0 ≤ x → g x = h x := by
  have h1 := Measure.eqOn_open_of_ae_eq e isOpen_Ioi (hg.mono Ioi_subset_Ici_self)
    (hh.mono Ioi_subset_Ici_self)
  intro x hx
  rcases hx.eq_or_lt with rfl | hx
  · have t1 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      ((hg 0 self_mem_Ici).mono Ioi_subset_Ici_self)
    have t2 : Tendsto h (𝓝[>] 0) (𝓝 (h 0)) :=
      ((hh 0 self_mem_Ici).mono Ioi_subset_Ici_self)
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy using (h1 hy).symm
  · exact h1 hx

theorem f_unique {u : H1} {g : ℝ → ℂ} (hg : ContinuousOn g (Ici 0)) (e : (toL2 u : ℝ → ℂ) =ᵐ[μp] g) :
    ∀ x, 0 ≤ x → f u x = g x :=
  eqOn_of_ae (f_continuous u).continuousOn hg ((ae_eq u).symm.trans e)

theorem f_max (u : H1) (x : ℝ) : f u x = f u (max x 0) := by simp [f, prim]

theorem f_add (u v : H1) (x : ℝ) : f (u + v) x = f u x + f v x := by
  rw [f_max (u + v), f_max u, f_max v]
  refine f_unique (g := fun x => f u x + f v x)
    ((f_continuous u).add (f_continuous v)).continuousOn ?_ _ (le_max_right _ _)
  have h1 : ((toL2 (u + v) : L2) : ℝ → ℂ) =ᵐ[μp] fun x => toL2 u x + toL2 v x := by
    rw [map_add]; exact Lp.coeFn_add _ _
  filter_upwards [h1, ae_eq u, ae_eq v] with x a b c
  rw [a, b, c]

theorem f_smul (a : ℂ) (u : H1) (x : ℝ) : f (a • u) x = a * f u x := by
  rw [f_max (a • u), f_max u]
  refine f_unique (g := fun x => a * f u x)
    (continuous_const.mul (f_continuous u)).continuousOn ?_ _ (le_max_right _ _)
  have h1 : ((toL2 (a • u) : L2) : ℝ → ℂ) =ᵐ[μp] fun x => a * toL2 u x := by
    rw [map_smul]; exact Lp.coeFn_smul _ _
  filter_upwards [h1, ae_eq u] with x b c
  rw [b, c]

/-- evaluation at a point, as a linear functional -/
def evL (x : ℝ) : H1 →ₗ[ℂ] ℂ where
  toFun u := f u x
  map_add' u v := f_add u v x
  map_smul' a u := f_smul a u x

/-- evaluation at a point, as a continuous functional -/
def ev (x : ℝ) : H1 →L[ℂ] ℂ :=
  (evL x).mkContinuous 1 (fun u => by rw [one_mul]; exact f_norm_le u x)

@[simp] theorem ev_apply (x : ℝ) (u : H1) : ev x u = f u x := rfl

theorem f_sub (u v : H1) (x : ℝ) : f (u - v) x = f u x - f v x := (ev x).map_sub u v
theorem f_neg_apply (u : H1) (x : ℝ) : f (-u) x = -f u x := (ev x).map_neg u
@[simp] theorem f_zero_apply (x : ℝ) : f 0 x = 0 := (ev x).map_zero

theorem mk_f {v g : ℝ → ℂ} {hv : MemLp v 2 μp} {hg : MemLp g 2 μp}
    {h : ∀ x > 0, v x = v 0 + ∫ t in (0:ℝ)..x, g t} (hc : ContinuousOn v (Ici 0)) {x : ℝ}
    (hx : 0 ≤ x) : f (mk v g hv hg h) x = v x :=
  f_unique hc (hv.coeFn_toLp) x hx

theorem mk_d {v g : ℝ → ℂ} {hv : MemLp v 2 μp} {hg : MemLp g 2 μp}
    {h : ∀ x > 0, v x = v 0 + ∫ t in (0:ℝ)..x, g t} : (d (mk v g hv hg h) : ℝ → ℂ) =ᵐ[μp] g :=
  hg.coeFn_toLp

/-- A locally square integrable function on `(0,∞)` whose primitive vanishes is zero. -/
theorem ae_zero_of_prim {g : ℝ → ℂ} (hg : MemLp g 2 μp)
    (h : ∀ x > 0, ∫ t in (0:ℝ)..x, g t = 0) : g =ᵐ[μp] 0 := by
  have hl : LocallyIntegrable ((Ioi (0:ℝ)).indicator g) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    rw [Real.closedBall_eq_Icc] at hR
    refine IntegrableOn.mono_set (t := Icc (-(max R 0)) (max R 0)) ?_
      (hR.trans (Icc_subset_Icc (by simp) (by simp)))
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi]
    have := (intInt_of_memLp hg le_rfl (le_max_right R 0)).1
    refine this.mono_set ?_
    rintro x ⟨h1, h2, h3⟩
    exact ⟨h1, by simpa using h3⟩
  have hd := _root_.LocallyIntegrable.ae_hasDerivAt_integral hl
  refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
  filter_upwards [hd] with x hx h0
  have h1 := hx 0
  have e : (fun y => ∫ t in (0:ℝ)..y, (Ioi (0:ℝ)).indicator g t) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < x from h0)] with y hy
    rw [← h y hy]
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (le_of_lt hy)] at ht
    exact indicator_of_mem ht.1 g
  have h2 := h1.congr_of_eventuallyEq e.symm
  have h3 := h2.unique (hasDerivAt_const x (0:ℂ))
  rwa [indicator_of_mem h0] at h3

theorem eq_of_f {u v : H1} (h : ∀ x > 0, f u x = f v x) : u = v := by
  have h1 : toL2 u = toL2 v := by
    apply Lp.ext
    exact (ae_eq u).trans (EventuallyEq.trans (ae_μp h) (ae_eq v).symm)
  have h00 : f u 0 = f v 0 :=
    eqOn_of_ae (f_continuous u).continuousOn (f_continuous v).continuousOn (ae_μp h) 0 le_rfl
  have h2 : (fun x => d u x - d v x) =ᵐ[μp] 0 := by
    apply ae_zero_of_prim ((L2.memLp _).sub (L2.memLp _))
    intro x hx
    change ∫ t in (0:ℝ)..x, (d u t - d v t) = 0
    rw [intervalIntegral.integral_sub (L2.intInt _ le_rfl hx.le) (L2.intInt _ le_rfl hx.le)]
    have a := h x hx
    simp only [f] at a
    rw [← f_zero, ← f_zero, h00, prim_of_nonneg _ hx.le, prim_of_nonneg _ hx.le] at a
    rw [sub_eq_zero]; exact add_left_cancel a
  have h3 : d u = d v := by
    apply Lp.ext
    filter_upwards [h2] with x hx
    exact sub_eq_zero.1 hx
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext h1 h3

theorem toL2_injective : Function.Injective toL2 := fun u v h => eq_of_f fun x hx => by
  have e : f u =ᵐ[μp] f v := by
    refine (ae_eq u).symm.trans (EventuallyEq.trans ?_ (ae_eq v))
    rw [h]
  exact eqOn_of_ae (f_continuous u).continuousOn (f_continuous v).continuousOn e x hx.le

/-- `u(y) - u(x) = ∫ₓʸ u'` -/
theorem f_sub_eq (u : H1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f u y - f u x = ∫ t in x..y, d u t := by
  simp only [f, add_sub_add_left_eq_sub]
  exact prim_sub_prim (L2.memLp _) hx hy

/-- Integration by parts for `H¹` functions. -/
theorem ibp (u v : H1) : ∫ x in Ioi (0:ℝ), (d u x * f v x + f u x * d v x) = -(f u 0 * f v 0) := by
  have i1 : Integrable (fun x => d u x * f v x) μp := (L2.memLp _).integrable_mul (f_memLp v)
  have i2 : Integrable (fun x => f u x * d v x) μp := (f_memLp u).integrable_mul (L2.memLp _)
  have h1 := intervalIntegral_tendsto_integral_Ioi (0:ℝ) (i1.add i2) tendsto_id
  have h2 : Tendsto (fun X => f u X * f v X - f u 0 * f v 0) atTop (𝓝 (0 * 0 - f u 0 * f v 0)) :=
    ((f_tendsto u).mul (f_tendsto v)).sub_const _
  have h3 := tendsto_nhds_unique (h2.congr' ?_) h1
  · rw [show (∫ x in Ioi (0:ℝ), (d u x * f v x + f u x * d v x)) = _ from h3.symm]; ring
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with X hX
    have := prim_mul hX (L2.intInt (d u) le_rfl hX) (L2.intInt (d v) le_rfl hX) (tr0 u) (tr0 v)
    have e : ∀ (w : H1) x, 0 ≤ x → tr0 w + ∫ t in (0:ℝ)..x, d w t = f w x := fun w x hx => by
      simp only [f]; rw [prim_of_nonneg _ hx]
    rw [e u X hX, e v X hX, ← f_zero, ← f_zero] at this
    rw [this, add_sub_cancel_left]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hX] at hx
    simp only [id, Pi.add_apply]
    rw [f_zero, f_zero, e u x hx.1, e v x hx.1]

theorem prim_L2_sub_le (g h : L2) {x : ℝ} (hx : 0 ≤ x) :
    ‖prim g x - prim h x‖ ≤ √x * ‖g - h‖ := by
  have e : prim g x - prim h x = prim (g - h : L2) x := by
    have : ((g - h : L2) : ℝ → ℂ) =ᵐ[μp] fun t => g t + (-1) * h t := by
      filter_upwards [Lp.coeFn_sub g h] with t ht; rw [ht]; simp [sub_eq_add_neg]
    rw [prim_congr this, prim_add (L2.memLp _) ((L2.memLp h).const_mul (-1)), prim_smul]; ring
  rw [e]
  have h1 := norm_prim_sub_le (L2.memLp (g - h)) le_rfl hx
  rw [← L2.norm_sq, Real.sqrt_sq (norm_nonneg _), prim_zero_right, sub_zero, sub_zero] at h1
  exact h1

theorem isClosed_H1 : IsClosed (H1sub : Set (WithLp 2 (L2 × L2))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro p q hp hq
  set u : ℕ → H1 := fun n => ⟨p n, hp n⟩ with hu
  have hcp : CauchySeq p := hq.cauchySeq
  have hc0 : CauchySeq fun n => f (u n) 0 := by
    rw [Metric.cauchySeq_iff'] at hcp ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcp ε hε
    refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (hN n hn)⟩
    rw [dist_eq_norm, dist_eq_norm, ← f_sub]
    exact f_norm_le (u n - u N) 0
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hc0
  refine ⟨c, ?_⟩
  have t1 : Tendsto (fun n => (p n).fst) atTop (𝓝 q.fst) :=
    ((WithLp.fstL 2 ℂ L2 L2).continuous.tendsto q).comp hq
  have t2 : Tendsto (fun n => (p n).snd) atTop (𝓝 q.snd) :=
    ((WithLp.sndL 2 ℂ L2 L2).continuous.tendsto q).comp hq
  have t3 : ∀ x > 0, Tendsto (fun n => f (u n) x) atTop (𝓝 (c + prim q.snd x)) := by
    intro x hx
    have : Tendsto (fun n => prim (p n).snd x) atTop (𝓝 (prim q.snd x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at t2 ⊢
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => prim_L2_sub_le _ _ hx.le) ?_
      simpa using t2.const_mul (√x)
    refine (hc.add this).congr fun n => ?_
    rw [f_zero]; rfl
  obtain ⟨ns, hns0, hns⟩ := (tendstoInMeasure_of_tendsto_Lp t1).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μp, ∀ n, (p n).fst x = f (u n) x := ae_all_iff.2 fun n => ae_eq (u n)
  filter_upwards [hns, hall, ae_μp_pos] with x h1 h2 h3
  refine tendsto_nhds_unique h1 ?_
  have := (t3 x h3).comp hns0.tendsto_atTop
  exact this.congr fun n => (h2 (ns n)).symm

instance : CompleteSpace H1 := isClosed_H1.completeSpace_coe

end H1

end

end Tearing
