import Tearing.NB1
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # The weight on `ℝ × ℤ`, convolution and the `H²` algebra -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Tearing

noncomputable section

instance countNeg : (Measure.count : Measure ℤ).IsNegInvariant := by
  constructor
  ext s hs
  rw [Measure.neg_def, Measure.map_apply measurable_neg hs, Measure.count_apply (measurable_neg hs), Measure.count_apply hs]
  congr 1
  exact Set.encard_congr ((Equiv.neg ℤ).subtypeEquiv fun a => by simp)

instance negZ : μZ.IsNegInvariant := by
  constructor
  have h := Measure.map_prod_map (volume : Measure ℝ) (Measure.count : Measure ℤ) (f := Neg.neg) (g := Neg.neg) measurable_neg measurable_neg
  have h1 : Measure.map Neg.neg (volume : Measure ℝ) = volume := Measure.map_neg_eq_self _
  have h2 : Measure.map Neg.neg (Measure.count : Measure ℤ) = Measure.count := Measure.map_neg_eq_self _
  rw [h1, h2] at h
  rw [Measure.neg_def]; exact h.symm

variable (k : ℝ)

/-- `Λ² = 1 + (2πξ)² + (kn)²` -/
def La (p : ℝ × ℤ) : ℝ := 1 + (2 * Real.pi * p.1) ^ 2 + (k * p.2) ^ 2

theorem La_one (p : ℝ × ℤ) : 1 ≤ La k p := by unfold La; nlinarith [sq_nonneg (2 * Real.pi * p.1), sq_nonneg (k * p.2)]
theorem La_pos (p : ℝ × ℤ) : 0 < La k p := lt_of_lt_of_le one_pos (La_one k p)
theorem La_meas : Measurable (La k) := by
  unfold La
  have : Measurable fun p : ℝ × ℤ => (p.2 : ℝ) := (measurable_from_top (f := fun n : ℤ => (n:ℝ))).comp measurable_snd
  fun_prop

theorem La_sub (p q : ℝ × ℤ) : La k p ≤ 2 * (La k q + La k (p - q)) := by
  unfold La
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  nlinarith [sq_nonneg (2 * Real.pi * q.1 - 2 * Real.pi * (p.1 - q.1)), sq_nonneg (k * q.2 - k * (p.2 - q.2))]

theorem La_neg (p : ℝ × ℤ) : La k (-p) = La k p := by unfold La; simp

theorem La_rpow_meas (s : ℝ) : Measurable fun p => La k p ^ s := (La_meas k).pow_const s

variable {k}

theorem La_int (hk : 0 < k) : Integrable (fun p => La k p ^ (-(3/2) : ℝ)) μZ := by
  have h1 : Integrable (fun ξ : ℝ => (1 + (2 * Real.pi * ξ) ^ 2) ^ (-(3/4) : ℝ)) volume := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3/2) (by simp; norm_num)
    have h2 := Integrable.comp_mul_left' h (R := 2 * Real.pi) (by positivity)
    refine h2.congr (Eventually.of_forall fun ξ => ?_)
    simp only [Real.norm_eq_abs, sq_abs]; norm_num
  have h2 : Integrable (fun n : ℤ => (1 + (k * n) ^ 2) ^ (-(3/4) : ℝ)) Measure.count := by
    rw [integrable_count_iff]
    have hs : Summable fun n : ℤ => (1 / |(n:ℝ)| ^ (3/2:ℝ)) := by
      have := (Real.summable_one_div_int_add_rpow 0 (3/2)).2 (by norm_num)
      simpa using this
    have h3 : Summable fun n : ℤ => (k ^ (-(3/2):ℝ)) * (1 / |(n:ℝ)| ^ (3/2:ℝ)) := hs.mul_left _
    refine Summable.of_norm_bounded_eventually h3 ?_
    have : ∀ᶠ n : ℤ in cofinite, n ≠ 0 := by
      have := (Set.finite_singleton (0:ℤ)).compl_mem_cofinite
      filter_upwards [this] with n hn; exact hn
    filter_upwards [this] with n hn
    have hn' : (0:ℝ) < |(n:ℝ)| := abs_pos.2 (by exact_mod_cast hn)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    calc (1 + (k * n) ^ 2) ^ (-(3/4) : ℝ) ≤ ((k * |(n:ℝ)|) ^ 2) ^ (-(3/4) : ℝ) := by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
          rw [mul_pow, mul_pow, sq_abs]; linarith
      _ = (k * |(n:ℝ)|) ^ (-(3/2) : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ = _ := by rw [Real.mul_rpow hk.le hn'.le, Real.rpow_neg hn'.le, ← one_div]
  have h3 := h1.mul_prod h2
  refine h3.mono' (La_rpow_meas k _).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have hL := La_pos k p
  rw [Real.norm_of_nonneg (by positivity)]
  have e : La k p ^ (-(3/2) : ℝ) = La k p ^ (-(3/4) : ℝ) * La k p ^ (-(3/4) : ℝ) := by rw [← Real.rpow_add hL]; norm_num
  rw [e]
  have b1 : La k p ^ (-(3/4) : ℝ) ≤ (1 + (2 * Real.pi * p.1) ^ 2) ^ (-(3/4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by unfold La; nlinarith [sq_nonneg (k * p.2)]) (by norm_num)
  have b2 : La k p ^ (-(3/4) : ℝ) ≤ (1 + (k * p.2) ^ 2) ^ (-(3/4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by unfold La; nlinarith [sq_nonneg (2 * Real.pi * p.1)]) (by norm_num)
  gcongr

theorem La_memLp (hk : 0 < k) {s : ℝ} (hs : s ≤ -(3/4)) : MemLp (fun p => ((La k p ^ s : ℝ) : ℂ)) 2 μZ := by
  have hm : AEStronglyMeasurable (fun p => ((La k p ^ s : ℝ) : ℂ)) μZ := (Complex.measurable_ofReal.comp (La_rpow_meas k s)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (La_int hk).mono' (hm.norm.pow 2) (Eventually.of_forall fun p => ?_)
  have hL := La_pos k p
  rw [Real.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  exact Real.rpow_le_rpow_of_exponent_le (La_one k p) (by push_cast; linarith)

/-- `L²` functions become integrable after multiplication by `Λ^{2s}`, `s ≤ -3/4` -/
theorem wt_int (hk : 0 < k) {s : ℝ} (hs : s ≤ -(3/4)) {f : ℝ × ℤ → ℂ} (hf : MemLp f 2 μZ) : Integrable (fun p => ((La k p ^ s : ℝ) : ℂ) * f p) μZ :=
  (La_memLp hk hs).integrable_mul hf

/-! ### convolution -/

/-- convolution on `ℝ × ℤ` -/
def cnv (f g : ℝ × ℤ → ℂ) (p : ℝ × ℤ) : ℂ := ∫ q, f q * g (p - q) ∂μZ

theorem young {F G : ℝ × ℤ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ p, (∫⁻ q, F q * G (p - q) ∂μZ) ^ 2 ∂μZ ≤ (∫⁻ q, F q ∂μZ) ^ 2 * ∫⁻ q, G q ^ 2 ∂μZ := by
  have h1 : ∀ p, (∫⁻ q, F q * G (p - q) ∂μZ) ^ 2 ≤ (∫⁻ q, F q ∂μZ) * ∫⁻ q, F q * G (p - q) ^ 2 ∂μZ := fun p => by
    have hm : Measurable fun q => G (p - q) := hG.comp (measurable_const.sub measurable_id)
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq μZ (Real.HolderConjugate.two_two) (f := fun q => F q ^ (1/2:ℝ)) (g := fun q => F q ^ (1/2:ℝ) * G (p - q))
      (hF.pow_const _).aemeasurable ((hF.pow_const _).mul hm).aemeasurable
    have e1 : ∀ q, F q ^ (1/2:ℝ) * (F q ^ (1/2:ℝ) * G (p - q)) = F q * G (p - q) := fun q => by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    have e2 : ∀ q, (F q ^ (1/2:ℝ)) ^ (2:ℝ) = F q := fun q => by rw [← ENNReal.rpow_mul]; norm_num
    have e3 : ∀ q, (F q ^ (1/2:ℝ) * G (p - q)) ^ (2:ℝ) = F q * G (p - q) ^ 2 := fun q => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2, ENNReal.rpow_two]
    simp only [Pi.mul_apply, e1, e2, e3] at this
    calc _ ≤ ((∫⁻ q, F q ∂μZ) ^ (1/2:ℝ) * (∫⁻ q, F q * G (p - q) ^ 2 ∂μZ) ^ (1/2:ℝ)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num
  calc _ ≤ ∫⁻ p, (∫⁻ q, F q ∂μZ) * ∫⁻ q, F q * G (p - q) ^ 2 ∂μZ ∂μZ := lintegral_mono h1
    _ = (∫⁻ q, F q ∂μZ) * ∫⁻ p, ∫⁻ q, F q * G (p - q) ^ 2 ∂μZ ∂μZ := by
        rw [lintegral_const_mul]
        exact Measurable.lintegral_prod_right' (f := fun z : (ℝ × ℤ) × (ℝ × ℤ) => F z.2 * G (z.1 - z.2) ^ 2) (by fun_prop)
    _ = (∫⁻ q, F q ∂μZ) * ∫⁻ q, ∫⁻ p, F q * G (p - q) ^ 2 ∂μZ ∂μZ := by
        rw [lintegral_lintegral_swap]
        exact (show Measurable fun z : (ℝ × ℤ) × (ℝ × ℤ) => F z.2 * G (z.1 - z.2) ^ 2 by fun_prop).aemeasurable
    _ = (∫⁻ q, F q ∂μZ) * ∫⁻ q, F q * ∫⁻ p, G p ^ 2 ∂μZ ∂μZ := by
        congr 1; refine lintegral_congr fun q => ?_
        rw [lintegral_const_mul _ (by fun_prop)]
        congr 1
        exact lintegral_sub_right_eq_self (fun p => G p ^ 2) q
    _ = _ := by rw [lintegral_mul_const _ hF]; ring

theorem conv_comm' {F G : ℝ × ℤ → ℝ≥0∞} (p : ℝ × ℤ) : ∫⁻ q, F q * G (p - q) ∂μZ = ∫⁻ q, G q * F (p - q) ∂μZ := by
  rw [← lintegral_sub_left_eq_self (fun q => G q * F (p - q)) p]
  refine lintegral_congr fun q => ?_
  rw [sub_sub_cancel, mul_comm]

/-- for `L²` functions the convolution integrand is integrable for every `p` -/
theorem cnv_int {f g : ℝ × ℤ → ℂ} (hf : MemLp f 2 μZ) (hg : MemLp g 2 μZ) (p : ℝ × ℤ) : Integrable (fun q => f q * g (p - q)) μZ :=
  hf.integrable_mul (hg.comp_measurePreserving (Measure.measurePreserving_sub_left μZ p))

theorem cnv_congr {f f' g g' : ℝ × ℤ → ℂ} (hf : f =ᵐ[μZ] f') (hg : g =ᵐ[μZ] g') (p : ℝ × ℤ) : cnv f g p = cnv f' g' p := by
  refine integral_congr_ae ?_
  have h1 := (Measure.measurePreserving_sub_left μZ p).quasiMeasurePreserving.ae_eq_comp hg
  filter_upwards [hf, h1] with q a1 a2
  simp only [Function.comp] at a2
  rw [a1, a2]

variable (k) in
/-- the `H²` representation: `Λ⁻² f` -/
def wf (f : ℝ × ℤ → ℂ) (p : ℝ × ℤ) : ℂ := ((La k p ^ (-1 : ℝ) : ℝ) : ℂ) * f p

theorem La_inv (p : ℝ × ℤ) : La k p ^ (-1 : ℝ) = (La k p)⁻¹ := Real.rpow_neg_one _

theorem wf_BM : BM (fun p => ((La k p ^ (-1 : ℝ) : ℝ) : ℂ)) 1 := by
  refine ⟨Complex.measurable_ofReal.comp (La_rpow_meas k _), fun p => ?_⟩
  have := La_one k p
  change ‖((La k p ^ (-1 : ℝ) : ℝ) : ℂ)‖ ≤ 1
  rw [La_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ this

theorem wf_L2 {f : ℝ × ℤ → ℂ} (hf : MemLp f 2 μZ) : MemLp (wf k f) 2 μZ := wf_BM.memLp hf
theorem wf_L1 (hk : 0 < k) {f : ℝ × ℤ → ℂ} (hf : MemLp f 2 μZ) : Integrable (wf k f) μZ := wt_int hk (by norm_num) hf

theorem wf_meas {f : ℝ × ℤ → ℂ} (hf : Measurable f) : Measurable (wf k f) := (wf_BM.1).mul hf

theorem La_wf (f : ℝ × ℤ → ℂ) (p : ℝ × ℤ) : (La k p : ℂ) * wf k f p = f p := by
  have h : (La k p : ℂ) ≠ 0 := by exact_mod_cast (La_pos k p).ne'
  unfold wf; rw [La_inv]; push_cast; field_simp

theorem wf_enorm (f : ℝ × ℤ → ℂ) (p : ℝ × ℤ) : ENNReal.ofReal (La k p) * ‖wf k f p‖ₑ = ‖f p‖ₑ := by
  rw [← La_wf (k := k) f p, enorm_mul, ← ofReal_norm (La k p : ℂ), Complex.norm_real, Real.norm_of_nonneg (La_pos k p).le]

variable (k) in
/-- the constant `‖Λ⁻²‖_{L²}`, squared, as an extended real -/
def cE : ℝ≥0∞ := ∫⁻ p, ‖((La k p ^ (-1 : ℝ) : ℝ) : ℂ)‖ₑ ^ 2 ∂μZ

theorem cE_lt (hk : 0 < k) : cE k < ∞ := (eL2 _ (Complex.measurable_ofReal.comp (La_rpow_meas k _)).aestronglyMeasurable).1 (La_memLp hk (by norm_num))

theorem wf_lint {f : ℝ × ℤ → ℂ} (hf : Measurable f) : (∫⁻ p, ‖wf k f p‖ₑ ∂μZ) ^ 2 ≤ cE k * ∫⁻ p, ‖f p‖ₑ ^ 2 ∂μZ := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μZ (Real.HolderConjugate.two_two) (f := fun p => ‖((La k p ^ (-1 : ℝ) : ℝ) : ℂ)‖ₑ) (g := fun p => ‖f p‖ₑ)
    (Complex.measurable_ofReal.comp (La_rpow_meas k _)).enorm.aemeasurable hf.enorm.aemeasurable
  simp only [Pi.mul_apply, ← enorm_mul] at this
  calc _ ≤ ((∫⁻ p, ‖((La k p ^ (-1 : ℝ) : ℝ) : ℂ)‖ₑ ^ (2:ℝ) ∂μZ) ^ (1/2:ℝ) * (∫⁻ p, ‖f p‖ₑ ^ (2:ℝ) ∂μZ) ^ (1/2:ℝ)) ^ 2 := by gcongr; exact this
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num; rfl

variable (k) in
/-- pointwise formula of the product in the `H²` representation -/
def cvF (f g : ℝ × ℤ → ℂ) (p : ℝ × ℤ) : ℂ := (La k p : ℂ) * cnv (wf k f) (wf k g) p

theorem wf_cvF (f g : ℝ × ℤ → ℂ) (p : ℝ × ℤ) : wf k (cvF k f g) p = cnv (wf k f) (wf k g) p := by
  have h : (La k p : ℂ) ≠ 0 := by exact_mod_cast (La_pos k p).ne'
  unfold wf cvF; rw [La_inv]; push_cast; field_simp; rfl

theorem cvF_le (f g : ℝ × ℤ → ℂ) (hf : Measurable f) (hg : Measurable g) (p : ℝ × ℤ) :
    ‖cvF k f g p‖ₑ ≤ 2 * ((∫⁻ q, ‖f q‖ₑ * ‖wf k g (p - q)‖ₑ ∂μZ) + ∫⁻ q, ‖wf k f q‖ₑ * ‖g (p - q)‖ₑ ∂μZ) := by
  have m1 := (wf_meas (k := k) hf).enorm
  have m2 : Measurable fun q => ‖wf k g (p - q)‖ₑ := ((wf_meas (k := k) hg).comp (measurable_const.sub measurable_id)).enorm
  have m3 : Measurable fun q => ‖g (p - q)‖ₑ := (hg.comp (measurable_const.sub measurable_id)).enorm
  have e1 : ‖(La k p : ℂ)‖ₑ = ENNReal.ofReal (La k p) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (La_pos k p).le]
  unfold cvF cnv
  rw [enorm_mul, e1]
  calc _ ≤ ENNReal.ofReal (La k p) * ∫⁻ q, ‖wf k f q * wf k g (p - q)‖ₑ ∂μZ := by gcongr; exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ q, ENNReal.ofReal (La k p) * (‖wf k f q‖ₑ * ‖wf k g (p - q)‖ₑ) ∂μZ := by
        rw [← lintegral_const_mul _ (by simp only [enorm_mul]; exact m1.mul m2)]; simp only [enorm_mul]
    _ ≤ ∫⁻ q, 2 * (‖f q‖ₑ * ‖wf k g (p - q)‖ₑ + ‖wf k f q‖ₑ * ‖g (p - q)‖ₑ) ∂μZ := by
        refine lintegral_mono fun q => ?_
        have h1 : ENNReal.ofReal (La k p) ≤ 2 * (ENNReal.ofReal (La k q) + ENNReal.ofReal (La k (p - q))) := by
          rw [← ENNReal.ofReal_add (La_pos k _).le (La_pos k _).le, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (La_sub k p q)
        calc _ ≤ 2 * (ENNReal.ofReal (La k q) + ENNReal.ofReal (La k (p - q))) * (‖wf k f q‖ₑ * ‖wf k g (p - q)‖ₑ) := by gcongr
          _ = 2 * ((ENNReal.ofReal (La k q) * ‖wf k f q‖ₑ) * ‖wf k g (p - q)‖ₑ + ‖wf k f q‖ₑ * (ENNReal.ofReal (La k (p - q)) * ‖wf k g (p - q)‖ₑ)) := by ring
          _ = _ := by rw [wf_enorm, wf_enorm]
    _ = _ := by 
        have m4 : Measurable fun q => ‖f q‖ₑ * ‖wf k g (p - q)‖ₑ := hf.enorm.mul m2
        have m5 : Measurable fun q => ‖f q‖ₑ * ‖wf k g (p - q)‖ₑ + ‖wf k f q‖ₑ * ‖g (p - q)‖ₑ := m4.add (m1.mul m3)
        rw [lintegral_const_mul _ m5, lintegral_add_left m4]

theorem cvF_meas {f g : ℝ × ℤ → ℂ} (hf : Measurable f) (hg : Measurable g) : AEStronglyMeasurable (cvF k f g) μZ := by
  have h1 : StronglyMeasurable (cnv (wf k f) (wf k g)) := by
    have : StronglyMeasurable (fun z : (ℝ × ℤ) × (ℝ × ℤ) => wf k f z.2 * wf k g (z.1 - z.2)) :=
      (((wf_meas hf).comp measurable_snd).mul ((wf_meas hg).comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
    exact this.integral_prod_right'
  exact ((Complex.measurable_ofReal.comp (La_meas k)).stronglyMeasurable.mul h1).aestronglyMeasurable

theorem cvF_lint {f g : ℝ × ℤ → ℂ} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ p, ‖cvF k f g p‖ₑ ^ 2 ∂μZ ≤ 32 * cE k * (∫⁻ p, ‖f p‖ₑ ^ 2 ∂μZ) * ∫⁻ p, ‖g p‖ₑ ^ 2 ∂μZ := by
  have h1 := young (wf_meas (k := k) hg).enorm hf.enorm
  have h2 := young (wf_meas (k := k) hf).enorm hg.enorm
  have mA : Measurable fun p => (∫⁻ q, ‖f q‖ₑ * ‖wf k g (p - q)‖ₑ ∂μZ) ^ 2 := by
    refine Measurable.pow_const ?_ 2
    exact Measurable.lintegral_prod_right' (f := fun z : (ℝ × ℤ) × (ℝ × ℤ) => ‖f z.2‖ₑ * ‖wf k g (z.1 - z.2)‖ₑ)
      ((hf.comp measurable_snd).enorm.mul ((wf_meas hg).comp (measurable_fst.sub measurable_snd)).enorm)
  calc _ ≤ ∫⁻ p, 16 * ((∫⁻ q, ‖f q‖ₑ * ‖wf k g (p - q)‖ₑ ∂μZ) ^ 2 + (∫⁻ q, ‖wf k f q‖ₑ * ‖g (p - q)‖ₑ ∂μZ) ^ 2) ∂μZ := by
        refine lintegral_mono fun p => ?_
        have h3 : ∀ a b : ℝ≥0∞, (2 * (a + b)) ^ 2 ≤ 16 * (a ^ 2 + b ^ 2) := fun a b => by
          rcases le_total a b with h | h
          · calc _ ≤ (2 * (b + b)) ^ 2 := by gcongr
              _ = 16 * b ^ 2 := by ring
              _ ≤ _ := by gcongr; exact le_add_self
          · calc _ ≤ (2 * (a + a)) ^ 2 := by gcongr
              _ = 16 * a ^ 2 := by ring
              _ ≤ _ := by gcongr; exact le_self_add
        exact (pow_le_pow_left' (cvF_le f g hf hg p) 2).trans (h3 _ _)
    _ = 16 * ((∫⁻ p, (∫⁻ q, ‖f q‖ₑ * ‖wf k g (p - q)‖ₑ ∂μZ) ^ 2 ∂μZ) + ∫⁻ p, (∫⁻ q, ‖wf k f q‖ₑ * ‖g (p - q)‖ₑ ∂μZ) ^ 2 ∂μZ) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left mA]
    _ ≤ 16 * ((cE k * ∫⁻ p, ‖g p‖ₑ ^ 2 ∂μZ) * (∫⁻ p, ‖f p‖ₑ ^ 2 ∂μZ) + (cE k * ∫⁻ p, ‖f p‖ₑ ^ 2 ∂μZ) * ∫⁻ p, ‖g p‖ₑ ^ 2 ∂μZ) := by
        gcongr
        · simp_rw [conv_comm' (F := fun q => ‖f q‖ₑ) (G := fun q => ‖wf k g q‖ₑ)]
          exact h1.trans (by gcongr; exact wf_lint hg)
        · exact h2.trans (by gcongr; exact wf_lint hf)
    _ = _ := by ring

end

end Tearing
