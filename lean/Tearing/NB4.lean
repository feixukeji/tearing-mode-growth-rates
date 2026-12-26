import Tearing.NB3
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # One-dimensional Fourier transform on `L¹ ∩ L²`; multiplication by a function of `x` -/

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal ComplexConjugate ContDiff SchwartzMap

namespace Tearing

noncomputable section

/-- the Fourier transform on `L²(ℝ)` -/
def F2 : LR ≃ₗᵢ[ℂ] LR := Lp.fourierTransformₗᵢ ℝ ℂ

theorem F2_schwartz (φ : 𝓢(ℝ, ℂ)) : F2 (φ.toLp 2) = (𝓕 φ).toLp 2 := SchwartzMap.toLp_fourier_eq φ

theorem fou_cont {f : ℝ → ℂ} (h1 : Integrable f) : Continuous (𝓕 f : ℝ → ℂ) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by exact continuous_inner) h1

theorem fou_flip {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) : ∫ ξ, (𝓕 f : ℝ → ℂ) ξ * g ξ = ∫ x, f x * (𝓕 g : ℝ → ℂ) x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume) (L := innerₗ ℝ) (e := Real.fourierChar) (f := f) (g := g)
    Real.continuous_fourierChar (by exact continuous_inner) hf hg
  rw [flip_innerₗ] at h
  exact h

theorem fou_conj_inv (f : ℝ → ℂ) (hf : ∀ x, conj (f x) = f x) (x : ℝ) : conj ((𝓕⁻ f : ℝ → ℂ) x) = (𝓕 f : ℝ → ℂ) x := by
  rw [Real.fourierInv_eq', Real.fourier_eq', ← integral_conj]
  congr 1; funext v
  rw [smul_eq_mul, smul_eq_mul, map_mul, hf, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

/-- the `L²` Fourier transform of an integrable function is given by the integral -/
theorem F2_eq {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 volume) : (F2 (h2.toLp f) : ℝ → ℂ) =ᵐ[volume] (𝓕 f : ℝ → ℂ) := by
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) (fou_cont h1).locallyIntegrable fun g hg hg1 => ?_
  set φ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap (f := fun x => (g x : ℂ)) (hg1.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hg) with hφ
  have hφa : ∀ x, φ x = (g x : ℂ) := fun x => rfl
  have e1 : ∫ x, g x • (F2 (h2.toLp f) : ℝ → ℂ) x = inner ℂ (φ.toLp 2 : LR) (F2 (h2.toLp f)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp two_ne_zero] with x hx
    rw [hx, hφa, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
  have e2 : (φ.toLp 2 : LR) = F2 ((𝓕⁻ φ).toLp 2) := by rw [F2_schwartz, fourier_fourierInv_eq]
  rw [e1, e2, F2.inner_map_map, L2.inner_def]
  have e3 : ∫ x, g x • (𝓕 f : ℝ → ℂ) x = ∫ x, f x * (𝓕 (φ : ℝ → ℂ) : ℝ → ℂ) x := by
    rw [← fou_flip h1 φ.integrable]
    congr 1; funext x; rw [hφa, Complex.real_smul, mul_comm]
  rw [e3]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕⁻ φ).coeFn_toLp two_ne_zero, h2.coeFn_toLp] with x hx hx1
  rw [hx, hx1, RCLike.inner_apply, SchwartzMap.fourierInv_coe, fou_conj_inv _ (fun x => by rw [hφa, Complex.conj_ofReal])]

theorem fou_flip_inv {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) : ∫ ξ, (𝓕⁻ f : ℝ → ℂ) ξ * g ξ = ∫ x, f x * (𝓕⁻ g : ℝ → ℂ) x := by
  have h1 := fou_flip hf.comp_neg hg
  have e1 : (𝓕⁻ f : ℝ → ℂ) = 𝓕 (fun x => f (-x)) := Real.fourierInv_eq_fourier_comp_neg f
  have e2 : ∀ x, (𝓕⁻ g : ℝ → ℂ) x = (𝓕 g : ℝ → ℂ) (-x) := fun x => Real.fourierInv_eq_fourier_neg g x
  rw [e1, h1]
  have h2 := integral_neg_eq_self (fun x => f (-x) * (𝓕 g : ℝ → ℂ) x) volume
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [neg_neg, e2]

theorem fouInv_cont {f : ℝ → ℂ} (h1 : Integrable f) : Continuous (𝓕⁻ f : ℝ → ℂ) := by
  have e1 : (𝓕⁻ f : ℝ → ℂ) = 𝓕 (fun x => f (-x)) := Real.fourierInv_eq_fourier_comp_neg f
  rw [e1]; exact fou_cont h1.comp_neg

theorem F2_symm_schwartz (φ : 𝓢(ℝ, ℂ)) : F2.symm (φ.toLp 2) = (𝓕⁻ φ).toLp 2 := SchwartzMap.toLp_fourierInv_eq φ

theorem F2_symm_eq {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 volume) : (F2.symm (h2.toLp f) : ℝ → ℂ) =ᵐ[volume] (𝓕⁻ f : ℝ → ℂ) := by
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) (fouInv_cont h1).locallyIntegrable fun g hg hg1 => ?_
  set φ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap (f := fun x => (g x : ℂ)) (hg1.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hg) with hφ
  have hφa : ∀ x, φ x = (g x : ℂ) := fun x => rfl
  have e1 : ∫ x, g x • (F2.symm (h2.toLp f) : ℝ → ℂ) x = inner ℂ (φ.toLp 2 : LR) (F2.symm (h2.toLp f)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp two_ne_zero] with x hx
    rw [hx, hφa, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
  have e2 : (φ.toLp 2 : LR) = F2.symm ((𝓕 φ).toLp 2) := by rw [F2_symm_schwartz, fourierInv_fourier_eq]
  rw [e1, e2, F2.symm.inner_map_map, L2.inner_def]
  have e3 : ∫ x, g x • (𝓕⁻ f : ℝ → ℂ) x = ∫ x, f x * (𝓕⁻ (φ : ℝ → ℂ) : ℝ → ℂ) x := by
    rw [← fou_flip_inv h1 φ.integrable]
    congr 1; funext x; rw [hφa, Complex.real_smul, mul_comm]
  rw [e3]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 φ).coeFn_toLp two_ne_zero, h2.coeFn_toLp] with x hx hx1
  rw [hx, hx1, RCLike.inner_apply, SchwartzMap.fourier_coe, ← fou_conj_inv _ (fun x => by rw [hφa, Complex.conj_ofReal]), Complex.conj_conj]

/-! ### multiplication by a function of `x`, on the Fourier side -/

/-- multiplication by a bounded continuous function of `x`, conjugated with the Fourier transform -/
def TF (F : ℝ → ℝ) : LR →L[ℂ] LR :=
  (F2.toContinuousLinearEquiv : LR →L[ℂ] LR).comp ((mG volume fun x => (F x : ℂ)).comp (F2.symm.toContinuousLinearEquiv : LR →L[ℂ] LR))

theorem TF_apply (F : ℝ → ℝ) (w : LR) : TF F w = F2 (mG volume (fun x => (F x : ℂ)) (F2.symm w)) := rfl

/-- bounded continuous -/
def BC (F : ℝ → ℝ) : Prop := Continuous F ∧ ∃ C, ∀ x, |F x| ≤ C

theorem BC.bm {F : ℝ → ℝ} (h : BC F) : ∃ C, 0 ≤ C ∧ BM (fun x => (F x : ℂ)) C := by
  obtain ⟨h1, C, hC⟩ := h
  exact ⟨C, (abs_nonneg _).trans (hC 0), (Complex.continuous_ofReal.comp h1).measurable, fun x => by rw [Complex.norm_real]; exact hC x⟩

/-- the function represented by `TF F w` in physical space is `F` times the one represented by `w` -/
theorem TF_phys {F : ℝ → ℝ} (hF : BC F) {w v : LR} (hv : v = TF F w) (i1 : Integrable w) (i2 : Integrable v) (x : ℝ) :
    (𝓕⁻ (v : ℝ → ℂ) : ℝ → ℂ) x = F x * (𝓕⁻ (w : ℝ → ℂ) : ℝ → ℂ) x := by
  obtain ⟨C, hC, hb⟩ := hF.bm
  have h1 := F2_symm_eq i2 (Lp.memLp v)
  have h2 := F2_symm_eq i1 (Lp.memLp w)
  rw [Lp.toLp_coeFn] at h1 h2
  have h3 : F2.symm v = mG volume (fun x => (F x : ℂ)) (F2.symm w) := by rw [hv, TF_apply, F2.symm_apply_apply]
  rw [h3] at h1
  have h4 : (𝓕⁻ (v : ℝ → ℂ) : ℝ → ℂ) =ᵐ[volume] fun x => F x * (𝓕⁻ (w : ℝ → ℂ) : ℝ → ℂ) x := by
    filter_upwards [h1, h2, mG_ae hC hb (F2.symm w)] with x a1 a2 a3
    rw [← a1, a3, a2]
  have h5 := (fouInv_cont i2).ae_eq_iff_eq volume ((Complex.continuous_ofReal.comp hF.1).mul (fouInv_cont i1)) |>.1 h4
  exact congrFun h5 x

/-! ### the commutator with the weight -/

/-- `C²` with bounded derivatives up to order two -/
structure C2b (F F' F'' : ℝ → ℝ) : Prop where
  h0 : BC F
  h1 : BC F'
  h2 : BC F''
  d1 : ∀ x, HasDerivAt F (F' x) x
  d2 : ∀ x, HasDerivAt F' (F'' x) x

theorem BC.mul_int {F : ℝ → ℝ} (h : BC F) {u : ℝ → ℂ} (hu : Integrable u) : Integrable (fun x => (F x : ℂ) * u x) := by
  obtain ⟨C, hC, hb⟩ := h.bm
  exact hu.bdd_mul (c := C) hb.1.aestronglyMeasurable (Eventually.of_forall hb.2)

theorem BC.mul_L2 {F : ℝ → ℝ} (h : BC F) {u : ℝ → ℂ} (hu : MemLp u 2 volume) : MemLp (fun x => (F x : ℂ) * u x) 2 volume := by
  obtain ⟨C, hC, hb⟩ := h.bm
  exact hb.memLp hu

theorem wt_BM {κ : ℝ} (hκ : 1 ≤ κ) : BM (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) 1 := by
  refine ⟨by fun_prop, fun ξ => ?_⟩
  have h : 1 ≤ κ + (2 * Real.pi * ξ) ^ 2 := by nlinarith [sq_nonneg (2 * Real.pi * ξ)]
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ h

theorem wt1_BM {κ : ℝ} (hκ : 1 ≤ κ) : BM (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) 1 := by
  refine ⟨by fun_prop, fun ξ => ?_⟩
  have h : 1 ≤ κ + (2 * Real.pi * ξ) ^ 2 := by nlinarith [sq_nonneg (2 * Real.pi * ξ)]
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (κ + (2 * Real.pi * ξ) ^ 2)⁻¹),
    ← div_eq_mul_inv, div_le_one (by positivity), Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (2 * Real.pi * ξ - 1), sq_nonneg (2 * Real.pi * ξ + 1)]

/-- Fourier transform of a second derivative -/
theorem fou_two {κ : ℝ} {H H1 H2 : ℝ → ℂ} (i0 : Integrable H) (i1 : Integrable H1) (i2 : Integrable H2) (d1 : ∀ x, HasDerivAt H (H1 x) x) (d2 : ∀ x, HasDerivAt H1 (H2 x) x)
    (ξ : ℝ) : (𝓕 (fun x => (κ : ℂ) * H x - H2 x) : ℝ → ℂ) ξ = ((κ + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) * (𝓕 H : ℝ → ℂ) ξ ∧
      (𝓕 H1 : ℝ → ℂ) ξ = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (𝓕 H : ℝ → ℂ) ξ := by
  have e1 : deriv H = H1 := funext fun x => (d1 x).deriv
  have e2 : deriv H1 = H2 := funext fun x => (d2 x).deriv
  have f1 := congrFun (Real.fourier_deriv i0 (fun x => (d1 x).differentiableAt) (by rw [e1]; exact i1)) ξ
  have f2 := congrFun (Real.fourier_deriv i1 (fun x => (d2 x).differentiableAt) (by rw [e2]; exact i2)) ξ
  rw [e1] at f1; rw [e2] at f2
  simp only [smul_eq_mul] at f1 f2
  have f3 : (𝓕 (fun x => (κ : ℂ) * H x - H2 x) : ℝ → ℂ) ξ = κ * (𝓕 H : ℝ → ℂ) ξ - (𝓕 H2 : ℝ → ℂ) ξ := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul, ← integral_sub]
    · congr 1; funext v; simp only [smul_eq_mul]; ring
    · have := (Real.fourierIntegral_convergent_iff ξ).2 i0
      refine Integrable.const_mul ?_ _
      refine i0.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun v => ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    · refine i2.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun v => ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
  refine ⟨?_, by rw [f1]; push_cast; ring⟩
  rw [f3, f2, f1]; push_cast
  linear_combination (-(2 * Real.pi * ξ) ^ 2 * (𝓕 H : ℝ → ℂ) ξ) * Complex.I_sq

/-- the operator of multiplication by `F` in the weighted space, on one fibre -/
def T1 (κ : ℝ) (F F' F'' : ℝ → ℝ) : LR →L[ℂ] LR :=
  TF F - (2:ℂ) • (TF F').comp (mG volume fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) -
    (TF F'').comp (mG volume fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ))

theorem TF_F2 {F : ℝ → ℝ} (hF : BC F) {f : ℝ → ℂ} (hf : MemLp f 2 volume) : TF F (F2 (hf.toLp f)) = F2 ((hF.mul_L2 hf).toLp _) := by
  obtain ⟨C, hC, hb⟩ := hF.bm
  rw [TF_apply, F2.symm_apply_apply]
  congr 1
  apply Lp.ext
  filter_upwards [mG_ae hC hb (hf.toLp f), hf.coeFn_toLp, (hF.mul_L2 hf).coeFn_toLp] with x a1 a2 a3
  rw [a1, a2, a3]

theorem T1_comm {κ : ℝ} (hκ : 1 ≤ κ) {F F' F'' : ℝ → ℝ} (h : C2b F F' F'') (w : LR) :
    mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) (T1 κ F F' F'' w) =
      TF F (mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) w) := by
  set a : ℝ → ℂ := fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) with ha
  have hd := Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := (volume : Measure ℝ)) (p := 2) (by norm_num)
  refine hd.induction (P := fun w => mG volume a (T1 κ F F' F'' w) = TF F (mG volume a w)) ?_ ?_ w
  · rintro w ⟨g, hwg, hg1, hg2⟩
    have hpos : ∀ ξ : ℝ, 0 < κ + (2 * Real.pi * ξ) ^ 2 := fun ξ => by positivity
    -- `φ = g / a`, `u = 𝓕⁻ φ`
    set φ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap (f := fun ξ => a ξ * g ξ) hg1.mul_left
      ((Complex.ofRealCLM.contDiff.comp (ContDiff.inv (by fun_prop) fun ξ => (hpos ξ).ne')).mul hg2) with hφ
    have hφa : ∀ ξ, φ ξ = a ξ * g ξ := fun ξ => rfl
    set u : 𝓢(ℝ, ℂ) := 𝓕⁻ φ with hu
    set u1 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ u with hu1
    set u2 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ u1 with hu2
    have du : ∀ x, HasDerivAt u (u1 x) x := fun x => u.differentiableAt.hasDerivAt
    have du1 : ∀ x, HasDerivAt u1 (u2 x) x := fun x => u1.differentiableAt.hasDerivAt
    have Fu : (𝓕 (u : ℝ → ℂ) : ℝ → ℂ) = φ := by
      have : 𝓕 u = φ := fourier_fourierInv_eq φ
      rw [← this]; exact (SchwartzMap.fourier_coe u).symm
    have m0 := u.memLp 2 (by norm_num) volume
    have m1 := u1.memLp 2 (by norm_num) volume
    have m2 := u2.memLp 2 (by norm_num) volume
    have i0 := u.integrable (μ := volume); have i1 := u1.integrable (μ := volume); have i2 := u2.integrable (μ := volume)
    have mV : MemLp (fun x => (κ:ℂ) * u x - u2 x) 2 volume := (m0.const_mul (κ:ℂ)).sub m2
    have iV : Integrable (fun x => (κ:ℂ) * u x - u2 x) := (i0.const_mul (κ:ℂ)).sub i2
    have key := fun ξ => fou_two (κ := κ) i0 i1 i2 du du1 ξ
    have haξ : ∀ ξ, a ξ * ((κ + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) = 1 := fun ξ => by
      simp only [ha]; rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hpos ξ).ne', Complex.ofReal_one]
    have ew : w = F2 (mV.toLp _) := by
      apply Lp.ext
      filter_upwards [hwg, F2_eq iV mV] with ξ a1 a2
      rw [a1, a2, (key ξ).1, Fu, hφa]
      linear_combination (-(g ξ)) * haξ ξ
    have ew0 : mG volume a w = F2 (m0.toLp _) := by
      apply Lp.ext
      filter_upwards [hwg, F2_eq i0 m0, mG_ae zero_le_one (wt_BM hκ) w] with ξ a1 a2 a3
      rw [a3, a1, a2, Fu, hφa]
    have ew1 : mG volume (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) w = F2 (m1.toLp _) := by
      apply Lp.ext
      filter_upwards [hwg, F2_eq i1 m1, mG_ae zero_le_one (wt1_BM hκ) w] with ξ a1 a2 a3
      rw [a3, a1, a2, (key ξ).2, Fu, hφa]; ring
    -- the product `H = F u`
    have hH0 : ∀ x, HasDerivAt (fun x => (F x : ℂ) * u x) ((F' x : ℂ) * u x + (F x : ℂ) * u1 x) x := fun x => (h.d1 x).ofReal_comp.mul (du x)
    have hH1 : ∀ x, HasDerivAt (fun x => (F' x : ℂ) * u x + (F x : ℂ) * u1 x) (((F'' x : ℂ) * u x + (F' x : ℂ) * u1 x) + ((F' x : ℂ) * u1 x + (F x : ℂ) * u2 x)) x :=
      fun x => ((h.d2 x).ofReal_comp.mul (du x)).add ((h.d1 x).ofReal_comp.mul (du1 x))
    have iH := h.h0.mul_int i0
    have iH1 := (h.h1.mul_int i0).add (h.h0.mul_int i1)
    have iH2 := ((h.h2.mul_int i0).add (h.h1.mul_int i1)).add ((h.h1.mul_int i1).add (h.h0.mul_int i2))
    have mH := h.h0.mul_L2 m0
    have mH2 := ((h.h2.mul_L2 m0).add (h.h1.mul_L2 m1)).add ((h.h1.mul_L2 m1).add (h.h0.mul_L2 m2))
    have mS : MemLp (fun x => (κ:ℂ) * ((F x : ℂ) * u x) - (((F'' x : ℂ) * u x + (F' x : ℂ) * u1 x) + ((F' x : ℂ) * u1 x + (F x : ℂ) * u2 x))) 2 volume := (mH.const_mul (κ:ℂ)).sub mH2
    have iS : Integrable (fun x => (κ:ℂ) * ((F x : ℂ) * u x) - (((F'' x : ℂ) * u x + (F' x : ℂ) * u1 x) + ((F' x : ℂ) * u1 x + (F x : ℂ) * u2 x))) := (iH.const_mul (κ:ℂ)).sub iH2
    have eT : T1 κ F F' F'' w = F2 (mS.toLp _) := by
      have e1 : T1 κ F F' F'' w = TF F w - (2:ℂ) • TF F' (mG volume (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) w) -
        TF F'' (mG volume a w) := rfl
      rw [e1, ew1, ew0, TF_F2 h.h1, TF_F2 h.h2]
      nth_rw 1 [ew]
      rw [TF_F2 h.h0, ← map_smul, ← map_sub, ← map_sub]
      congr 1
      apply Lp.ext
      filter_upwards [(h.h0.mul_L2 mV).coeFn_toLp, (h.h1.mul_L2 m1).coeFn_toLp, (h.h2.mul_L2 m0).coeFn_toLp, mS.coeFn_toLp,
        Lp.coeFn_sub ((h.h0.mul_L2 mV).toLp _) ((2:ℂ) • (h.h1.mul_L2 m1).toLp _), Lp.coeFn_smul (2:ℂ) ((h.h1.mul_L2 m1).toLp _),
        Lp.coeFn_sub ((h.h0.mul_L2 mV).toLp _ - (2:ℂ) • (h.h1.mul_L2 m1).toLp _) ((h.h2.mul_L2 m0).toLp _)] with x a1 a2 a3 a4 a5 a6 a7
      rw [a7, Pi.sub_apply, a5, Pi.sub_apply, a6, Pi.smul_apply, a1, a2, a3, a4, smul_eq_mul]; ring
    change mG volume a (T1 κ F F' F'' w) = TF F (mG volume a w)
    rw [eT, ew0, TF_F2 h.h0]
    apply Lp.ext
    filter_upwards [mG_ae zero_le_one (wt_BM hκ) (F2 (mS.toLp _)), F2_eq iS mS, F2_eq iH mH] with ξ a1 a2 a3
    have e9 := (fou_two (κ := κ) iH iH1 iH2 hH0 hH1 ξ).1
    rw [a1, a2, a3]
    change _ * (𝓕 (fun x => (κ:ℂ) * ((F x : ℂ) * u x) - (((F'' x : ℂ) * u x + (F' x : ℂ) * u1 x) + ((F' x : ℂ) * u1 x + (F x : ℂ) * u2 x))) : ℝ → ℂ) ξ = _
    refine (congrArg (fun z => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) * z) e9).trans ?_
    linear_combination ((𝓕 (fun x => (F x : ℂ) * u x) : ℝ → ℂ) ξ) * haξ ξ
  · exact isClosed_eq ((mG volume a).continuous.comp (T1 κ F F' F'').continuous) ((TF F).continuous.comp (mG volume a).continuous)

/-! ### multiplication by `F(x)` on the `H²` algebra over `ℝ × ℤ` -/

variable {k : ℝ}

/-- `m_x = 2πiξ/Λ²` -/
def mx1 (k : ℝ) (p : ℝ × ℤ) : ℂ := ((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I * ((La k p ^ (-1:ℝ) : ℝ) : ℂ)

theorem mx1_BM : BM (mx1 k) 1 := by
  refine ⟨?_, fun p => ?_⟩
  · unfold mx1
    exact ((by fun_prop : Measurable fun p : ℝ × ℤ => ((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I)).mul (Complex.measurable_ofReal.comp (La_rpow_meas k _))
  · have := (wt1_BM (κ := 1 + (k * p.2) ^ 2) (by nlinarith [sq_nonneg (k * (p.2:ℝ))])).2 p.1
    unfold mx1; rw [La_inv, show La k p = 1 + (k * (p.2:ℝ)) ^ 2 + (2 * Real.pi * p.1) ^ 2 by unfold La; ring]
    exact this

variable (k) in
/-- multiplication by `F(x)` on the `H²` algebra -/
def TH (F F' F'' : ℝ → ℝ) : LG →L[ℂ] LG :=
  lift (TF F) - (2:ℂ) • (lift (TF F')).comp (mG μZ (mx1 k)) - (lift (TF F'')).comp (mG μZ fun p => ((La k p ^ (-1:ℝ) : ℝ) : ℂ))

theorem slice_TH (F F' F'' : ℝ → ℝ) (n : ℤ) (w : LG) : slice n (TH k F F' F'' w) = T1 (1 + (k * n) ^ 2) F F' F'' (slice n w) := by
  have e1 : TH k F F' F'' w = lift (TF F) w - (2:ℂ) • lift (TF F') (mG μZ (mx1 k) w) - lift (TF F'') (mG μZ (fun p => ((La k p ^ (-1:ℝ) : ℝ) : ℂ)) w) := rfl
  have hL : ∀ ξ : ℝ, La k (ξ, n) ^ (-1:ℝ) = (1 + (k * n) ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹ := fun ξ => by rw [La_inv]; congr 1; unfold La; ring
  rw [e1, map_sub, map_sub, map_smul, slice_lift, slice_lift, slice_lift, slice_mG zero_le_one mx1_BM, slice_mG zero_le_one wf_BM]
  simp only [mx1, hL]; rfl

theorem TH_wf {F F' F'' : ℝ → ℝ} (h : C2b F F' F'') (w : LG) :
    mG μZ (fun p => ((La k p ^ (-1:ℝ) : ℝ) : ℂ)) (TH k F F' F'' w) = lift (TF F) (mG μZ (fun p => ((La k p ^ (-1:ℝ) : ℝ) : ℂ)) w) := by
  apply slice_ext; intro n
  have hL : ∀ ξ : ℝ, La k (ξ, n) ^ (-1:ℝ) = (1 + (k * n) ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹ := fun ξ => by rw [La_inv]; congr 1; unfold La; ring
  rw [slice_lift, slice_mG zero_le_one wf_BM, slice_mG zero_le_one wf_BM, slice_TH]
  simp only [hL]
  exact T1_comm (by nlinarith [sq_nonneg (k * (n:ℝ))]) h _

/-- an integral over `ℝ × ℤ` as a sum over the fibres -/
theorem int_G {f : ℝ × ℤ → ℂ} (hf : Integrable f μZ) : (∀ n : ℤ, Integrable fun ξ => f (ξ, n)) ∧ HasSum (fun n : ℤ => ∫ ξ, f (ξ, n)) (∫ p, f p ∂μZ) := by
  have h1 := hf.swap
  have h2 := h1.integral_prod_left
  have h0 : ∀ n : ℤ, Integrable fun ξ => f (ξ, n) := by
    have h3 := h1.prod_right_ae
    rw [ae_iff, Measure.count_eq_zero_iff] at h3
    intro n; by_contra hc
    have : n ∈ {n : ℤ | ¬ Integrable (fun ξ => (f ∘ Prod.swap) (n, ξ)) volume} := hc
    rw [h3] at this; exact this
  refine ⟨h0, ?_⟩
  have h4 : ∫ p, f p ∂μZ = ∫ n : ℤ, (∫ ξ, f (ξ, n)) ∂Measure.count := integral_prod_symm f hf
  rw [h4]
  have h5 : Integrable (fun n : ℤ => ∫ ξ, f (ξ, n)) Measure.count := h2
  have h6 := setIntegral_countable (fun n : ℤ => ∫ ξ, f (ξ, n)) (s := univ) (Set.to_countable _) h5.integrableOn
  rw [setIntegral_univ] at h6
  rw [h6, tsum_univ (fun n : ℤ => Measure.count.real {n} • ∫ ξ, f (ξ, n))]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  exact ((integrable_count_iff.1 h5).of_norm).hasSum

/-- `ev` as a Fourier series in `y` of inverse Fourier transforms in `x` -/
theorem ev_sum {f : ℝ × ℤ → ℂ} (hf : Integrable f μZ) (x y : ℝ) :
    HasSum (fun n : ℤ => (𝓕⁻ (fun ξ => f (ξ, n)) : ℝ → ℂ) x * Complex.exp (((k * n * y : ℝ) : ℂ) * Complex.I)) (ev k f x y) := by
  have h := (int_G (ch_int (k := k) x y hf)).2
  refine (Eq.subst (motive := fun g => HasSum g (ev k f x y)) ?_ h)
  funext n
  symm
  rw [Real.fourierInv_eq', ← integral_mul_const]
  congr 1; funext ξ
  rw [smul_eq_mul]
  unfold ch
  rw [mul_comm (Complex.exp _) (f _), mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

end

end Tearing
