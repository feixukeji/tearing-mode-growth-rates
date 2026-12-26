import Tearing.VLc
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The constant `C_v = ∫ (1 - Xv) dX = I_v/2` -/

open MeasureTheory Set Filter Topology Polynomial
open scoped FourierTransform

namespace Tearing

noncomputable section

/-- `I_v` of the paper -/
def Iv : ℝ := Real.pi * 6 ^ (2/3:ℝ) * Real.Gamma (5/6) / Real.Gamma (1/6)
/-- `C_v = I_v/2` -/
def Cv : ℝ := Iv / 2

theorem Cv_pos : 0 < Cv := by
  have g1 := Real.Gamma_pos_of_pos (show (0:ℝ) < 1/6 by norm_num)
  have g2 := Real.Gamma_pos_of_pos (show (0:ℝ) < 5/6 by norm_num)
  have := Real.pi_pos
  unfold Cv Iv; positivity

theorem vq_cont : Continuous vq := continuous_iff_continuousAt.2 fun x => (Cs_deriv 0 1 x).neg.continuousAt
theorem vv_cont : Continuous vv := continuous_iff_continuousAt.2 fun x => (vv_d0 x).continuousAt
theorem vv1_cont : Continuous vv1 := continuous_iff_continuousAt.2 fun x => (vv_d1 x).continuousAt
theorem vv2_cont : Continuous vv2 := continuous_iff_continuousAt.2 fun x => (vv_d2 x).continuousAt
theorem vv3_cont : Continuous vv3 := continuous_iff_continuousAt.2 fun x => (vv_d3 x).continuousAt

theorem vq_even (x : ℝ) : vq (-x) = vq x := by unfold vq Cs; simp
theorem vq_abs (x : ℝ) : vq |x| = vq x := by
  rcases abs_choice x with h | h <;> rw [h]; exact vq_even x

theorem vq_int : Integrable vq := by
  obtain ⟨K, hK, h⟩ := vq_decay
  refine (integrable_inv_one_add_sq.const_mul K).mono' vq_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, ← vq_abs]
  refine (h |x| (abs_nonneg x)).trans ?_
  rw [div_eq_mul_inv]
  gcongr
  have h1 : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
  calc 1 + x ^ 2 = 1 + |x| ^ 2 := by rw [sq_abs]
    _ ≤ (1 + |x|) ^ 2 := by nlinarith [abs_nonneg x]
    _ ≤ (1 + |x|) ^ 6 := pow_le_pow_right₀ h1 (by norm_num)

theorem vq_integral : ∫ x in Ioi (0:ℝ), vq x = Cv := by
  have hpi := Real.pi_pos
  set g : ℝ → ℂ := fun p => (Y1 |p| : ℂ) with hg
  have hgc : Continuous g := Complex.continuous_ofReal.comp (Y1_cont.comp continuous_abs)
  have i0 : IntegrableOn Y1 (Ioi 0) := by
    have := fAB_int 0 1
    refine this.congr_fun (fun p _ => ?_) measurableSet_Ioi
    unfold fAB; simp
  have hgi : Integrable g := by
    have : Integrable fun p : ℝ => Y1 |p| := by
      obtain ⟨K, hK, h⟩ := Y_bound
      refine (integrable_inv_one_add_sq.const_mul (2 * K)).mono' (Y1_cont.comp continuous_abs).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      refine ((h |x| (abs_nonneg x)).2).trans ?_
      have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
      have h2 : Real.exp (-|x|) ≤ 2 * (1 + x ^ 2)⁻¹ := by
        rw [Real.exp_neg, ← div_eq_mul_inv, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
        rw [sq_abs] at h1; linarith [abs_nonneg x]
      calc _ ≤ K * (2 * (1 + x ^ 2)⁻¹) := by gcongr
        _ = _ := by ring
    exact this.ofReal
  have hF : 𝓕 g = fun w => ((-2 * vq (2 * Real.pi * w) : ℝ) : ℂ) := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    set F : ℝ → ℂ := fun v => Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • g v with hFd
    have iF : Integrable F := by
      refine hgi.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun v => ?_)
      rw [hFd]; simp only; rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have e1 : ∫ v, F v = (∫ v in Ioi (0:ℝ), F (-v)) + ∫ v in Ioi (0:ℝ), F v := by
      rw [integral_comp_neg_Ioi (0:ℝ) F, neg_zero, ← intervalIntegral.integral_Iic_add_Ioi iF.integrableOn iF.integrableOn]
    have e2 : ∀ v ∈ Ioi (0:ℝ), F (-v) + F v = ((2 * (Y1 v * Real.cos (v * (2 * Real.pi * w))) : ℝ) : ℂ) := by
      intro v hv
      rw [hFd]; simp only [smul_eq_mul]
      rw [hg]; simp only [abs_neg, abs_of_pos (show (0:ℝ) < v from hv)]
      have h1 : (↑(-2 * Real.pi * -v * w) * Complex.I : ℂ) = ((v * (2 * Real.pi * w) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : (↑(-2 * Real.pi * v * w) * Complex.I : ℂ) = ((-(v * (2 * Real.pi * w)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2, ← add_mul, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have iF' : IntegrableOn (fun v => F (-v)) (Ioi 0) := iF.comp_neg.integrableOn
    rw [e1, ← integral_add iF' iF.integrableOn, setIntegral_congr_fun measurableSet_Ioi e2, integral_complex_ofReal, integral_const_mul]
    congr 1
    have : ∫ v in Ioi (0:ℝ), Y1 v * Real.cos (v * (2 * Real.pi * w)) = Cs 0 1 (2 * Real.pi * w) := by
      unfold Cs fAB; simp
    rw [this]; unfold vq; ring
  have hFi : Integrable (𝓕 g) := by
    rw [hF]; exact ((vq_int.comp_mul_left' (by positivity : 2 * Real.pi ≠ 0)).const_mul (-2)).ofReal
  have h1 := hgi.fourierInv_fourier_eq hFi (v := 0) hgc.continuousAt
  rw [Real.fourierInv_eq'] at h1
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h1
  rw [hF, integral_complex_ofReal, hg] at h1
  simp only [abs_zero] at h1
  have h2 := Complex.ofReal_injective h1
  rw [integral_const_mul, Measure.integral_comp_mul_left vq (2 * Real.pi)] at h2
  have h3 : ∫ x, vq x = 2 * ∫ x in Ioi (0:ℝ), vq x := by
    rw [← integral_comp_abs]; exact integral_congr_ae (Eventually.of_forall fun x => (vq_abs x).symm)
  rw [h3, Y1_zero, abs_of_pos (by positivity), smul_eq_mul] at h2
  unfold Cv Iv
  field_simp at h2 ⊢
  linarith

end

end Tearing
