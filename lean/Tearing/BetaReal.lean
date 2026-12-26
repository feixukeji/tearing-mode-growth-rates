import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Tearing.Util

/-! # The real Beta integral -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

theorem beta_integrand_ofReal {a b x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ((x : ℂ) ^ ((a:ℂ) - 1) * (1 - (x:ℂ)) ^ ((b:ℂ) - 1)) =
      ((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  push_cast
  rw [Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow h1]
  push_cast; rfl

theorem beta_integrableOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) (Ioo 0 1) := by
  have h := Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)
  have h2 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h).re
  refine h2.congr ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx => ?_)
  simp only
  rw [beta_integrand_ofReal hx]; simp

theorem beta_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioo (0:ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div (a:ℂ) (b:ℂ) (by simpa) (by simpa)
  unfold Complex.betaIntegral at h
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx => beta_integrand_ofReal hx),
    integral_complex_ofReal, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h
  exact_mod_cast h

theorem image_sq_Ioo : (fun x : ℝ => x ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨pow_pos hx.1 2, pow_lt_one₀ hx.1.le hx.2 two_ne_zero⟩
  · intro hy
    exact ⟨√y, ⟨Real.sqrt_pos.2 hy.1, (Real.sqrt_lt' one_pos).2 (by simpa using hy.2)⟩,
      Real.sq_sqrt hy.1.le⟩

/-- `∫₀¹ 2x g(x²) dx = ∫₀¹ g` -/
theorem integral_sq_subst (g : ℝ → ℝ) :
    ∫ x in Ioo (0:ℝ) 1, 2 * x * g (x ^ 2) = ∫ y in Ioo (0:ℝ) 1, g y := by
  have := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0:ℝ) 1) (f := fun x => x ^ 2)
    (f' := fun x => 2 * x) measurableSet_Ioo
    (fun x _ => (hd_sq x).hasDerivWithinAt)
    (fun x hx y hy h => by
      have h' : x ^ 2 = y ^ 2 := h
      exact (pow_left_inj₀ hx.1.le hy.1.le two_ne_zero).1 h') g
  rw [image_sq_Ioo] at this
  rw [this]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  simp only [smul_eq_mul]
  rw [abs_of_nonneg (by linarith [hx.1])]

end

end Tearing
