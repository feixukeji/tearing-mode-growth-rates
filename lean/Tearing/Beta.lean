import Tearing.EigC

/-! # The complex layer parameter `β = b k (η z)^{-1/2}` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace Tearing

noncomputable section

/-- `β = b k (η z)^{-1/2}`, written in polar form -/
def βz (b k η : ℝ) (z : ℂ) : ℂ := ((b * k / √(‖z‖ * η) : ℝ) : ℂ) * Complex.exp (-(z.arg / 2 : ℝ) * Complex.I)

variable {b k η : ℝ} {z : ℂ}

theorem βz_norm (hb : 0 < b) (hk : 0 < k) : ‖βz b k η z‖ = b * k / √(‖z‖ * η) := by
  have h : ‖Complex.exp (-(z.arg / 2 : ℝ) * Complex.I)‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (-(z.arg / 2)); push_cast at this ⊢; exact this
  rw [βz, norm_mul, h, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem arg_lt (hz : 0 < z.re) : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)

theorem βz_sec (hb : 0 < b) (hk : 0 < k) (hη : 0 < η) (hz : 0 < z.re) : Sec (βz b k η z) := by
  have hzn : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have ha : 0 < b * k / √(‖z‖ * η) := div_pos (by positivity) (Real.sqrt_pos.2 (by positivity))
  have harg := abs_lt.1 (arg_lt hz)
  have hre : (βz b k η z).re = b * k / √(‖z‖ * η) * Real.cos (z.arg / 2) := by
    rw [βz, Complex.re_ofReal_mul]
    have : (-(z.arg / 2 : ℝ) * Complex.I : ℂ) = ((-(z.arg / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hcos : 1 / 2 ≤ Real.cos (z.arg / 2) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (z.arg / 2)]
    have hpi := Real.pi_pos
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    rw [abs_le]; constructor <;> linarith
  refine ⟨by rw [hre]; positivity, ?_⟩
  rw [hre, βz_norm hb hk]
  nlinarith

theorem polar (z : ℂ) : z = ‖z‖ * Complex.exp ((z.arg : ℝ) * Complex.I) := (Complex.norm_mul_exp_arg_mul_I z).symm

theorem βz_rel (hk : 0 < k) (hη : 0 < η) (hz : 0 < z.re) :
    z ^ 2 / k ^ 2 * βz b k η z ^ 2 = z / η * b ^ 2 := by
  have hzn : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hz0 : z ≠ 0 := norm_pos_iff.1 hzn
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hnc : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast hzn.ne'
  have e1 : βz b k η z ^ 2 = (b * k) ^ 2 / (‖z‖ * η) * Complex.exp (-(z.arg : ℝ) * Complex.I) := by
    rw [βz, mul_pow, ← Complex.exp_nat_mul]
    have : ((b * k / √(‖z‖ * η) : ℝ) : ℂ) ^ 2 = (((b * k) ^ 2 / (‖z‖ * η) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by positivity)]
    rw [this]; push_cast; congr 2; ring
  have e2 : z * Complex.exp (-(z.arg : ℝ) * Complex.I) = ‖z‖ := by
    nth_rewrite 1 [polar z]
    rw [mul_assoc, ← Complex.exp_add]; ring_nf; simp
  rw [e1]
  calc z ^ 2 / k ^ 2 * ((b * k) ^ 2 / (‖z‖ * η) * Complex.exp (-(z.arg : ℝ) * Complex.I)) =
        z * b ^ 2 / (‖z‖ * η) * (z * Complex.exp (-(z.arg : ℝ) * Complex.I)) := by field_simp
    _ = _ := by rw [e2]; field_simp

theorem βz_half (hb : 0 < b) (hk : 0 < k) (hη : 0 < η) (hz : 0 < z.re) :
    βz b k η z ^ (-(1/2) : ℂ) = (((b * k / √(‖z‖ * η)) ^ (-(1/2):ℝ) : ℝ) : ℂ) *
      Complex.exp ((z.arg / 4 : ℝ) * Complex.I) := by
  have hzn : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have ha : 0 < b * k / √(‖z‖ * η) := div_pos (by positivity) (Real.sqrt_pos.2 (by positivity))
  have harg := abs_lt.1 (arg_lt hz)
  have hpi := Real.pi_pos
  set a := b * k / √(‖z‖ * η) with hae
  have e1 : βz b k η z = Complex.exp (((Real.log a : ℝ) : ℂ) + ((-(z.arg / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ha, βz, hae]; push_cast; rfl
  have e2 : Complex.log (βz b k η z) = ((Real.log a : ℝ) : ℂ) + ((-(z.arg / 2) : ℝ) : ℂ) * Complex.I := by
    rw [e1, Complex.log_exp] <;> simp <;> linarith
  have e3 : βz b k η z ≠ 0 := by rw [e1]; exact Complex.exp_ne_zero _
  rw [Complex.cpow_def_of_ne_zero e3, e2, Real.rpow_def_of_pos ha, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `β^{-1/2} z/η = G(|z|) e^{5iθ/4}` -/
theorem βz_half_mul (hb : 0 < b) (hk : 0 < k) (hη : 0 < η) (hz : 0 < z.re) :
    βz b k η z ^ (-(1/2) : ℂ) * (z / η) = (Gf b k η ‖z‖ : ℂ) * Complex.exp ((5 / 4 * z.arg : ℝ) * Complex.I) := by
  have hp : (z / η : ℂ) = (‖z‖ / η : ℝ) * Complex.exp ((z.arg : ℝ) * Complex.I) := by
    nth_rewrite 1 [polar z]; push_cast; ring
  rw [βz_half hb hk hη hz, Gf, hp]
  have : Complex.exp ((5 / 4 * z.arg : ℝ) * Complex.I) = Complex.exp ((z.arg / 4 : ℝ) * Complex.I) *
      Complex.exp ((z.arg : ℝ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; push_cast; ring

end

end Tearing
