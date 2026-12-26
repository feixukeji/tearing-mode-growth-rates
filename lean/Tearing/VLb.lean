import Tearing.VLa
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Sine and cosine transforms of `A Y + B Y'`, `A, B` polynomials -/

open MeasureTheory Set Filter Topology Polynomial

namespace Tearing

noncomputable section

/-- `A Y + B Y'` -/
def fAB (A B : ℝ[X]) (p : ℝ) : ℝ := A.eval p * Y0 p + B.eval p * Y1 p
/-- coefficients of the derivative -/
def dA (A B : ℝ[X]) : ℝ[X] := derivative A + X ^ 4 * B
def dB (A B : ℝ[X]) : ℝ[X] := A + derivative B
/-- sine transform -/
def Sn (A B : ℝ[X]) (x : ℝ) : ℝ := ∫ p in Ioi (0:ℝ), fAB A B p * Real.sin (p * x)
/-- cosine transform -/
def Cs (A B : ℝ[X]) (x : ℝ) : ℝ := ∫ p in Ioi (0:ℝ), fAB A B p * Real.cos (p * x)

variable (A B : ℝ[X])

theorem fAB_cont : Continuous (fAB A B) := (A.continuous.mul Y0_cont).add (B.continuous.mul Y1_cont)

theorem fAB_deriv {p : ℝ} (hp : 0 < p) : HasDerivAt (fAB A B) (fAB (dA A B) (dB A B) p) p := by
  refine (((A.hasDerivAt p).mul (Y0_deriv hp)).add ((B.hasDerivAt p).mul (Y1_deriv hp))).congr_deriv ?_
  unfold fAB dA dB; simp; ring

theorem poly_exp : ∀ A : ℝ[X], ∃ K, 0 ≤ K ∧ ∀ p, 0 ≤ p → |A.eval p| ≤ K * Real.exp (p / 2) := by
  intro A
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨K1, h1, h1'⟩ := hp; obtain ⟨K2, h2, h2'⟩ := hq
    refine ⟨K1 + K2, by positivity, fun x hx => ?_⟩
    rw [eval_add, add_mul]; exact (abs_add_le _ _).trans (add_le_add (h1' x hx) (h2' x hx))
  | monomial n a =>
    refine ⟨|a| * (2 ^ n * n.factorial), by positivity, fun x hx => ?_⟩
    rw [eval_monomial, abs_mul, abs_of_nonneg (pow_nonneg hx n), mul_assoc]
    gcongr
    have := Real.pow_div_factorial_le_exp (x / 2) (by positivity) n
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at this
    linarith

theorem fAB_bound : ∃ K, 0 ≤ K ∧ ∀ p, 0 ≤ p → |fAB A B p| ≤ K * Real.exp (-(1/2) * p) := by
  obtain ⟨K, hK, hY⟩ := Y_bound
  obtain ⟨K1, h1, h1'⟩ := poly_exp A
  obtain ⟨K2, h2, h2'⟩ := poly_exp B
  refine ⟨K1 * K + K2 * K, by positivity, fun p hp => ?_⟩
  have e : Real.exp (-(1/2) * p) = Real.exp (p / 2) * Real.exp (-p) := by rw [← Real.exp_add]; congr 1; ring
  unfold fAB
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, e, add_mul]
  have a1 := h1' p hp; have a2 := h2' p hp; have a3 := (hY p hp).1; have a4 := (hY p hp).2
  calc _ ≤ K1 * Real.exp (p / 2) * (K * Real.exp (-p)) + K2 * Real.exp (p / 2) * (K * Real.exp (-p)) := by gcongr
    _ = _ := by ring

theorem fAB_int : IntegrableOn (fAB A B) (Ioi 0) := by
  obtain ⟨K, hK, h⟩ := fAB_bound A B
  refine ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0:ℝ) < 1/2)).const_mul K).mono' (fAB_cont A B).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp using h p (le_of_lt hp)

theorem fAB_lim : Tendsto (fAB A B) atTop (𝓝 0) := by
  obtain ⟨K, hK, h⟩ := fAB_bound A B
  have h1 : Tendsto (fun p : ℝ => K * Real.exp (-(1/2) * p)) atTop (𝓝 0) := by
    have : Tendsto (fun p : ℝ => Real.exp (-(1/2) * p)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1/2):ℝ) < 0)))
    simpa using this.const_mul K
  exact squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun p hp => h p hp) h1

theorem trig_int {g t : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (ht : Continuous t) (hb : ∀ x, |t x| ≤ 1) :
    IntegrableOn (fun p => g p * t p) (Ioi 0) := by
  have := Integrable.bdd_mul (c := 1) hg ht.aestronglyMeasurable (Eventually.of_forall fun x => hb x)
  exact this.congr (Eventually.of_forall fun x => mul_comm _ _)

theorem Sn_int (x : ℝ) : IntegrableOn (fun p => fAB A B p * Real.sin (p * x)) (Ioi 0) :=
  trig_int (fAB_int A B) (by fun_prop) fun p => Real.abs_sin_le_one _
theorem Cs_int (x : ℝ) : IntegrableOn (fun p => fAB A B p * Real.cos (p * x)) (Ioi 0) :=
  trig_int (fAB_int A B) (by fun_prop) fun p => Real.abs_cos_le_one _

theorem trans_bound : ∃ K, 0 ≤ K ∧ ∀ x, |Sn A B x| ≤ K ∧ |Cs A B x| ≤ K := by
  refine ⟨∫ p in Ioi (0:ℝ), |fAB A B p|, integral_nonneg fun _ => abs_nonneg _, fun x => ⟨?_, ?_⟩⟩
  · refine (norm_integral_le_integral_norm _).trans (integral_mono (Sn_int A B x).norm (fAB_int A B).norm fun p => ?_)
    simp only; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
  · refine (norm_integral_le_integral_norm _).trans (integral_mono (Cs_int A B x).norm (fAB_int A B).norm fun p => ?_)
    simp only; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

/-- integration by parts for the cosine transform -/
theorem x_Cs (x : ℝ) : x * Cs A B x = -Sn (dA A B) (dB A B) x := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0) (f := fun p => fAB A B p * Real.sin (p * x))
    (f' := fun p => fAB (dA A B) (dB A B) p * Real.sin (p * x) + x * (fAB A B p * Real.cos (p * x)))
    (by have := fAB_cont A B; fun_prop) (fun p hp => by
      have h1 : HasDerivAt (fun p => Real.sin (p * x)) (Real.cos (p * x) * x) p := by
        have := (((hasDerivAt_id p).mul_const x).sin); simpa using this
      refine ((fAB_deriv A B hp).mul h1).congr_deriv ?_; ring)
    ((Sn_int _ _ x).add ((Cs_int A B x).const_mul x)) (by
      refine squeeze_zero_norm (a := fun p => ‖fAB A B p‖) (fun p => ?_) (by simpa using (fAB_lim A B).norm)
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _))
  rw [integral_add (Sn_int _ _ x) ((Cs_int A B x).const_mul x), integral_const_mul] at h
  unfold Cs Sn
  simp only [zero_mul, Real.sin_zero, mul_zero, sub_zero] at h; linarith

/-- integration by parts for the sine transform -/
theorem x_Sn (x : ℝ) : x * Sn A B x = fAB A B 0 + Cs (dA A B) (dB A B) x := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0) (f := fun p => fAB A B p * Real.cos (p * x))
    (f' := fun p => fAB (dA A B) (dB A B) p * Real.cos (p * x) - x * (fAB A B p * Real.sin (p * x)))
    (by have := fAB_cont A B; fun_prop) (fun p hp => by
      have h1 : HasDerivAt (fun p => Real.cos (p * x)) (-Real.sin (p * x) * x) p := by
        have := (((hasDerivAt_id p).mul_const x).cos); simpa using this
      refine ((fAB_deriv A B hp).mul h1).congr_deriv ?_; ring)
    ((Cs_int _ _ x).sub ((Sn_int A B x).const_mul x)) (by
      refine squeeze_zero_norm (a := fun p => ‖fAB A B p‖) (fun p => ?_) (by simpa using (fAB_lim A B).norm)
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
  rw [integral_sub (Cs_int _ _ x) ((Sn_int A B x).const_mul x), integral_const_mul] at h
  unfold Cs Sn
  simp only [zero_mul, Real.cos_zero, mul_one, zero_sub] at h; linarith

theorem fAB_X (p : ℝ) : fAB (X * A) (X * B) p = p * fAB A B p := by unfold fAB; simp; ring

theorem Sn_deriv (x : ℝ) : HasDerivAt (Sn A B) (Cs (X * A) (X * B) x) x := by
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0:ℝ))) (F := fun x p => fAB A B p * Real.sin (p * x))
    (F' := fun x p => fAB (X * A) (X * B) p * Real.cos (p * x)) (x₀ := x) (s := univ) (bound := fun p => |fAB (X * A) (X * B) p|) univ_mem
    (Eventually.of_forall fun y => (Sn_int A B y).aestronglyMeasurable) (Sn_int A B x) (Cs_int _ _ x).aestronglyMeasurable
    (Eventually.of_forall fun p y _ => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
    (fAB_int _ _).norm (Eventually.of_forall fun p y _ => by
      have h1 : HasDerivAt (fun y => Real.sin (p * y)) (Real.cos (p * y) * p) y := by
        have := (((hasDerivAt_id y).const_mul p).sin); simpa using this
      refine (h1.const_mul (fAB A B p)).congr_deriv ?_; rw [fAB_X]; ring)).2
  exact this

theorem Cs_deriv (x : ℝ) : HasDerivAt (Cs A B) (-Sn (X * A) (X * B) x) x := by
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0:ℝ))) (F := fun x p => fAB A B p * Real.cos (p * x))
    (F' := fun x p => -(fAB (X * A) (X * B) p * Real.sin (p * x))) (x₀ := x) (s := univ) (bound := fun p => |fAB (X * A) (X * B) p|) univ_mem
    (Eventually.of_forall fun y => (Cs_int A B y).aestronglyMeasurable) (Cs_int A B x) (Sn_int _ _ x).neg.aestronglyMeasurable
    (Eventually.of_forall fun p y _ => by rw [norm_neg, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _))
    (fAB_int _ _).norm (Eventually.of_forall fun p y _ => by
      have h1 : HasDerivAt (fun y => Real.cos (p * y)) (-Real.sin (p * y) * p) y := by
        have := (((hasDerivAt_id y).const_mul p).cos); simpa using this
      refine (h1.const_mul (fAB A B p)).congr_deriv ?_; rw [fAB_X]; ring)).2
  rw [integral_neg] at this; exact this

theorem Sn_zero : Sn A B 0 = 0 := by unfold Sn; simp

/-! ### The layer function -/

/-- `v = ∫ Y sin(pX) dp` -/
def vv : ℝ → ℝ := Sn 1 0
def vv1 : ℝ → ℝ := Cs X 0
def vv2 (x : ℝ) : ℝ := -Sn (X ^ 2) 0 x
def vv3 (x : ℝ) : ℝ := -Cs (X ^ 3) 0 x
/-- `q = 1 - Xv` -/
def vq (x : ℝ) : ℝ := -Cs 0 1 x

theorem vv_d0 (x : ℝ) : HasDerivAt vv (vv1 x) x := by have := Sn_deriv 1 0 x; simpa [vv, vv1] using this
theorem vv_d1 (x : ℝ) : HasDerivAt vv1 (vv2 x) x := by
  have := Cs_deriv X 0 x; rw [mul_zero, ← sq] at this; exact this
theorem vv_d2 (x : ℝ) : HasDerivAt vv2 (vv3 x) x := by
  have := (Sn_deriv (X ^ 2) 0 x).neg; rw [mul_zero, ← pow_succ'] at this; exact this
theorem vv_d3 (x : ℝ) : HasDerivAt vv3 (x * vq x) x := by
  have h1 := (Cs_deriv (X ^ 3) 0 x).neg; rw [mul_zero, ← pow_succ', neg_neg] at h1
  have h2 := x_Cs 0 1 x
  have e : dA 0 1 = X ^ 4 ∧ dB 0 1 = 0 := by unfold dA dB; simp
  rw [e.1, e.2] at h2
  unfold vq; rw [mul_neg, h2, neg_neg]; exact h1

theorem vv_zero : vv 0 = 0 := Sn_zero _ _
theorem vv2_zero : vv2 0 = 0 := by unfold vv2; rw [Sn_zero, neg_zero]

theorem vq_eq (x : ℝ) : vq x = 1 - x * vv x := by
  have h := x_Sn 1 0 x
  have e : dA 1 0 = 0 ∧ dB 1 0 = 1 := by unfold dA dB; simp
  rw [e.1, e.2] at h
  have : fAB 1 0 0 = 1 := by unfold fAB; simp [Y0_zero]
  rw [this] at h
  unfold vq vv; linarith

end

end Tearing
