import Tearing.Tac
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Elementary derivatives in the syntactic forms used later -/

namespace Tearing

theorem hd_sq (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

theorem hd_cadd {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => c + f x) f' x :=
  ((hasDerivAt_const x c).fun_add h).congr_deriv (zero_add _)

theorem hd_csub {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => c - f x) (-f') x :=
  ((hasDerivAt_const x c).fun_sub h).congr_deriv (zero_sub _)

theorem hd_negmul (κ x : ℝ) : HasDerivAt (fun x : ℝ => -(κ * x)) (-κ) x :=
  (((hasDerivAt_id' x).const_mul κ).fun_neg).congr_deriv (by ring)

theorem hd_negmul' (Y x : ℝ) : HasDerivAt (fun x : ℝ => -(x * Y)) (-Y) x :=
  (((hasDerivAt_id' x).mul_const Y).fun_neg).congr_deriv (by ring)

theorem hd_one_sub (x : ℝ) : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := hd_csub 1 (hasDerivAt_id' x)

theorem hd_one_add (x : ℝ) : HasDerivAt (fun x : ℝ => 1 + x) 1 x := hd_cadd 1 (hasDerivAt_id' x)

theorem hd_one_sub_sq (x : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := hd_csub 1 (hd_sq x)

theorem hd_sq_half (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x :=
  ((hd_sq x).div_const 2).congr_deriv (by ring)

theorem hd_comp {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => f (g x)) (f' * g') x := hf.comp x hg

end Tearing
