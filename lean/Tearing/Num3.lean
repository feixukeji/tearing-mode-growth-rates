import Tearing.Num2
import Tearing.MainT

/-! # The decimal values `I ≈ 2.123648` and `I_v ≈ 2.1036` -/

open Set Filter Topology

namespace Tearing

noncomputable section

theorem Rr_q1 : (0.114236644:ℝ) ≤ Rr (1/4) := by
  have h := Rr_low (x := 1/4 + 20) (by norm_num)
  have e := Rr_prod (x := 1/4) (by norm_num) 20
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity))
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, P1, P2]; norm_num

theorem Rr_q2 : Rr (1/4) ≤ (0.114236648:ℝ) := by
  have h := Rr_high (x := 1/4 + 20) (by norm_num)
  have e := Rr_prod (x := 1/4) (by norm_num) 20
  rw [e]
  refine le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)) ?_
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, P2]; norm_num

theorem Ifkr_eq : Ifkr ^ 2 = 4 * Real.pi ^ 2 * Rr (1/4) := by
  unfold Ifkr Rr
  rw [show (1/4 + 1/2 : ℝ) = 3/4 by norm_num]; ring

/-- `I = 2πΓ(3/4)/Γ(1/4) ≈ 2.123648` -/
theorem Ifkr_num : |Ifkr - 2.123648| < 5e-7 := by
  have e := Ifkr_eq
  have h1 := Rr_q1; have h2 := Rr_q2
  have p1 := Real.pi_gt_d20; have p2 := Real.pi_lt_d20
  have hI : 0 < Ifkr := by unfold Ifkr; have := Real.pi_pos; have := Real.Gamma_pos_of_pos (show (0:ℝ) < 3/4 by norm_num); have := Real.Gamma_pos_of_pos (show (0:ℝ) < 1/4 by norm_num); positivity
  have a : (4:ℝ) * 3.14159265358979323846 ^ 2 * 0.114236644 ≤ Ifkr ^ 2 := by rw [e]; gcongr
  have b : Ifkr ^ 2 ≤ (4:ℝ) * 3.14159265358979323847 ^ 2 * 0.114236648 := by
    rw [e]; have := Real.pi_pos; have := Rr_pos (show (0:ℝ) < 1/4 by norm_num); gcongr
  rw [abs_lt]
  constructor
  · have : (2.1236476:ℝ) < Ifkr := lt_of_pow_lt_pow_left₀ 2 hI.le (lt_of_lt_of_le (by norm_num) a)
    linarith
  · have : Ifkr < (2.1236484:ℝ) := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (lt_of_le_of_lt b (by norm_num))
    linarith

theorem Rr_t1 : (0.17754:ℝ) ≤ Rr (1/3) := by
  have h := Rr_low (x := 1/3 + 20) (by norm_num)
  have e := Rr_prod (x := 1/3) (by norm_num) 20
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity))
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, P1, P2]; norm_num
theorem Rr_t2 : Rr (1/3) ≤ (0.177542:ℝ) := by
  have h := Rr_high (x := 1/3 + 20) (by norm_num)
  have e := Rr_prod (x := 1/3) (by norm_num) 20
  rw [e]
  refine le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)) ?_
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, P2]; norm_num
theorem Rr_s1 : (0.05918:ℝ) ≤ Rr (1/6) := by
  have h := Rr_low (x := 1/6 + 20) (by norm_num)
  have e := Rr_prod (x := 1/6) (by norm_num) 20
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity))
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, P1, P2]; norm_num
theorem Rr_s2 : Rr (1/6) ≤ (0.059181:ℝ) := by
  have h := Rr_high (x := 1/6 + 20) (by norm_num)
  have e := Rr_prod (x := 1/6) (by norm_num) 20
  rw [e]
  refine le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)) ?_
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, P2]; norm_num

theorem Iv_eq : Iv ^ 9 = 23328 * Real.pi ^ 9 * (Rr (1/3) * Rr (1/6)) ^ 3 := by
  set g1 := Real.Gamma (1/6) with h1
  set g2 := Real.Gamma (1/3) with h2
  set g4 := Real.Gamma (2/3) with h4
  set g5 := Real.Gamma (5/6) with h5
  have p1 : 0 < g1 := Real.Gamma_pos_of_pos (by norm_num)
  have p2 : 0 < g2 := Real.Gamma_pos_of_pos (by norm_num)
  have p4 : 0 < g4 := Real.Gamma_pos_of_pos (by norm_num)
  have p5 : 0 < g5 := Real.Gamma_pos_of_pos (by norm_num)
  have d1 := Real.Gamma_mul_Gamma_add_half (1/3)
  have d2 := Real.Gamma_mul_Gamma_add_half (1/6)
  norm_num at d1 d2
  rw [show Real.Gamma (1/3) = g2 from rfl, show Real.Gamma (5/6) = g5 from rfl, show Real.Gamma (2/3) = g4 from rfl] at d1
  rw [show Real.Gamma (1/6) = g1 from rfl, show Real.Gamma (2/3) = g4 from rfl, show Real.Gamma (1/3) = g2 from rfl] at d2
  set t := (2:ℝ) ^ (1/3:ℝ) with ht
  have t0 : 0 < t := by positivity
  have t3 : t ^ 3 = 2 := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have t2 : (2:ℝ) ^ (2/3:ℝ) = t ^ 2 := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have six : ((6:ℝ) ^ (2/3:ℝ)) ^ 3 = 36 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [t2] at d2
  have hs : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  -- g5 g2² ... : t g5 g2² = g1 g4²
  have key : t * (g5 * g2 ^ 2) = g1 * g4 ^ 2 := by
    have a : g2 * g5 * (t ^ 2 * √Real.pi) * g2 = g1 * g4 * (g4 * (t * √Real.pi)) := by
      calc _ = (g2 * g5) * (g2 * t ^ 2 * √Real.pi) := by ring
        _ = _ := by rw [d1, ← d2]; ring
    have : t * √Real.pi * (t * (g5 * g2 ^ 2)) = t * √Real.pi * (g1 * g4 ^ 2) := by linear_combination a
    exact mul_left_cancel₀ (by positivity) this
  have hR : Rr (1/3) * Rr (1/6) = (g5 * g4 / (g2 * g1)) ^ 2 := by
    unfold Rr
    rw [show (1/3 + 1/2 : ℝ) = 5/6 by norm_num, show (1/6 + 1/2 : ℝ) = 2/3 by norm_num, ← mul_pow, div_mul_div_comm]
  have hq : (g5 * g4 / (g2 * g1)) ^ 2 = t * (g5 / g1) ^ 3 := by
    field_simp
    linear_combination -key
  rw [hR, hq, mul_pow, t3]
  unfold Iv
  rw [show Real.pi * 6 ^ (2/3:ℝ) * Real.Gamma (5/6) / Real.Gamma (1/6) = Real.pi * 6 ^ (2/3:ℝ) * (g5 / g1) by rw [mul_div_assoc]]
  calc _ = Real.pi ^ 9 * (((6:ℝ) ^ (2/3:ℝ)) ^ 3) ^ 3 * (g5 / g1) ^ 9 := by ring
    _ = _ := by rw [six]; ring

/-- `I_v = π 6^{2/3} Γ(5/6)/Γ(1/6) ≈ 2.1036` -/
theorem Iv_num : |Iv - 2.1036| < 5e-5 := by
  have e := Iv_eq
  have h1 := Rr_t1; have h2 := Rr_t2; have h3 := Rr_s1; have h4 := Rr_s2
  have p1 := Real.pi_gt_d20; have p2 := Real.pi_lt_d20
  have hI : 0 < Iv := by unfold Iv; have := Real.pi_pos; have := Real.Gamma_pos_of_pos (show (0:ℝ) < 5/6 by norm_num); have := Real.Gamma_pos_of_pos (show (0:ℝ) < 1/6 by norm_num); positivity
  have a : (23328:ℝ) * 3.14159265358979323846 ^ 9 * (0.17754 * 0.05918) ^ 3 ≤ Iv ^ 9 := by rw [e]; gcongr
  have b : Iv ^ 9 ≤ (23328:ℝ) * 3.14159265358979323847 ^ 9 * (0.177542 * 0.059181) ^ 3 := by
    rw [e]; have := Real.pi_pos; have := Rr_pos (show (0:ℝ) < 1/3 by norm_num); have := Rr_pos (show (0:ℝ) < 1/6 by norm_num); gcongr
  rw [abs_lt]
  constructor
  · have : (2.10356:ℝ) < Iv := lt_of_pow_lt_pow_left₀ 9 hI.le (lt_of_lt_of_le (by norm_num) a)
    linarith
  · have : Iv < (2.10364:ℝ) := lt_of_pow_lt_pow_left₀ 9 (by norm_num) (lt_of_le_of_lt b (by norm_num))
    linarith

end

end Tearing
