import Tearing.Num
import Mathlib.Analysis.Real.Pi.Bounds

/-! # `λ_* = 0.5081687…`, `κ_* = 1.3590527…`, `c_* = 0.6234937…` (rounded: 0.508169, 1.359053, 0.623494) -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

def mS : ℝ := lamS ^ (3/2:ℝ)

theorem mS_mem : mS ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos lamS_mem.1 _, Real.rpow_lt_one lamS_mem.1.le lamS_mem.2 (by norm_num)⟩

theorem mS_sq : mS ^ 2 = lamS ^ 3 := by
  unfold mS; rw [← Real.rpow_natCast, ← Real.rpow_mul lamS_mem.1.le, ← Real.rpow_natCast]; norm_num

theorem mS_eq : 2 / mS - 4 / (1 - mS) + GG ((mS + 3) / 4) = 0 := by
  have h := lamS_eq
  unfold Estar at h
  unfold GG
  rw [show (mS + 3) / 4 + 1/2 = (mS + 5) / 4 by ring]
  change 2 / mS - 4 / (1 - mS) + Psi ((mS + 5) / 4) - Psi ((mS + 3) / 4) = 0 at h
  linarith

theorem E_anti {m m' : ℝ} (h0 : 0 < m) (h : m ≤ m') (h1 : m' < 1) :
    2 / m' - 4 / (1 - m') + GG ((m' + 3) / 4) ≤ 2 / m - 4 / (1 - m) + GG ((m + 3) / 4) := by
  have a1 : 2 / m' ≤ 2 / m := by gcongr
  have a2 : 4 / (1 - m) ≤ 4 / (1 - m') := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have a3 := GG_anti (show 0 < (m + 3) / 4 by linarith) (show (m + 3) / 4 ≤ (m' + 3) / 4 by linarith)
  linarith

theorem mS_low : (0.36225291:ℝ) < mS := by
  by_contra hcon
  push Not at hcon
  have h := E_anti mS_mem.1 hcon (by norm_num)
  rw [mS_eq] at h
  have h2 := GG_sum (show (0:ℝ) < (0.36225291 + 3) / 4 by norm_num) 20
  have h3 := GG_ge (x := (0.36225291 + 3) / 4 + (20:ℕ)) (by norm_num)
  rw [h2] at h
  have : (0:ℝ) < 2 / 0.36225291 - 4 / (1 - 0.36225291) + (∑ j ∈ Finset.range 20, (1 / (((0.36225291:ℝ) + 3) / 4 + j) - 1 / ((0.36225291 + 3) / 4 + j + 1/2)) +
      (1 / (2 * (((0.36225291:ℝ) + 3) / 4 + (20:ℕ))) + 1 / (8 * ((0.36225291 + 3) / 4 + (20:ℕ)) ^ 2) - 1 / (64 * ((0.36225291 + 3) / 4 + (20:ℕ)) ^ 4))) := by
    norm_num [Finset.sum_range_succ]
  linarith

theorem mS_high : mS < (0.362252915:ℝ) := by
  by_contra hcon
  push Not at hcon
  have h := E_anti (by norm_num) hcon mS_mem.2
  rw [mS_eq] at h
  have h2 := GG_sum (show (0:ℝ) < (0.362252915 + 3) / 4 by norm_num) 20
  have h3 := GG_le (x := (0.362252915 + 3) / 4 + (20:ℕ)) (by norm_num)
  rw [h2] at h
  have : 2 / 0.362252915 - 4 / (1 - 0.362252915) + (∑ j ∈ Finset.range 20, (1 / (((0.362252915:ℝ) + 3) / 4 + j) - 1 / ((0.362252915 + 3) / 4 + j + 1/2)) +
      (1 / (2 * (((0.362252915:ℝ) + 3) / 4 + (20:ℕ))) + 1 / (8 * ((0.362252915 + 3) / 4 + (20:ℕ)) ^ 2) - 1 / (64 * ((0.362252915 + 3) / 4 + (20:ℕ)) ^ 4) +
        1 / (128 * ((0.362252915 + 3) / 4 + (20:ℕ)) ^ 6))) < (0:ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

theorem Rr_a1 : (0.632702309:ℝ) ≤ Rr ((0.36225291 + 3) / 4) := by
  rw [Rr_prod (by norm_num) 20]
  have h3 := Rr_low (x := (0.36225291 + 3) / 4 + (20:ℕ)) (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (Finset.prod_nonneg fun j _ => sq_nonneg _))
  unfold P1 P2
  norm_num [Finset.prod_range_succ]

theorem Rr_a2 : Rr ((0.362252915 + 3) / 4) ≤ (0.632702324:ℝ) := by
  rw [Rr_prod (by norm_num) 20]
  have h3 := Rr_high (x := (0.362252915 + 3) / 4 + (20:ℕ)) (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_left h3 (Finset.prod_nonneg fun j _ => sq_nonneg _)) ?_
  unfold P2
  norm_num [Finset.prod_range_succ]

/-- `λ_*` -/
theorem lamS_num : (0.5081687:ℝ) < lamS ∧ lamS < 0.5081688 := by
  have h := mS_sq
  have h0 := lamS_mem.1
  have a := mS_low; have b := mS_high; have hm := mS_mem.1
  constructor
  · by_contra hcon; push Not at hcon
    have h1 : lamS ^ 3 ≤ 0.5081687 ^ 3 := by gcongr
    have h2 : (0.36225291:ℝ) ^ 2 < mS ^ 2 := by gcongr
    rw [h] at h2; norm_num at h1 h2; linarith
  · by_contra hcon; push Not at hcon
    have h1 : (0.5081688:ℝ) ^ 3 ≤ lamS ^ 3 := by gcongr
    have h2 : mS ^ 2 < (0.362252915:ℝ) ^ 2 := by gcongr
    rw [h] at h2; norm_num at h1 h2; linarith

theorem cS_four : cS 1 1 ^ 4 = 16 / Real.pi ^ 2 * (mS * (1 - mS) ^ 2 * Rr ((mS + 3) / 4)) := by
  have hH := Hd_lamS_pos
  have h1 : cS 1 1 ^ 2 = lamS ^ 2 * Hd lamS := by
    unfold cS kapS
    rw [Real.one_rpow, Real.one_rpow, one_mul, one_mul, one_mul, ← Real.rpow_mul hH.le, mul_pow, ← Real.rpow_natCast (Hd lamS ^ _), ← Real.rpow_mul hH.le]
    norm_num
  have h2 := Hd_sq lamS_mem.1
  rw [show cS 1 1 ^ 4 = (cS 1 1 ^ 2) ^ 2 by ring, h1, h2]
  change (4 / Real.pi * Wm mS) ^ 2 = _
  unfold Wm Rr
  have := Real.sq_sqrt mS_mem.1.le
  calc _ = 16 / Real.pi ^ 2 * (√mS ^ 2 * (1 - mS) ^ 2 * (Real.Gamma ((mS + 3) / 4 + 1/2) / Real.Gamma ((mS + 3) / 4)) ^ 2) := by ring
    _ = _ := by rw [this]

theorem kapS_eight : kapS 1 1 ^ 8 * mS ^ 8 = (cS 1 1 ^ 4) ^ 3 := by
  have hH := Hd_lamS_pos
  have h1 : cS 1 1 ^ 2 = lamS ^ 2 * Hd lamS := by
    unfold cS kapS
    rw [Real.one_rpow, Real.one_rpow, one_mul, one_mul, one_mul, ← Real.rpow_mul hH.le, mul_pow, ← Real.rpow_natCast (Hd lamS ^ _), ← Real.rpow_mul hH.le]
    norm_num
  have h2 : kapS 1 1 ^ 8 = Hd lamS ^ 6 := by
    unfold kapS
    rw [Real.one_rpow, Real.one_rpow, one_mul, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hH.le, ← Real.rpow_natCast]; norm_num
  calc _ = Hd lamS ^ 6 * (mS ^ 2) ^ 4 := by rw [h2]; ring
    _ = (lamS ^ 2 * Hd lamS) ^ 6 := by rw [mS_sq]; ring
    _ = _ := by rw [← h1]; ring

theorem c4_low : (16:ℝ) / 3.14159265358979323847 ^ 2 * (0.36225291 * (1 - 0.362252915) ^ 2 * 0.632702309) ≤ cS 1 1 ^ 4 := by
  rw [cS_four]
  have a := mS_low; have b := mS_high; have hm := mS_mem.1
  have hπ := Real.pi_pos
  have h1 := Rr_a1.trans (Rr_mono (by norm_num) (show ((0.36225291:ℝ) + 3) / 4 ≤ (mS + 3) / 4 by linarith))
  have h2 : (0:ℝ) ≤ 1 - 0.362252915 := by norm_num
  gcongr
  exact le_of_lt Real.pi_lt_d20

theorem c4_high : cS 1 1 ^ 4 ≤ (16:ℝ) / 3.14159265358979323846 ^ 2 * (0.362252915 * (1 - 0.36225291) ^ 2 * 0.632702324) := by
  rw [cS_four]
  have a := mS_low; have b := mS_high; have hm := mS_mem.1; have hm1 := mS_mem.2
  have h1 := (Rr_mono (by linarith) (show (mS + 3) / 4 ≤ ((0.362252915:ℝ) + 3) / 4 by linarith)).trans Rr_a2
  have h2 : 0 ≤ 1 - mS := by linarith
  have h3 := Rr_pos (show 0 < (mS + 3) / 4 by linarith)
  gcongr
  exact le_of_lt Real.pi_gt_d20

/-- `c_*` for `tanh` -/
theorem cS_num : (0.6234937:ℝ) < cS 1 1 ∧ cS 1 1 < 0.6234938 := by
  have h0 := cS_pos (b := 1) (B := 1) one_pos one_pos
  constructor
  · by_contra hcon; push Not at hcon
    have h1 : cS 1 1 ^ 4 ≤ 0.6234937 ^ 4 := by gcongr
    have := c4_low.trans h1
    norm_num at this
  · by_contra hcon; push Not at hcon
    have h1 : (0.6234938:ℝ) ^ 4 ≤ cS 1 1 ^ 4 := by gcongr
    have := h1.trans c4_high
    norm_num at this

/-- `κ_*` for `tanh` -/
theorem kapS_num : (1.3590527:ℝ) < kapS 1 1 ∧ kapS 1 1 < 1.3590528 := by
  have h0 := kapS_pos (b := 1) (B := 1) one_pos one_pos
  have a := mS_low; have b := mS_high; have hm := mS_mem.1
  have he := kapS_eight
  constructor
  · by_contra hcon; push Not at hcon
    have h1 : kapS 1 1 ^ 8 * mS ^ 8 ≤ 1.3590527 ^ 8 * 0.362252915 ^ 8 := by gcongr
    rw [he] at h1
    have h2 : ((16:ℝ) / 3.14159265358979323847 ^ 2 * (0.36225291 * (1 - 0.362252915) ^ 2 * 0.632702309)) ^ 3 ≤ (cS 1 1 ^ 4) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) c4_low 3
    have := h2.trans h1
    norm_num at this
  · by_contra hcon; push Not at hcon
    have h1 : (1.3590528:ℝ) ^ 8 * 0.36225291 ^ 8 ≤ kapS 1 1 ^ 8 * mS ^ 8 := by gcongr
    rw [he] at h1
    have h2 : (cS 1 1 ^ 4) ^ 3 ≤ ((16:ℝ) / 3.14159265358979323846 ^ 2 * (0.362252915 * (1 - 0.36225291) ^ 2 * 0.632702324)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) c4_high 3
    have := h1.trans h2
    norm_num at this

/-- the constants of Theorem B for `tanh`, correct to six decimals -/
theorem tanh_constants : |lamS - 0.508169| < 5e-7 ∧ |kapS 1 1 - 1.359053| < 5e-7 ∧ |cS 1 1 - 0.623494| < 5e-7 := by
  obtain ⟨a1, a2⟩ := lamS_num
  obtain ⟨b1, b2⟩ := kapS_num
  obtain ⟨c1, c2⟩ := cS_num
  norm_num at *
  refine ⟨?_, ?_, ?_⟩ <;> · rw [abs_lt]; constructor <;> linarith

end

end Tearing
