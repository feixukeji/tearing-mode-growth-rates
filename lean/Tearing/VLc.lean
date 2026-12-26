import Tearing.VLb

/-! # Decay of the viscous layer function and the constant `I_v/2` -/

open MeasureTheory Set Filter Topology Polynomial

namespace Tearing

noncomputable section

theorem stepS {A B : ℝ[X]} (h : fAB A B 0 = 0) (x : ℝ) : x * Sn A B x = Cs (dA A B) (dB A B) x := by rw [x_Sn, h, zero_add]

theorem decay_of {g : ℝ → ℝ} {n : ℕ} {K1 K2 : ℝ} (h1 : ∀ x, |g x| ≤ K1) (h2 : ∀ x, |x ^ n * g x| ≤ K2) :
    ∃ K, 0 < K ∧ ∀ x, 0 ≤ x → |g x| ≤ K / (1 + x) ^ n := by
  have k1 : 0 ≤ K1 := (abs_nonneg _).trans (h1 0)
  have k2 : 0 ≤ K2 := (abs_nonneg _).trans (h2 0)
  refine ⟨2 ^ n * (K1 + K2) + 1, by positivity, fun x hx => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h3 := h2 x
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx n)] at h3
  have h4 : (1 + x) ^ n ≤ 2 ^ n * (1 + x ^ n) := by
    have : (1 + x) ≤ 2 * max 1 x := by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
    calc _ ≤ (2 * max 1 x) ^ n := by gcongr
      _ = 2 ^ n * (max 1 x) ^ n := mul_pow _ _ _
      _ ≤ _ := by
        gcongr
        rcases le_total x 1 with h | h
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hx n]
        · rw [max_eq_right h]; linarith
  calc _ ≤ |g x| * (2 ^ n * (1 + x ^ n)) := by gcongr
    _ = 2 ^ n * (|g x| + x ^ n * |g x|) := by ring
    _ ≤ 2 ^ n * (K1 + K2) := by gcongr; exact h1 x
    _ ≤ _ := by linarith

theorem vq_decay : ∃ K, 0 < K ∧ ∀ x, 0 ≤ x → |vq x| ≤ K / (1 + x) ^ 6 := by
  obtain ⟨K1, -, h1⟩ := trans_bound 0 1
  set A2 := dA (dA 0 1) (dB 0 1) with hA2
  set B2 := dB (dA 0 1) (dB 0 1) with hB2
  set A4 := dA (dA A2 B2) (dB A2 B2) with hA4
  set B4 := dB (dA A2 B2) (dB A2 B2) with hB4
  set A6 := dA (dA A4 B4) (dB A4 B4) with hA6
  set B6 := dB (dA A4 B4) (dB A4 B4) with hB6
  obtain ⟨K2, -, h2⟩ := trans_bound A6 B6
  refine decay_of (K1 := K1) (K2 := |fAB (dA A4 B4) (dB A4 B4) 0| + K2) (fun x => by unfold vq; rw [abs_neg]; exact (h1 x).2) fun x => ?_
  have z1 : fAB (dA 0 1) (dB 0 1) 0 = 0 := by unfold fAB dA dB; simp
  have z2 : fAB (dA A2 B2) (dB A2 B2) 0 = 0 := by rw [hA2, hB2]; unfold fAB dA dB; simp
  have e1 : x ^ 2 * Cs 0 1 x = -Cs A2 B2 x := by rw [sq, mul_assoc, x_Cs, mul_neg, stepS z1]
  have e2 : x ^ 2 * Cs A2 B2 x = -Cs A4 B4 x := by rw [sq, mul_assoc, x_Cs, mul_neg, stepS z2]
  have e3 : x ^ 2 * Cs A4 B4 x = -(fAB (dA A4 B4) (dB A4 B4) 0 + Cs A6 B6 x) := by rw [sq, mul_assoc, x_Cs, mul_neg, x_Sn]
  have : x ^ 6 * vq x = fAB (dA A4 B4) (dB A4 B4) 0 + Cs A6 B6 x := by
    unfold vq
    calc _ = -(x ^ 2 * (x ^ 2 * (x ^ 2 * Cs 0 1 x))) := by ring
      _ = _ := by rw [e1, mul_neg, e2, neg_neg, e3, neg_neg]
  rw [this]; exact (abs_add_le _ _).trans (add_le_add_right ((h2 x).2) _)

theorem vv_decay : ∃ K, 0 < K ∧ ∀ x, 0 ≤ x → |vv x| ≤ K / (1 + x) ^ 1 := by
  obtain ⟨K1, -, h1⟩ := trans_bound 1 0
  obtain ⟨K2, -, h2⟩ := trans_bound 0 1
  refine decay_of (K1 := K1) (K2 := 1 + K2) (fun x => (h1 x).1) fun x => ?_
  have : x ^ 1 * vv x = 1 + Cs 0 1 x := by have := vq_eq x; unfold vq at this; rw [pow_one]; linarith
  rw [this]; refine (abs_add_le _ _).trans ?_
  rw [abs_one]; gcongr; exact (h2 x).2

theorem vv1_decay : ∃ K, 0 < K ∧ ∀ x, 0 ≤ x → |vv1 x| ≤ K / (1 + x) ^ 2 := by
  obtain ⟨K1, -, h1⟩ := trans_bound X 0
  obtain ⟨K2, -, h2⟩ := trans_bound (dA (dA X 0) (dB X 0)) (dB (dA X 0) (dB X 0))
  refine decay_of (K1 := K1) (K2 := |fAB (dA X 0) (dB X 0) 0| + K2) (fun x => (h1 x).2) fun x => ?_
  have : x ^ 2 * vv1 x = -(fAB (dA X 0) (dB X 0) 0 + Cs (dA (dA X 0) (dB X 0)) (dB (dA X 0) (dB X 0)) x) := by
    unfold vv1; rw [sq, mul_assoc, x_Cs, mul_neg, x_Sn]
  rw [this, abs_neg]; exact (abs_add_le _ _).trans (add_le_add_right ((h2 x).2) _)

theorem vv2_decay : ∃ K, 0 < K ∧ ∀ x, 0 ≤ x → |vv2 x| ≤ K / (1 + x) ^ 3 := by
  obtain ⟨K1, -, h1⟩ := trans_bound (X ^ 2) 0
  set A1 := dA (X ^ 2) 0 with hA1
  set B1 := dB (X ^ 2) 0 with hB1
  obtain ⟨K2, -, h2⟩ := trans_bound (dA (dA A1 B1) (dB A1 B1)) (dB (dA A1 B1) (dB A1 B1))
  refine decay_of (K1 := K1) (K2 := |fAB (dA A1 B1) (dB A1 B1) 0| + K2) (fun x => by unfold vv2; rw [abs_neg]; exact (h1 x).1) fun x => ?_
  have z : fAB (X ^ 2) 0 0 = 0 := by unfold fAB; simp
  have : x ^ 3 * vv2 x = fAB (dA A1 B1) (dB A1 B1) 0 + Cs (dA (dA A1 B1) (dB A1 B1)) (dB (dA A1 B1) (dB A1 B1)) x := by
    unfold vv2
    calc _ = -(x * (x * (x * Sn (X ^ 2) 0 x))) := by ring
      _ = _ := by rw [stepS z, x_Cs, mul_neg, x_Sn, neg_neg]
  rw [this]; exact (abs_add_le _ _).trans (add_le_add_right ((h2 x).2) _)

theorem vv3_decay : ∃ K, 0 < K ∧ ∀ x, 0 ≤ x → |vv3 x| ≤ K / (1 + x) ^ 4 := by
  obtain ⟨K1, -, h1⟩ := trans_bound (X ^ 3) 0
  set A2 := dA (dA (X ^ 3) 0) (dB (X ^ 3) 0) with hA2
  set B2 := dB (dA (X ^ 3) 0) (dB (X ^ 3) 0) with hB2
  obtain ⟨K2, -, h2⟩ := trans_bound (dA (dA A2 B2) (dB A2 B2)) (dB (dA A2 B2) (dB A2 B2))
  refine decay_of (K1 := K1) (K2 := |fAB (dA A2 B2) (dB A2 B2) 0| + K2) (fun x => by unfold vv3; rw [abs_neg]; exact (h1 x).2) fun x => ?_
  have z : fAB (dA (X ^ 3) 0) (dB (X ^ 3) 0) 0 = 0 := by unfold fAB dA dB; simp
  have : x ^ 4 * vv3 x = -(fAB (dA A2 B2) (dB A2 B2) 0 + Cs (dA (dA A2 B2) (dB A2 B2)) (dB (dA A2 B2) (dB A2 B2)) x) := by
    unfold vv3
    calc _ = -(x * (x * (x * (x * Cs (X ^ 3) 0 x)))) := by ring
      _ = _ := by rw [x_Cs, mul_neg, stepS z, mul_neg, x_Cs, neg_neg, x_Sn]
  rw [this, abs_neg]; exact (abs_add_le _ _).trans (add_le_add_right ((h2 x).2) _)

end

end Tearing
