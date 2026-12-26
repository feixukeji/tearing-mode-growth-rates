import Tearing.VN

/-! # The outer field `e_k/D(k)` for small wavenumbers -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

variable {c C : ℝ}

/-- `e_k/D` for `k → 0` -/
structure OF (P : Prof c C) (K k : ℝ) : Prop where
  D_pos : 0 < P.D k
  D_inv : 1 / P.D k ≤ K * k
  e_le : ∀ x, 0 ≤ x → |P.er k x / P.D k| ≤ K * Real.exp (-(k * x))
  e1_le : ∀ x, 0 ≤ x → |P.er1 k x / P.D k| ≤ K * (Real.exp (-(k * x)) * (Real.exp (-(c / 2 * x)) + k))
  e_one : 1 / K ≤ P.er k 1 / P.D k
  D_asym : |P.D k - P.b ^ 2 / (P.B ^ 2 * k)| ≤ K

theorem outer_small (hc : 0 < c) (hC : 1 ≤ C) : ∃ K k1, 1 ≤ K ∧ 0 < k1 ∧ k1 ≤ 1 ∧ ∀ (P : Prof c C) (k : ℝ),
    0 < k → k ≤ k1 → OF P K k := by
  obtain ⟨K1, hK1, h1⟩ := outer_bounds hc hC 1 one_pos
  have hC0 : 0 < C := by linarith
  have hKD : 0 < KD c C := by unfold KD KG; positivity
  set k1 := min 1 (min (c ^ 2 / (2 * C ^ 2 * K1)) (min (c / (2 * C * KD c C)) 1)) with hk1
  have hk10 : 0 < k1 := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) one_pos))
  set K := K1 * (2 * C ^ 2 / c ^ 2) + 8 * C * Real.exp 1 * C / c ^ 2 + K1 with hK
  have t1 : 0 ≤ K1 * (2 * C ^ 2 / c ^ 2) := by positivity
  have t2 : 0 ≤ 8 * C * Real.exp 1 * C / c ^ 2 := by positivity
  refine ⟨K, k1, by linarith, hk10, min_le_left _ _, fun P k hk hkk => ?_⟩
  have hk1' : k ≤ 1 := hkk.trans (min_le_left _ _)
  have hb := P.b_pos; have hB := P.B_pos; have hcb := P.b_ge; have hBC := P.B_le; have hbC := P.b_le
  have o := h1 P k hk hk1'
  have a0 : c ^ 2 / C ^ 2 / k ≤ P.b ^ 2 / (P.B ^ 2 * k) := by
    rw [div_div]; gcongr
  have a1 : K1 ≤ c ^ 2 / C ^ 2 / k / 2 := by
    have : k ≤ c ^ 2 / (2 * C ^ 2 * K1) := hkk.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    rw [div_div, div_div, le_div_iff₀ (by positivity)]; linarith
  have hDl : c ^ 2 / C ^ 2 / k / 2 ≤ P.D k := by have := (abs_le.1 o.D_asym).1; linarith
  have hD : 0 < P.D k := lt_of_lt_of_le (by positivity) hDl
  have hDi : 1 / P.D k ≤ 2 * C ^ 2 / c ^ 2 * k := by
    calc _ ≤ 1 / (c ^ 2 / C ^ 2 / k / 2) := by gcongr
      _ = _ := by field_simp
  refine ⟨hD, hDi.trans ?_, fun x hx => ?_, fun x hx => ?_, ?_, o.D_asym.trans (by linarith)⟩
  · gcongr
    have : 1 * (2 * C ^ 2 / c ^ 2) ≤ K1 * (2 * C ^ 2 / c ^ 2) := by gcongr
    linarith
  · rw [abs_div, abs_of_pos hD, div_eq_mul_one_div]
    calc _ ≤ (K1 / k * Real.exp (-(k * x))) * (2 * C ^ 2 / c ^ 2 * k) := by
          gcongr; exact o.e_le x hx
      _ = K1 * (2 * C ^ 2 / c ^ 2) * Real.exp (-(k * x)) := by field_simp
      _ ≤ _ := by gcongr; linarith
  · rw [abs_div, abs_of_pos hD, div_eq_mul_one_div]
    calc _ ≤ (K1 / k * Real.exp (-(k * x)) * (Real.exp (-(c / 2 * x)) + k)) * (2 * C ^ 2 / c ^ 2 * k) := by
          gcongr; exact o.e1_le x hx
      _ = K1 * (2 * C ^ 2 / c ^ 2) * (Real.exp (-(k * x)) * (Real.exp (-(c / 2 * x)) + k)) := by field_simp
      _ ≤ _ := by gcongr; linarith
  · -- lower bound at `x = 1`
    have hm := P.minf_pos hk
    obtain ⟨m1, -⟩ := P.mm_compare hk (zero_le_one)
    obtain ⟨-, m2⟩ := P.mm_compare hk (le_refl (0:ℝ))
    rw [P.mm1_zero hk, P.F1_0] at m2
    have hkd : KD c C * k ≤ c / (2 * C) := by
      have : k ≤ c / (2 * C * KD c C) := hkk.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      calc _ ≤ KD c C * (c / (2 * C * KD c C)) := by gcongr
        _ = _ := by field_simp
    have hF1 : c ≤ P.F 1 := by have := P.F_ge 1 zero_le_one; simpa using this
    have hF10 : 0 ≤ P.F 1 := hc.le.trans hF1
    have b1 : c / C ≤ P.F 1 / P.B := by gcongr
    have b2 : P.b / P.B ≤ C / c := by gcongr; exact P.B_ge
    have ex : ∀ y : ℝ, 0 ≤ y → KD c C * k * Real.exp (-(c / 2 * y)) ≤ c / (2 * C) := fun y hy =>
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by have := mul_nonneg hc.le hy; linarith))).trans hkd
    have b3 : c / (2 * C) ≤ P.mm k 1 / P.minf k := by
      have := (abs_le.1 (m1.trans (ex 1 zero_le_one))).1
      have : c / C = c / (2 * C) + c / (2 * C) := by field_simp; ring
      linarith
    have b4 : P.D k / P.minf k ≤ 2 * C / c := by
      have h4 := (abs_le.1 (m2.trans (ex 0 le_rfl))).2
      have h5 : P.D k / P.minf k ≤ (P.D k + k) / P.minf k := by gcongr; linarith
      have h6 : c / (2 * C) ≤ C / c := by
        rw [div_le_div_iff₀ (by positivity) hc]
        have := P.c_le; nlinarith
      have h7 : 2 * C / c = C / c + C / c := by ring
      linarith
    have b5 : P.er k 1 = Real.exp (-k) * P.mm k 1 := by
      unfold Prof.mm; rw [← mul_assoc, ← Real.exp_add]; simp
    have b6 : Real.exp (-1) ≤ Real.exp (-k) := Real.exp_le_exp.2 (by linarith)
    have b7 : Real.exp (-1) * (c / (2 * C)) * P.minf k ≤ P.er k 1 := by
      rw [b5]
      rw [le_div_iff₀ hm] at b3
      calc _ = Real.exp (-1) * (c / (2 * C) * P.minf k) := by ring
        _ ≤ _ := by gcongr
    rw [div_le_iff₀ hm] at b4
    rw [le_div_iff₀ hD, div_mul_eq_mul_div, div_le_iff₀ (by linarith), one_mul]
    have b8 : 8 * C * Real.exp 1 * C / c ^ 2 ≤ K := by linarith
    have b9 : 2 * C / c * P.minf k ≤ (8 * C * Real.exp 1 * C / c ^ 2) * (Real.exp (-1) * (c / (2 * C)) * P.minf k) := by
      have e1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      have : (8 * C * Real.exp 1 * C / c ^ 2) * (Real.exp (-1) * (c / (2 * C)) * P.minf k) = 4 * C / c * (Real.exp 1 * Real.exp (-1)) * P.minf k := by
        field_simp; ring
      rw [this, e1]
      have : 2 * C / c * P.minf k ≤ 4 * C / c * P.minf k := by gcongr; norm_num
      linarith
    calc _ ≤ 2 * C / c * P.minf k := b4
      _ ≤ _ := b9
      _ ≤ P.er k 1 * K := by
          rw [mul_comm]
          gcongr
          exact (P.er_pos hk zero_le_one).le

end

end Tearing
