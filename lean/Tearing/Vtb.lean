import Tearing.Vta

/-! # The viscous trial pair: pointwise bounds -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C)

/-- `ξ_a / e = ρ v(x/δ)/(bδ)` -/
def nVr (δ x : ℝ) : ℝ := P.rho x * vv (x / δ) / (P.b * δ)
def nVr1 (δ x : ℝ) : ℝ := (P.rho' x * vv (x / δ) + P.rho x * (vv1 (x / δ) / δ)) / (P.b * δ)
def nVr2 (δ x : ℝ) : ℝ := (P.rho2 x * vv (x / δ) + P.rho' x * (vv1 (x / δ) / δ) +
  (P.rho' x * (vv1 (x / δ) / δ) + P.rho x * (vv2 (x / δ) / δ / δ))) / (P.b * δ)

theorem nVr_deriv (δ : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (nVr P δ) (nVr1 P δ x) x :=
  ((P.rho_deriv hx).mul (lay_deriv vv_d0 δ x)).div_const _
theorem nVr1_deriv (δ : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (nVr1 P δ) (nVr2 P δ x) x :=
  (((P.rho'_deriv hx).mul (lay_deriv vv_d0 δ x)).add ((P.rho_deriv hx).mul ((lay_deriv vv_d1 δ x).div_const δ))).div_const _

theorem nVr_cont (δ : ℝ) : Continuous (nVr P δ) :=
  (P.rho_cont.mul (vv_cont.comp (continuous_id.div_const δ))).div_const _
theorem nVr1_cont (δ : ℝ) : Continuous (nVr1 P δ) :=
  ((P.rho'_cont.mul (vv_cont.comp (continuous_id.div_const δ))).add
    (P.rho_cont.mul ((vv1_cont.comp (continuous_id.div_const δ)).div_const δ))).div_const _
theorem nVr2_cont (δ : ℝ) : ContinuousOn (nVr2 P δ) (Ioi 0) := by
  have h0 := vv_cont.comp (continuous_id.div_const δ)
  have h1 := (vv1_cont.comp (continuous_id.div_const δ)).div_const δ
  have h2 := ((vv2_cont.comp (continuous_id.div_const δ)).div_const δ).div_const δ
  exact ((((P.rho2_cont).mul h0.continuousOn).add (P.rho'_cont.mul h1).continuousOn).add
    ((P.rho'_cont.mul h1).add (P.rho_cont.mul h2)).continuousOn).div_const _

theorem nVr_zero (δ : ℝ) : nVr P δ 0 = 0 := by unfold nVr; simp [vv_zero]

theorem F_nVr {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 0 ≤ x) : P.F x * nVr P δ x = 1 - vq (x / δ) := by
  have h := P.F_rho hx
  have hb := P.b_pos
  rw [vq_eq, nVr, mul_div_assoc', ← mul_assoc, h]; field_simp; ring

set_option maxHeartbeats 1000000 in
theorem nVr_bounds {k : ℝ} (hk : 0 < k) : ∃ K, 0 < K ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ x, 0 < x →
    |nVr P δ x| ≤ K * (gd δ x / δ + 1) ∧ |nVr1 P δ x| ≤ K * (gd δ x / δ ^ 2) ∧ |nVr2 P δ x| ≤ K / δ ^ 3 ∧
      |nVr2 P δ x * P.er k x - vv2 (x / δ) / (P.b * δ ^ 3)| ≤ K * (gd δ x / δ ^ 2) ∧
      |P.F x * P.er k x - P.b * x| ≤ K * x ^ 2 ∧ |P.er k x| ≤ K ∧ |P.er1 k x| ≤ K ∧ |P.er k x - 1| ≤ K * x := by
  obtain ⟨K0, hK0, d0⟩ := vv_decay
  obtain ⟨K1, hK1, d1⟩ := vv1_decay
  obtain ⟨K2, hK2, d2⟩ := vv2_decay
  obtain ⟨KE, hKE, hEB⟩ := EB_of P.c_pos P.C_ge k hk
  have hE := (hEB P k hk le_rfl).1
  set E := KE / k with hEd
  have hE1 : 1 ≤ E := hE.E1
  have hKr := Kr_pos P
  have hC := P.C_pos; have hc := P.c_pos; have hb := P.b_pos
  set R2 := C ^ 2 / c * (1 + 1 / c) + 2 * C * Kr c C / c with hR2
  have hR20 : 0 < R2 := by positivity
  set A := 1 + Kr c C with hA
  have hA1 : 1 ≤ A := by linarith
  set S := (A + R2) * (K0 + K1 + K2) * E * (1 + 3) / P.b with hS
  have hS0 : 0 < S := by positivity
  set S2 := (Kr c C * E + E) * K2 / P.b with hS2
  have hS20 : 0 < S2 := by positivity
  refine ⟨S + S2 + C * E + 2 * C * (C + Kr c C) + C * Kr c C + E, by positivity, fun δ hδ hδ1 x hx => ?_⟩
  set K := S + S2 + C * E + 2 * C * (C + Kr c C) + C * Kr c C + E with hK
  set g := gd δ x with hg
  have hg0 : 0 < g := gd_pos hδ hx.le
  have hg1 : g ≤ 1 := gd_le hδ hx.le
  have hxg : x * g ≤ δ := x_gd hδ hx.le
  have r0 : |P.rho x| ≤ 1 + Kr c C * x := by
    have := rho_abs P hx.le; rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have r1 := (P.rho'_le x hx.le).2
  have r1' := (P.rho'_le x hx.le).1
  have r2 := P.rho2_le hx
  have v0 := lay_dec d0 hδ hx.le
  have v1 := lay_dec d1 hδ hx.le
  have v2 := lay_dec d2 hδ hx.le
  rw [← hg] at v0 v1 v2
  rw [pow_one] at v0
  have hrg : |P.rho x| * g ≤ g + Kr c C * δ := by
    calc _ ≤ (1 + Kr c C * x) * g := by gcongr
      _ = g + Kr c C * (x * g) := by ring
      _ ≤ _ := by gcongr
  have hrgA : |P.rho x| * g ≤ A := by
    refine hrg.trans ?_
    have : Kr c C * δ ≤ Kr c C * 1 := by gcongr
    linarith
  have hee := hE.e_le x hx.le
  have hd1 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hKS : S ≤ K := by
    have : 0 ≤ S2 + C * E + 2 * C * (C + Kr c C) + C * Kr c C + E := by positivity
    linarith
  -- common term sizes
  have T0 : ∀ q ≥ 0, q ≤ A + R2 → q * (K0 + K1 + K2) / P.b ≤ S / 4 := fun q hq h => by
    calc _ ≤ (A + R2) * (K0 + K1 + K2) / P.b * 1 := by rw [mul_one]; gcongr
      _ ≤ (A + R2) * (K0 + K1 + K2) / P.b * E := by gcongr
      _ = S / 4 := by rw [hS]; ring
  have t1 : |P.rho x * vv (x / δ)| ≤ (g + Kr c C * δ) * K0 := by
    rw [abs_mul]
    calc _ ≤ |P.rho x| * (K0 * g) := by gcongr
      _ = |P.rho x| * g * K0 := by ring
      _ ≤ _ := by gcongr
  have t2 : |P.rho' x * vv (x / δ)| ≤ Kr c C * (K0 * g) := by rw [abs_mul]; gcongr
  have t3 : |P.rho x * (vv1 (x / δ) / δ)| ≤ A * K1 * g / δ := by
    rw [abs_mul, abs_div, abs_of_pos hδ]
    calc _ ≤ |P.rho x| * (K1 * g ^ 2 / δ) := by gcongr
      _ = |P.rho x| * g * (K1 * g / δ) := by ring
      _ ≤ A * (K1 * g / δ) := by gcongr
      _ = _ := by ring
  have t4 : |P.rho2 x * vv (x / δ)| ≤ R2 * (K0 * g) := by rw [abs_mul]; gcongr
  have t5 : |P.rho' x * (vv1 (x / δ) / δ)| ≤ Kr c C * K1 * g / δ := by
    rw [abs_mul, abs_div, abs_of_pos hδ]
    calc _ ≤ Kr c C * (K1 * g ^ 2 / δ) := by gcongr
      _ = Kr c C * K1 * g / δ * g := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hg1
  have t6 : |P.rho x * (vv2 (x / δ) / δ / δ)| ≤ A * K2 * g / δ ^ 2 := by
    rw [abs_mul, abs_div, abs_div, abs_of_pos hδ]
    calc _ ≤ |P.rho x| * (K2 * g ^ 3 / δ / δ) := by gcongr
      _ = |P.rho x| * g * (K2 * g / δ ^ 2) * g := by field_simp
      _ ≤ A * (K2 * g / δ ^ 2) * 1 := by gcongr
      _ = _ := by ring
  have hbd : 0 < P.b * δ := by positivity
  have ad : ∀ y, |y / (P.b * δ)| = |y| / (P.b * δ) := fun y => by rw [abs_div, abs_of_pos hbd]
  have hd2 : 1 / δ ≤ 1 / δ ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, hee.trans ?_, (hE.e1_le x hx.le).trans ?_, (hE.e_sub hk hx.le).trans ?_⟩
  · rw [nVr, ad, div_le_iff₀ hbd]
    refine t1.trans ?_
    calc _ ≤ (A * g + A * δ) * K0 := by gcongr <;> nlinarith
      _ = A * K0 / P.b * (g / δ + 1) * (P.b * δ) := by field_simp
      _ ≤ S / 4 * (g / δ + 1) * (P.b * δ) := by
          have : A * K0 / P.b ≤ S / 4 := le_trans (by gcongr; linarith) (T0 A (by positivity) (by linarith))
          gcongr
      _ ≤ _ := by gcongr; linarith
  · rw [nVr1, ad, div_le_iff₀ hbd]
    refine (abs_add_le _ _).trans ((add_le_add t2 t3).trans ?_)
    calc _ = Kr c C * K0 * g * 1 + A * K1 * g / δ := by ring
      _ ≤ A * K0 * g * (1 / δ) + A * K1 * g / δ := by gcongr; linarith
      _ = A * (K0 + K1) / P.b * (g / δ ^ 2) * (P.b * δ) := by field_simp
      _ ≤ S / 4 * (g / δ ^ 2) * (P.b * δ) := by
          have q : K0 + K1 ≤ K0 + K1 + K2 := by linarith
          have : A * (K0 + K1) / P.b ≤ S / 4 := le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q (by positivity)) hb.le) (T0 A (by positivity) (by linarith))
          gcongr
      _ ≤ _ := by gcongr; linarith
  · rw [nVr2, ad, div_le_iff₀ hbd]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t4 t5)) ((abs_add_le _ _).trans (add_le_add t5 t6))).trans ?_)
    have m1 : R2 * (K0 * g) ≤ (A + R2) * (K0 + K1 + K2) / δ ^ 2 := by
      calc _ ≤ (A + R2) * ((K0 + K1 + K2) * 1) * 1 := by rw [mul_one]; gcongr <;> linarith
        _ ≤ (A + R2) * ((K0 + K1 + K2) * 1) * (1 / δ ^ 2) := by gcongr; exact hd1.trans hd2
        _ = _ := by ring
    have m2 : Kr c C * K1 * g / δ ≤ (A + R2) * (K0 + K1 + K2) / δ ^ 2 := by
      calc _ = Kr c C * (K1 * g) * (1 / δ) := by ring
        _ ≤ (A + R2) * ((K0 + K1 + K2) * 1) * (1 / δ ^ 2) := by
            have q1 : Kr c C ≤ A + R2 := by linarith
            have q2 : K1 ≤ K0 + K1 + K2 := by linarith
            exact mul_le_mul (mul_le_mul q1 (mul_le_mul q2 hg1 hg0.le (by positivity)) (by positivity) (by positivity)) hd2 (by positivity) (by positivity)
        _ = _ := by ring
    have m3 : A * K2 * g / δ ^ 2 ≤ (A + R2) * (K0 + K1 + K2) / δ ^ 2 := by
      calc _ = A * (K2 * g) / δ ^ 2 := by ring
        _ ≤ (A + R2) * ((K0 + K1 + K2) * 1) / δ ^ 2 := by gcongr <;> linarith
        _ = _ := by ring
    have h4 := T0 (A + R2) (by positivity) le_rfl
    calc _ ≤ 4 * ((A + R2) * (K0 + K1 + K2) / δ ^ 2) := by linarith
      _ = 4 * ((A + R2) * (K0 + K1 + K2) / P.b) / δ ^ 3 * (P.b * δ) := by field_simp
      _ ≤ S / δ ^ 3 * (P.b * δ) := by gcongr; linarith
      _ ≤ _ := by gcongr
  · have hre : |P.rho x * P.er k x - 1| ≤ (Kr c C * E + E) * x := by
      have e : P.rho x * P.er k x - 1 = (P.rho x - 1) * P.er k x + (P.er k x - 1) := by ring
      rw [e]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      calc _ ≤ Kr c C * x * E + E * x := by
            gcongr
            exacts [(P.rho_sub x hx.le).2, hE.e_sub hk hx.le]
        _ = _ := by ring
    have e : nVr2 P δ x * P.er k x - vv2 (x / δ) / (P.b * δ ^ 3) =
        (P.rho2 x * vv (x / δ) + P.rho' x * (vv1 (x / δ) / δ) + P.rho' x * (vv1 (x / δ) / δ)) * P.er k x / (P.b * δ) +
          (P.rho x * P.er k x - 1) * vv2 (x / δ) / (P.b * δ ^ 3) := by
      unfold nVr2; field_simp; ring
    rw [e]
    have p1 : |(P.rho2 x * vv (x / δ) + P.rho' x * (vv1 (x / δ) / δ) + P.rho' x * (vv1 (x / δ) / δ)) * P.er k x / (P.b * δ)| ≤ S * (g / δ ^ 2) := by
      rw [ad, div_le_iff₀ hbd, abs_mul]
      have q := (abs_add_le (P.rho2 x * vv (x / δ) + P.rho' x * (vv1 (x / δ) / δ)) (P.rho' x * (vv1 (x / δ) / δ))).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add t4 t5)) t5)
      calc _ ≤ (R2 * (K0 * g) + Kr c C * K1 * g / δ + Kr c C * K1 * g / δ) * E := by gcongr
        _ = (R2 * K0 * 1 + Kr c C * K1 * (1 / δ) + Kr c C * K1 * (1 / δ)) * g * E := by ring
        _ ≤ ((A + R2) * (K0 + K1 + K2) * (1 / δ) + (A + R2) * (K0 + K1 + K2) * (1 / δ) + (A + R2) * (K0 + K1 + K2) * (1 / δ)) * g * E := by
            gcongr <;> linarith
        _ = 3 / 4 * S * (g / δ ^ 2) * (P.b * δ) := by rw [hS]; field_simp; ring
        _ ≤ _ := by gcongr; linarith
    have p2 : |(P.rho x * P.er k x - 1) * vv2 (x / δ) / (P.b * δ ^ 3)| ≤ S2 * (g / δ ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos (show 0 < P.b * δ ^ 3 by positivity), div_le_iff₀ (by positivity)]
      calc _ ≤ (Kr c C * E + E) * x * (K2 * g ^ 3) := by gcongr
        _ = (Kr c C * E + E) * K2 * (x * g) * g * g := by ring
        _ ≤ (Kr c C * E + E) * K2 * δ * g * 1 := by gcongr
        _ = _ := by rw [hS2]; field_simp
    refine (abs_add_le _ _).trans ((add_le_add p1 p2).trans ?_)
    rw [← add_mul]; gcongr
    have : 0 ≤ C * E + 2 * C * (C + Kr c C) + C * Kr c C + E := by positivity
    linarith
  · have e : P.F x * P.er k x - P.b * x = P.F x * (P.er k x - 1) - P.F x * (P.rho x - 1) := by
      have := P.F_rho hx.le; linear_combination this
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (P.F_nonneg hx.le)]
    calc _ ≤ C * x * (E * x) + C * x * (Kr c C * x) := by
          gcongr
          exacts [P.F_le_mul hx.le, hE.e_sub hk hx.le, P.F_le_mul hx.le, (P.rho_sub x hx.le).2]
      _ = (C * E + C * Kr c C) * x ^ 2 := by ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ S + S2 + 2 * C * (C + Kr c C) + E := by positivity
          linarith
  · have : 0 ≤ S + S2 + C * E + 2 * C * (C + Kr c C) + C * Kr c C := by positivity
    linarith
  · have : 0 ≤ S + S2 + C * E + 2 * C * (C + Kr c C) + C * Kr c C := by positivity
    linarith
  · have : 0 ≤ S + S2 + C * E + 2 * C * (C + Kr c C) + C * Kr c C := by positivity
    gcongr; linarith

end

end Tearing
