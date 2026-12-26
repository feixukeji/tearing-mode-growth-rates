import Tearing.Barston

/-! # The constant-flux layer: residuals and value of the energy -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem qe_dom {β : ℂ} (h : Sec β) {E p : ℝ} (hE : 0 ≤ E) {x : ℝ} (hx : 0 < x) :
    x ^ p * ((1 + E * x) * ‖qb β x‖) ≤
      KL * (x ^ p / (1 + ‖β‖ * x ^ 2) ^ 2 + E * (x ^ (p + 1) / (1 + ‖β‖ * x ^ 2) ^ 2)) := by
  have h1 := qb_le h x
  have h2 : 0 ≤ x ^ p := by positivity
  rw [Real.rpow_add hx, Real.rpow_one]
  calc _ ≤ x ^ p * ((1 + E * x) * (KL * (1 / (1 + ‖β‖ * x ^ 2) ^ 2))) := by gcongr
    _ = _ := by ring

theorem qe_int (p : ℝ) (hp : -1 < p) (hp2 : p < 2) : ∃ K, 0 < K ∧ ∀ (β : ℂ) (E : ℝ), Sec β → 0 ≤ E →
    E ≤ √‖β‖ → IntegrableOn (fun x : ℝ => x ^ p * ((1 + E * x) * ‖qb β x‖)) (Ioi 0) ∧
      ∫ x in Ioi (0:ℝ), x ^ p * ((1 + E * x) * ‖qb β x‖) ≤ K * ‖β‖ ^ (-(p + 1) / 2) := by
  obtain ⟨J1, hJ1, h1⟩ := wint (p := p) (n := 2) hp (by norm_num; linarith)
  obtain ⟨J2, hJ2, h2⟩ := wint (p := p + 1) (n := 2) (by linarith) (by norm_num; linarith)
  have hKL := KL_pos
  refine ⟨KL * (J1 + J2), by positivity, fun β E h hE hEa => ?_⟩
  have ha := h.norm_pos
  obtain ⟨i1, l1⟩ := h1 _ ha
  obtain ⟨i2, l2⟩ := h2 _ ha
  have iG := (i1.add (i2.const_mul E)).const_mul KL
  have hm : AEStronglyMeasurable (fun x : ℝ => x ^ p * ((1 + E * x) * ‖qb β x‖)) μp := by
    refine AEStronglyMeasurable.mul ?_ (((continuous_const.add (continuous_const.mul continuous_id)).mul (qb_continuous β).norm).aestronglyMeasurable)
    exact (measurable_id.pow_const p).aestronglyMeasurable
  have hle : ∀ᵐ x ∂μp, ‖x ^ p * ((1 + E * x) * ‖qb β x‖)‖ ≤
      KL * (x ^ p / (1 + ‖β‖ * x ^ 2) ^ 2 + E * (x ^ (p + 1) / (1 + ‖β‖ * x ^ 2) ^ 2)) := by
    filter_upwards [ae_μp_pos] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact qe_dom h hE hx
  have i0 : IntegrableOn (fun x : ℝ => x ^ p * ((1 + E * x) * ‖qb β x‖)) (Ioi 0) := iG.mono' hm hle
  refine ⟨i0, ?_⟩
  have e1 : E * ‖β‖ ^ (-(p + 1 + 1) / 2) ≤ ‖β‖ ^ (-(p + 1) / 2) := by
    calc _ ≤ √‖β‖ * ‖β‖ ^ (-(p + 1 + 1) / 2) := by gcongr
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha]; congr 1; ring
  calc _ ≤ ∫ x in Ioi (0:ℝ), KL * (x ^ p / (1 + ‖β‖ * x ^ 2) ^ 2 + E * (x ^ (p + 1) / (1 + ‖β‖ * x ^ 2) ^ 2)) :=
        integral_mono_ae i0 iG (hle.mono fun x hx => (le_abs_self _).trans hx)
    _ = KL * ((∫ x in Ioi (0:ℝ), x ^ p / (1 + ‖β‖ * x ^ 2) ^ 2) +
          E * ∫ x in Ioi (0:ℝ), x ^ (p + 1) / (1 + ‖β‖ * x ^ 2) ^ 2) := by
        rw [integral_const_mul, integral_add i1 (i2.const_mul E), integral_const_mul]
    _ ≤ KL * (J1 * ‖β‖ ^ (-(p + 1) / 2) + E * (J2 * ‖β‖ ^ (-(p + 1 + 1) / 2))) := by gcongr
    _ = KL * (J1 * ‖β‖ ^ (-(p + 1) / 2) + J2 * (E * ‖β‖ ^ (-(p + 1 + 1) / 2))) := by ring
    _ ≤ KL * (J1 * ‖β‖ ^ (-(p + 1) / 2) + J2 * ‖β‖ ^ (-(p + 1) / 2)) := by gcongr
    _ = _ := by ring

/-- Integrals against the slip `q e`, for polynomially growing test factors. -/
theorem qe_six : ∃ K, 0 < K ∧ ∀ (β : ℂ) (E : ℝ), Sec β → 0 ≤ E → E ≤ √‖β‖ →
    ∀ (f : ℝ → ℂ) (A0 A1 A2 A3 A4 A5 : ℝ), 0 ≤ A0 → 0 ≤ A1 → 0 ≤ A2 → 0 ≤ A3 → 0 ≤ A4 → 0 ≤ A5 →
      (∀ᵐ x ∂μp, ‖f x‖ ≤ (A0 + A1 * x ^ (1/2:ℝ) + A2 * x + A3 * x ^ (5/4:ℝ) + A4 * x ^ (3/2:ℝ) +
        A5 * x ^ (7/4:ℝ)) * ((1 + E * x) * ‖qb β x‖)) →
      ‖∫ x in Ioi (0:ℝ), f x‖ ≤ K * (A0 * ‖β‖ ^ (-(1/2):ℝ) + A1 * ‖β‖ ^ (-(3/4):ℝ) + A2 * ‖β‖ ^ (-1:ℝ) +
        A3 * ‖β‖ ^ (-(9/8):ℝ) + A4 * ‖β‖ ^ (-(5/4):ℝ) + A5 * ‖β‖ ^ (-(11/8):ℝ)) := by
  obtain ⟨J0, hJ0, h0⟩ := qe_int 0 (by norm_num) (by norm_num)
  obtain ⟨J1, hJ1, h1⟩ := qe_int (1/2) (by norm_num) (by norm_num)
  obtain ⟨J2, hJ2, h2⟩ := qe_int 1 (by norm_num) (by norm_num)
  obtain ⟨J3, hJ3, h3⟩ := qe_int (5/4) (by norm_num) (by norm_num)
  obtain ⟨J4, hJ4, h4⟩ := qe_int (3/2) (by norm_num) (by norm_num)
  obtain ⟨J5, hJ5, h5⟩ := qe_int (7/4) (by norm_num) (by norm_num)
  refine ⟨J0 + J1 + J2 + J3 + J4 + J5, by positivity, fun β E h hE hEa f A0 A1 A2 A3 A4 A5 a0 a1 a2 a3 a4 a5 hf => ?_⟩
  obtain ⟨i0, l0⟩ := h0 β E h hE hEa
  obtain ⟨i1, l1⟩ := h1 β E h hE hEa
  obtain ⟨i2, l2⟩ := h2 β E h hE hEa
  obtain ⟨i3, l3⟩ := h3 β E h hE hEa
  obtain ⟨i4, l4⟩ := h4 β E h hE hEa
  obtain ⟨i5, l5⟩ := h5 β E h hE hEa
  rw [show -((0:ℝ) + 1) / 2 = -(1/2) by norm_num] at l0
  rw [show -((1/2:ℝ) + 1) / 2 = -(3/4) by norm_num] at l1
  rw [show -((1:ℝ) + 1) / 2 = -1 by norm_num] at l2
  rw [show -((5/4:ℝ) + 1) / 2 = -(9/8) by norm_num] at l3
  rw [show -((3/2:ℝ) + 1) / 2 = -(5/4) by norm_num] at l4
  rw [show -((7/4:ℝ) + 1) / 2 = -(11/8) by norm_num] at l5
  have ha := h.norm_pos
  set a := ‖β‖
  let G : ℝ → ℝ := fun x => A0 * (x ^ (0:ℝ) * ((1 + E * x) * ‖qb β x‖)) + (A1 * (x ^ (1/2:ℝ) * ((1 + E * x) * ‖qb β x‖)) +
    (A2 * (x ^ (1:ℝ) * ((1 + E * x) * ‖qb β x‖)) + (A3 * (x ^ (5/4:ℝ) * ((1 + E * x) * ‖qb β x‖)) +
    (A4 * (x ^ (3/2:ℝ) * ((1 + E * x) * ‖qb β x‖)) + A5 * (x ^ (7/4:ℝ) * ((1 + E * x) * ‖qb β x‖))))))
  have j5 := i5.const_mul A5
  have j4 := (i4.const_mul A4).add j5
  have j3 := (i3.const_mul A3).add j4
  have j2 := (i2.const_mul A2).add j3
  have j1 := (i1.const_mul A1).add j2
  have iG : IntegrableOn G (Ioi 0) := (i0.const_mul A0).add j1
  refine (norm_integral_le_of_norm_le iG ?_).trans ?_
  · filter_upwards [hf] with x hx
    refine hx.trans (le_of_eq ?_)
    simp only [G, Real.rpow_zero, Real.rpow_one]; ring
  · have e : ∫ x in Ioi (0:ℝ), G x = A0 * (∫ x in Ioi (0:ℝ), x ^ (0:ℝ) * ((1 + E * x) * ‖qb β x‖)) +
        (A1 * (∫ x in Ioi (0:ℝ), x ^ (1/2:ℝ) * ((1 + E * x) * ‖qb β x‖)) +
        (A2 * (∫ x in Ioi (0:ℝ), x ^ (1:ℝ) * ((1 + E * x) * ‖qb β x‖)) +
        (A3 * (∫ x in Ioi (0:ℝ), x ^ (5/4:ℝ) * ((1 + E * x) * ‖qb β x‖)) +
        (A4 * (∫ x in Ioi (0:ℝ), x ^ (3/2:ℝ) * ((1 + E * x) * ‖qb β x‖)) +
          A5 * ∫ x in Ioi (0:ℝ), x ^ (7/4:ℝ) * ((1 + E * x) * ‖qb β x‖))))) := by
      simp only [G]
      refine (integral_add (i0.const_mul A0) j1).trans ?_
      rw [integral_const_mul]; congr 1
      refine (integral_add (i1.const_mul A1) j2).trans ?_
      rw [integral_const_mul]; congr 1
      refine (integral_add (i2.const_mul A2) j3).trans ?_
      rw [integral_const_mul]; congr 1
      refine (integral_add (i3.const_mul A3) j4).trans ?_
      rw [integral_const_mul]; congr 1
      refine (integral_add (i4.const_mul A4) j5).trans ?_
      rw [integral_const_mul, integral_const_mul]
    rw [e]
    have mono : ∀ {A J I y : ℝ}, 0 ≤ A → 0 ≤ y → I ≤ J * y → J ≤ J0 + J1 + J2 + J3 + J4 + J5 →
        A * I ≤ (J0 + J1 + J2 + J3 + J4 + J5) * (A * y) := by
      intro A J I y hA hy h1 h2
      calc A * I ≤ A * (J * y) := by gcongr
        _ ≤ A * ((J0 + J1 + J2 + J3 + J4 + J5) * y) := by gcongr
        _ = _ := by ring
    have m0 := mono a0 (by positivity) l0 (by linarith)
    have m1 := mono a1 (by positivity) l1 (by linarith)
    have m2 := mono a2 (by positivity) l2 (by linarith)
    have m3 := mono a3 (by positivity) l3 (by linarith)
    have m4 := mono a4 (by positivity) l4 (by linarith)
    have m5 := mono a5 (by positivity) l5 (by linarith)
    linarith

end

end Tearing
