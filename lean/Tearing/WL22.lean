import Tearing.WL21

/-! # Whole line, small wavenumbers: constant resistivity -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- completing the square with a corrected slip `v = w + (η/z)Φ`, `R = y - Φ` -/
theorem slip_id {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : z ≠ 0) (w y Φ : L2) :
    ‖z‖ ^ 2 / η * ‖w‖ ^ 2 + (conj z * ⟪w, y⟫).re = ‖z‖ ^ 2 / η * ‖w + (η / z : ℂ) • Φ‖ ^ 2 + (conj z * ⟪w + (η / z : ℂ) • Φ, y - Φ⟫).re -
      η * (⟪Φ, (z / η : ℂ) • w + y⟫).re := by
  have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hzc : conj z ≠ 0 := by simpa using hz
  have key : ∀ (a b : L2), ((‖z‖ ^ 2 / η * ‖a‖ ^ 2 : ℝ) : ℂ) + conj z * ⟪a, b⟫ = conj z * ⟪a, (z / η : ℂ) • a + b⟫ := fun a b => by
    rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have : ((‖z‖ : ℂ)) ^ 2 = conj z * z := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    push_cast; rw [this]; simp only [RCLike.ofReal_eq_complex_ofReal]; field_simp
  set v := w + (η / z : ℂ) • Φ with hv
  have e1 : (z / η : ℂ) • v + (y - Φ) = (z / η : ℂ) • w + y := by
    rw [hv, smul_add, smul_smul, show (z / η * (η / z) : ℂ) = 1 by field_simp, one_smul]; abel
  have e2 : conj z * ⟪v, (z / η : ℂ) • w + y⟫ = conj z * ⟪w, (z / η : ℂ) • w + y⟫ + η * ⟪Φ, (z / η : ℂ) • w + y⟫ := by
    rw [hv, inner_add_left, inner_smul_left, map_div₀, Complex.conj_ofReal]; field_simp
  have a1 := congrArg Complex.re (key w y)
  have a2 := congrArg Complex.re (key v (y - Φ))
  rw [e1, e2] at a2
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at a1 a2
  linarith

theorem conj_add_re (z a b : ℂ) : (conj z * (a + b)).re = (conj z * a).re + (conj z * b).re := by rw [mul_add, Complex.add_re]

/-- energy identity with the corrected slip -/
theorem slipL {P1 P2 : Prof c C} {k η : ℝ} (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) {U : HR} (hU : ∀ W, ⟪W, PcL P1 P2 k η z U⟫ = 0) (Φ1 Φ2 : H10) :
    z.re * (QtL P1 P2 k U + ‖z‖ ^ 2 / k ^ 2 * NtL k U) +
      ‖z‖ ^ 2 / η * (‖wS P1 (HR.P U) + (η / z : ℂ) • H1.toL2 (Φ1:H1)‖ ^ 2 + ‖wS P2 (HR.M U) + (η / z : ℂ) • H1.toL2 (Φ2:H1)‖ ^ 2) +
      ((conj z * ⟪wS P1 (HR.P U) + (η / z : ℂ) • H1.toL2 (Φ1:H1), Vs P1 (HR.P U) - H1.toL2 (Φ1:H1)⟫).re +
       (conj z * ⟪wS P2 (HR.M U) + (η / z : ℂ) • H1.toL2 (Φ2:H1), Vs P2 (HR.M U) - H1.toL2 (Φ2:H1)⟫).re) +
      η * ((Qs P1 k (HS.p (HR.P U)) (Φ1:H1)).re + (Qs P2 k (HS.p (HR.M U)) (Φ2:H1)).re) = 0 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  obtain ⟨W, W1, W2⟩ := HR.glue (HS.mk (Φ1:H1) 0) (HS.mk (Φ2:H1) 0) (by simp only [HS.p_mk]; exact (show H1.f (Φ1:H1) 0 = 0 from Φ1.2).trans (show H1.f (Φ2:H1) 0 = 0 from Φ2.2).symm) (by
    simp only [HS.x_mk]; rw [show H1.f (0:H1) 0 = 0 from (H1.ev 0).map_zero, neg_zero])
  have hw : ∀ (P : Prof c C) (Φ : H1), wS P (HS.mk Φ 0) = H1.toL2 Φ := fun P Φ => by
    have : wS P (HS.mk Φ 0) = H1.toL2 (HS.p (HS.mk Φ 0)) - mulL P.F (H1.toL2 (HS.x (HS.mk Φ 0))) := rfl
    rw [this, HS.p_mk, HS.x_mk, map_zero, map_zero, sub_zero]
  have h1 := hU W
  rw [PcL, inner_sumR, inner_PcS, inner_PcS, W1, W2] at h1
  unfold Pc at h1
  simp only [← wS_apply, HS.p_mk, HS.x_mk] at h1
  have e0 : ∀ P : Prof c C, ∀ Φ : H1, wv P Φ 0 = H1.toL2 Φ := fun P Φ => by rw [← hw P Φ, wS_apply, HS.p_mk, HS.x_mk]
  have e00 : ∀ u : H1, ipk k u 0 = 0 := fun u => by unfold ipk; simp
  rw [e0, e0, e00, e00] at h1
  have h2 := congrArg Complex.re h1
  simp only [mul_zero, add_zero, Complex.add_re, Complex.zero_re] at h2
  have h3 := energyL (hU U)
  rw [conj_add_re] at h3
  have s1 := slip_id hη hz0 (wS P1 (HR.P U)) (Vs P1 (HR.P U)) (H1.toL2 (Φ1:H1))
  have s2 := slip_id hη hz0 (wS P2 (HR.M U)) (Vs P2 (HR.M U)) (H1.toL2 (Φ2:H1))
  unfold WtL at h3
  unfold Vs at s1 s2 h3 ⊢
  linear_combination h3 - s1 - s2 + η * h2

/-- the arithmetic after `slipL` -/
theorem slip_ar {t r s η k Q N W1 W2 R1 R2 X1 X2 Y Yb : ℝ} (hη : 0 < η) (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) (hN : 0 ≤ N)
    (h : t * (Q + r ^ 2 / k ^ 2 * N) + r ^ 2 / η * (W1 ^ 2 + W2 ^ 2) + (X1 + X2) + η * Y = 0)
    (hX1 : |X1| ≤ r * (W1 * R1)) (hX2 : |X2| ≤ r * (W2 * R2)) (hY : |Y| ≤ Yb) :
    Q + s ^ 2 / k ^ 2 * N + s / η / 2 * (W1 ^ 2 + W2 ^ 2) ≤ η / s * ((R1 ^ 2 + R2 ^ 2) / 2 + Yb) := by
  have ht : 0 < t := hs.trans_le hst
  have hr : 0 < r := ht.trans_le htr
  have hYb : 0 ≤ Yb := (abs_nonneg _).trans hY
  have a : ∀ W R : ℝ, r * (W * R) ≤ r ^ 2 / (2 * η) * W ^ 2 + η / 2 * R ^ 2 := fun W R => by
    have : 0 ≤ (r * W - η * R) ^ 2 / (2 * η) := by positivity
    have e : (r * W - η * R) ^ 2 / (2 * η) = r ^ 2 / (2 * η) * W ^ 2 + η / 2 * R ^ 2 - r * (W * R) := by field_simp; ring
    linarith
  have b1 := (abs_le.1 (hX1.trans (a W1 R1))).1
  have b2 := (abs_le.1 (hX2.trans (a W2 R2))).1
  have b3 := mul_le_mul_of_nonneg_left (abs_le.1 hY).1 hη.le
  have e1 : r ^ 2 / η * (W1 ^ 2 + W2 ^ 2) = 2 * (r ^ 2 / (2 * η) * (W1 ^ 2 + W2 ^ 2)) := by field_simp
  have b4 : t * (Q + r ^ 2 / k ^ 2 * N) + r ^ 2 / (2 * η) * (W1 ^ 2 + W2 ^ 2) ≤ η * ((R1 ^ 2 + R2 ^ 2) / 2 + Yb) := by
    rw [e1] at h; nlinarith
  have b5 : t * s ≤ r ^ 2 := by nlinarith
  have b6 : s / η / 2 * (W1 ^ 2 + W2 ^ 2) ≤ r ^ 2 / (2 * η) * (W1 ^ 2 + W2 ^ 2) / t := by
    rw [le_div_iff₀ ht]
    calc _ = t * s / (2 * η) * (W1 ^ 2 + W2 ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have b7 : s ^ 2 / k ^ 2 * N ≤ r ^ 2 / k ^ 2 * N := by gcongr; exact hst.trans htr
  calc _ ≤ Q + r ^ 2 / k ^ 2 * N + r ^ 2 / (2 * η) * (W1 ^ 2 + W2 ^ 2) / t := by linarith
    _ = (t * (Q + r ^ 2 / k ^ 2 * N) + r ^ 2 / (2 * η) * (W1 ^ 2 + W2 ^ 2)) / t := by field_simp
    _ ≤ η * ((R1 ^ 2 + R2 ^ 2) / 2 + Yb) / t := by gcongr
    _ ≤ η * ((R1 ^ 2 + R2 ^ 2) / 2 + Yb) / s := by gcongr
    _ = _ := by ring

theorem VF_mem (P : Prof c C) : MemLp (fun x => ((P.V x * P.F x : ℝ) : ℂ)) 2 μp := by
  have hc := P.c_pos; have hC := P.C_pos
  refine (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.comp (P.V_cont.mul P.F_cont)).aestronglyMeasurable).2 ?_
  refine Integrable.mono' ((exp_int (2 * c) (by positivity) 0).1.const_mul (C ^ 4)) ?_ ?_
  · exact ((Complex.continuous_ofReal.comp (P.V_cont.mul P.F_cont)).norm.pow 2).aestronglyMeasurable
  · refine ae_μp fun x hx => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖((P.V x * P.F x : ℝ) : ℂ)‖ ^ 2 ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.F_nonneg hx.le)]
    calc _ ≤ (C * Real.exp (-(c * x)) * C) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (P.F_nonneg hx.le)) (mul_le_mul (P.V_dec x hx.le) (P.F_le x hx.le) (P.F_nonneg hx.le) (by positivity)) 2
      _ = C ^ 4 * (Real.exp (-(c * x)) * Real.exp (-(c * x))) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf

/-- `V F` in `L²` -/
def VFL (P : Prof c C) : L2 := (VF_mem P).toLp _

/-- `‖Vψ - f V F‖ ≤ K(|p| + √Q(χ))` -/
theorem Vs_side (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ) (W : HS),
    ‖Vs P W - faS P W • VFL P‖ ≤ K * (‖H1.f (HS.p W) 0‖ + √(Qr P k (chS P W))) := by
  obtain ⟨K1, hK1, h1⟩ := e1_facts hc hC
  obtain ⟨J, hJ, iJ, lJ⟩ := exp_lin (a := 2 * c) (by positivity)
  have hC0 : 0 < C := by linarith
  set K2 := C * (K1 + C / c) with hK2
  have hK20 : 0 < K2 := by positivity
  refine ⟨1 + K2 * √J, by have := Real.sqrt_nonneg J; nlinarith [mul_nonneg hK20.le this], fun P k W => ?_⟩
  obtain ⟨a1, -, -, -⟩ := h1 P
  set S := ‖H1.f (HS.p W) 0‖ + √(Qr P k (chS P W)) with hS
  have hq := Real.sqrt_nonneg (Qr P k (chS P W))
  have hS0 : 0 ≤ S := by positivity
  have hb : ‖Vs P W - faS P W • VFL P‖ ≤ K2 * √J * S := by
    refine L2_norm_le_of (G := fun x => (K2 * S) ^ 2 * ((1 + x) ^ 2 * Real.exp (-(2 * c * x)))) (by positivity) ?_
      (iJ.const_mul _) ?_
    · filter_upwards [Lp.coeFn_sub (Vs P W) (faS P W • VFL P), Lp.coeFn_smul (faS P W) (VFL P), (VF_mem P).coeFn_toLp, mulL_ae P.bddV (H1.toL2 (HS.p W)), H1.ae_eq (HS.p W), ae_μp_pos] with x b1 b2 b3 a b hx
      have hx0 : 0 ≤ x := le_of_lt hx
      have e : (Vs P W - faS P W • VFL P : L2) x = P.V x * (H1.f (HS.p W) 0 * H1.f (P.e 1) x + (H1.f (chS P W : H1) x - faS P W * P.F x)) := by
        have b4 : Vs P W x = P.V x * H1.f (HS.p W) x := by rw [Vs, a, b]
        have b5 : H1.f (HS.p W) x = H1.f (chS P W : H1) x + H1.f (HS.p W) 0 * H1.f (P.e 1) x := by
          conv_lhs => rw [p_chS P W]
          rw [H1.f_add, H1.f_smul]
        rw [b1, Pi.sub_apply, b2, Pi.smul_apply, b4, b5, VFL, b3, smul_eq_mul]; push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have b1 : ‖H1.f (HS.p W) 0 * H1.f (P.e 1) x + (H1.f (chS P W : H1) x - faS P W * P.F x)‖ ≤ (K1 + C / c) * (1 + x) * S := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        have b3 := a1 x hx0
        have b4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        calc _ ≤ ‖H1.f (HS.p W) 0‖ * (K1 * 1) + C / c * (1 + x) * √(Qr P k (chS P W)) := by gcongr; exact b3.trans (by gcongr); exact chS_q P k W hx
          _ ≤ S * (K1 * (1 + x)) + C / c * (1 + x) * S := by gcongr <;> linarith [norm_nonneg (H1.f (HS.p W) 0)]
          _ = _ := by ring
      have b5 := P.V_dec x hx0
      calc _ ≤ (C * Real.exp (-(c * x)) * ((K1 + C / c) * (1 + x) * S)) ^ 2 := by gcongr
        _ = (K2 * S) ^ 2 * ((1 + x) ^ 2 * (Real.exp (-(c * x)) * Real.exp (-(c * x)))) := by rw [hK2]; ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    · rw [integral_const_mul]
      calc _ ≤ (K2 * S) ^ 2 * J := by gcongr
        _ = _ := by rw [mul_pow (K2 * √J), mul_pow K2 √J, Real.sq_sqrt hJ.le]; ring
  calc _ ≤ K2 * √J * S := hb
    _ ≤ (1 + K2 * √J) * S := by nlinarith

/-- `|Q(ψ, h)| ≤ K_h(|p| + √Q(χ))` for a fixed `h ∈ H¹₀` -/
theorem Qs_side (P : Prof c C) (h : H10) : ∃ K, 0 < K ∧ ‖H1.d (h:H1)‖ ≤ K ∧ ∀ (k : ℝ) (W : HS), 0 < k → k ≤ 1 →
    ‖Qs P k (HS.p W) (h:H1)‖ ≤ K * (‖H1.f (HS.p W) 0‖ + √(Qr P k (chS P W))) := by
  set A := ‖H1.toL2 (P.e 1)‖ * ‖H1.toL2 (h:H1)‖ with hA
  have hA0 : 0 ≤ A := by positivity
  set B := √(Qr P 1 h) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hD := norm_nonneg (H1.d (h:H1))
  refine ⟨A + B + ‖H1.d (h:H1)‖ + 1, by positivity, by linarith, fun k W hk hk1 => ?_⟩
  have hk2 : |k ^ 2 - 1 ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have hh0 : H1.f (h:H1) 0 = 0 := h.2
  have e1 : ‖Qs P k (P.e 1) (h:H1)‖ ≤ A := by
    rw [Qs_change P 1 k, Qs_e P one_pos, hh0, map_zero, mul_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hk2).trans ((norm_inner_le_norm _ _).trans (by rw [hA, mul_comm]))
  have e2 : √(Qr P k h) ≤ B := by
    apply Real.sqrt_le_sqrt
    unfold Qr nk2
    have : k ^ 2 * ‖H1.toL2 (h:H1)‖ ^ 2 ≤ 1 ^ 2 * ‖H1.toL2 (h:H1)‖ ^ 2 := by gcongr
    linarith
  have e3 := Qs_cauchy P k (chS P W) h
  have hq := Real.sqrt_nonneg (Qr P k (chS P W))
  have hp := norm_nonneg (H1.f (HS.p W) 0)
  conv_lhs => rw [p_chS P W]
  rw [Qs_add_left, Qs_smul_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  calc _ ≤ √(Qr P k (chS P W)) * B + ‖H1.f (HS.p W) 0‖ * A := by gcongr; exact e3.trans (by gcongr)
    _ ≤ _ := by nlinarith [mul_nonneg hq hA0, mul_nonneg hq hD, mul_nonneg hp hB0, mul_nonneg hp hD]

end

end Tearing
