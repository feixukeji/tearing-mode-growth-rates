import Tearing.EnC2
import Tearing.EvEn
import Tearing.SupE

/-! # Lemma 8.1 in the flux variable `χ = ψ/R`: preparations -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

set_option maxHeartbeats 1000000 in
/-- `XC_coer`, with the bounds of the flux at the neutral line and of the outer part -/
theorem XC_coer2 (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) : ∃ t0 > 0, ∃ C1 > 0, ∃ K, 1 ≤ K ∧ t0 * kb ≤ 1 ∧
    ∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ kb → ∀ ψ : H1,
      0 ≤ XC P k (t0 * k) C1 ψ ∧
      ‖mnL (t0 * k) (H1.toL2 ψ)‖ ≤ K * √(k * XC P k (t0 * k) C1 ψ) ∧
      (∀ x, 0 ≤ x → ‖H1.f ψ x‖ ≤ K * √(XC P k (t0 * k) C1 ψ / k) * (1 + √x)) ∧
      ‖mulL P.V (H1.toL2 ψ)‖ ≤ K * √(XC P k (t0 * k) C1 ψ / k) ∧
      nk2 k ψ ≤ K / k * XC P k (t0 * k) C1 ψ ∧
      ‖H1.f ψ 0‖ ^ 2 ≤ 10 * (k * XC P k (t0 * k) C1 ψ) ∧ Qr P k (ψ - H1.f ψ 0 • P.e k) ≤ 2 * XC P k (t0 * k) C1 ψ := by
  obtain ⟨K1, hK1, h1⟩ := EB_of hc hC kb hkb
  obtain ⟨K2, hK2, h2⟩ := H10_pointwise hc hC kb hkb
  obtain ⟨K3, hK3, h3⟩ := wt_L2 hc
  have hC0 : 0 < C := by linarith
  -- `t₀`
  set t0 := min (1 / kb) (min (1 / (2 * K1)) (1 / (64 * K1 * K2 ^ 2 + 1))) with ht0
  have ht : 0 < t0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have t1 : t0 * kb ≤ 1 := by
    calc _ ≤ 1 / kb * kb := by gcongr; exact min_le_left _ _
      _ = 1 := by field_simp
  have t2 : K1 * t0 ≤ 1 / 2 := by
    calc _ ≤ K1 * (1 / (2 * K1)) := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = _ := by field_simp
  have t3 : 64 * K1 * K2 ^ 2 * t0 ≤ 1 := by
    calc _ ≤ 64 * K1 * K2 ^ 2 * (1 / (64 * K1 * K2 ^ 2 + 1)) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have t4 : t0 ≤ 1 := by nlinarith
  obtain ⟨K4, hK4, h4⟩ := wt_L2 (half_pos hc)
  set K5 := 4 * K1 + 2 * K2 * (1 + √kb) with hK5
  have hK50 : 0 < K5 := by positivity
  refine ⟨t0, ht, 16 * K1, by positivity, 1 + K5 + K3 * C * K5 + (kb + C * (K4 * 1 * K5) ^ 2), by
    have : 0 ≤ K5 + K3 * C * K5 + (kb + C * (K4 * 1 * K5) ^ 2) := by positivity
    linarith, t1, fun P k hk hkb' ψ => ?_⟩
  obtain ⟨hE, -, hD⟩ := h1 P k hk hkb'
  set a := t0 * k with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := le_trans (by rw [ha]; gcongr) t1
  set X := XC P k a (16 * K1) ψ with hX
  have hXd : X = Qr P k ψ + 16 * K1 / k * ‖mnL a (H1.toL2 ψ)‖ ^ 2 := rfl
  set μ := ‖mnL a (H1.toL2 ψ)‖ with hμ
  have hμ0 : 0 ≤ μ := norm_nonneg _
  set p := H1.f ψ 0 with hp
  have hvm : ψ - p • P.e k ∈ H10 := by rw [mem_H10, H1.f_sub, H1.f_smul, (P.outer hk).e0, ← hp]; ring
  set v : H10 := ⟨ψ - p • P.e k, hvm⟩ with hv
  have hvc : (v : H1) = ψ - p • P.e k := rfl
  have hQ := Q_split P hk ψ
  rw [← hp, ← hvc] at hQ
  have hqv : 0 ≤ Qr P k v := le_trans (by positivity) (Qr_ge P k v)
  set q := √(Qr P k v) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = Qr P k v := Real.sq_sqrt hqv
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hsk2 : √k ^ 2 = k := Real.sq_sqrt hk.le
  have hst : √t0 ^ 2 = t0 := Real.sq_sqrt ht.le
  have hst1 : t0 ≤ √t0 := by have : √t0 ≤ 1 := Real.sqrt_le_one.2 t4; nlinarith [Real.sqrt_nonneg t0]
  have hvp := h2 P k hk hkb' v
  -- mean of `v`
  have m1 : ‖mnL a (H1.toL2 (v:H1))‖ ≤ 2 * K2 * (√t0 * √k) * q := by
    have := mnL_pt ha0 (v:H1) 0 (G := 2 * K2 * (√t0 * √k) * q) fun x hx hxa => by
      rw [sub_zero]
      refine (hvp x hx).trans ?_
      have e1 : √x ≤ √t0 * √k := by rw [← Real.sqrt_mul ht.le]; exact Real.sqrt_le_sqrt hxa
      have e2 : (√k)⁻¹ * min x 1 ≤ √t0 * √k := by
        calc _ ≤ (√k)⁻¹ * (√t0 * k) := by gcongr; exact (min_le_left _ _).trans (hxa.trans (by rw [ha]; gcongr))
          _ = √t0 * √k := by nth_rw 2 [← hsk2]; field_simp
      calc _ ≤ K2 * (√t0 * √k + √t0 * √k) * q := by gcongr
        _ = _ := by ring
    rwa [sub_zero] at this
  -- mean of `e`
  have m2 : ‖mnL a (H1.toL2 (P.e k)) - 1‖ ≤ 1 / 2 := by
    refine mnL_pt ha0 (P.e k) 1 fun x hx hxa => ?_
    have e1 := hE.e_sub hk hx
    rw [P.f_e hk hx, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine e1.trans ?_
    calc _ ≤ K1 / k * a := by gcongr
      _ = K1 * t0 := by rw [ha]; field_simp
      _ ≤ _ := t2
  have m3 : 1 / 2 ≤ ‖mnL a (H1.toL2 (P.e k))‖ := by
    have := norm_sub_norm_le (1:ℂ) (1 - mnL a (H1.toL2 (P.e k)))
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
  have m4 : ‖p‖ ≤ 2 * μ + 4 * K2 * (√t0 * √k) * q := by
    have e1 : p * mnL a (H1.toL2 (P.e k)) = mnL a (H1.toL2 ψ) - mnL a (H1.toL2 (v:H1)) := by
      rw [hvc]; simp only [map_sub, map_smul, smul_eq_mul]; ring
    have e2 := norm_sub_le (mnL a (H1.toL2 ψ)) (mnL a (H1.toL2 (v:H1)))
    rw [← e1, norm_mul] at e2
    have e3 := mul_le_mul_of_nonneg_left m3 (norm_nonneg p)
    linarith
  have m5 : ‖p‖ ^ 2 ≤ 8 * μ ^ 2 + 32 * K2 ^ 2 * t0 * k * q ^ 2 := by
    calc _ ≤ (2 * μ + 4 * K2 * (√t0 * √k) * q) ^ 2 := by gcongr
      _ ≤ 2 * (2 * μ) ^ 2 + 2 * (4 * K2 * (√t0 * √k) * q) ^ 2 := by nlinarith [sq_nonneg (2 * μ - 4 * K2 * (√t0 * √k) * q)]
      _ = 8 * μ ^ 2 + 32 * K2 ^ 2 * (√t0 ^ 2) * (√k ^ 2) * q ^ 2 := by ring
      _ = _ := by rw [hst, hsk2]
  have m6 : q ^ 2 / 2 + 8 * K1 / k * μ ^ 2 ≤ X := by
    have e1 : P.D k * ‖p‖ ^ 2 ≤ K1 / k * (8 * μ ^ 2 + 32 * K2 ^ 2 * t0 * k * q ^ 2) := by
      calc _ ≤ K1 / k * ‖p‖ ^ 2 := by gcongr; exact (le_abs_self _).trans hD
        _ ≤ _ := by gcongr
    have e2 : K1 / k * (8 * μ ^ 2 + 32 * K2 ^ 2 * t0 * k * q ^ 2) = 8 * K1 / k * μ ^ 2 + (64 * K1 * K2 ^ 2 * t0) * q ^ 2 / 2 := by field_simp; ring
    have e3 : (64 * K1 * K2 ^ 2 * t0) * q ^ 2 ≤ 1 * q ^ 2 := by gcongr
    have e4 : 16 * K1 / k * μ ^ 2 = 8 * K1 / k * μ ^ 2 + 8 * K1 / k * μ ^ 2 := by ring
    rw [hXd, hQ, e4, ← hq2]; linarith
  have hX0 : 0 ≤ X := le_trans (by positivity) m6
  have a0 : 0 ≤ 8 * K1 / k * μ ^ 2 := by positivity
  have a1 : q ^ 2 ≤ 2 * X := by nlinarith
  have a2 : μ ^ 2 ≤ k * X := by
    have : 8 * K1 / k * μ ^ 2 ≤ X := by nlinarith [sq_nonneg q]
    rw [div_mul_eq_mul_div, div_le_iff₀ hk] at this
    nlinarith [sq_nonneg μ]
  have a3 : ‖p‖ ^ 2 ≤ 10 * (k * X) := by
    have : 32 * K2 ^ 2 * t0 * k * q ^ 2 ≤ 1 * (k * (2 * X)) := by
      have : 32 * K2 ^ 2 * t0 ≤ 1 := by nlinarith [show 0 ≤ K2 ^ 2 * t0 by positivity]
      calc _ = 32 * K2 ^ 2 * t0 * (k * q ^ 2) := by ring
        _ ≤ _ := by gcongr
    linarith
  set Y := √(X / k) with hY
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hY2 : Y ^ 2 = X / k := Real.sq_sqrt (by positivity)
  have hYX : k ^ 2 * Y ^ 2 = k * X := by rw [hY2]; field_simp
  have hYX' : (√k * Y) ^ 2 = X := by rw [mul_pow, hsk2, hY2]; field_simp
  have b1 : μ ≤ √(k * X) := Real.le_sqrt_of_sq_le a2
  have b2 : ‖p‖ ≤ 4 * (k * Y) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, hYX]; nlinarith [show 0 ≤ k * X by positivity]
  have b3 : q ≤ 2 * (√k * Y) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, hYX']; linarith
  have pt : ∀ x, 0 ≤ x → ‖H1.f ψ x‖ ≤ K5 * Y * (1 + √x) := fun x hx => by
    have e0 : H1.f ψ x = p * H1.f (P.e k) x + H1.f (v:H1) x := by rw [hvc, H1.f_sub, H1.f_smul]; ring
    have e1 : ‖H1.f (P.e k) x‖ ≤ K1 / k := by
      rw [P.f_e hk hx, Complex.norm_real, Real.norm_eq_abs]; exact hE.e_le x hx
    have hsx := Real.sqrt_nonneg x
    have e2 : ‖H1.f (v:H1) x‖ ≤ 2 * K2 * (1 + √kb) * Y * (1 + √x) := by
      refine (hvp x hx).trans ?_
      calc K2 * (√x + (√k)⁻¹ * min x 1) * q ≤ K2 * (√x + (√k)⁻¹ * 1) * (2 * (√k * Y)) := by gcongr; exact min_le_right _ _
        _ = 2 * K2 * (√x * √k + 1) * Y := by field_simp
        _ ≤ 2 * K2 * (√x * √kb + 1) * Y := by gcongr
        _ ≤ 2 * K2 * ((1 + √kb) * (1 + √x)) * Y := by gcongr; nlinarith [Real.sqrt_nonneg kb]
        _ = _ := by ring
    rw [e0]
    calc _ ≤ ‖p‖ * ‖H1.f (P.e k) x‖ + ‖H1.f (v:H1) x‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 4 * (k * Y) * (K1 / k) + 2 * K2 * (1 + √kb) * Y * (1 + √x) := by gcongr
      _ = 4 * K1 * Y * 1 + 2 * K2 * (1 + √kb) * Y * (1 + √x) := by field_simp
      _ ≤ 4 * K1 * Y * (1 + √x) + 2 * K2 * (1 + √kb) * Y * (1 + √x) := by gcongr; linarith
      _ = _ := by rw [hK5]; ring
  have n0 : 0 ≤ K5 + K3 * C * K5 + (kb + C * (K4 * 1 * K5) ^ 2) := by positivity
  refine ⟨hX0, ?_, fun x hx => ?_, ?_, ?_, a3, by rw [← hvc, ← hq2]; exact a1⟩
  · refine b1.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith))
  · refine (pt x hx).trans ?_
    gcongr
    have : 0 ≤ K3 * C * K5 + (kb + C * (K4 * 1 * K5) ^ 2) := by positivity
    linarith
  · refine (h3 ψ P.V C (K5 * Y) hC0.le (by positivity) P.bddV P.V_dec pt).trans ?_
    calc _ = K3 * C * K5 * Y := by ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ (kb + C * (K4 * 1 * K5) ^ 2) := by positivity
        linarith
  · -- the potential energy
    have hme : BddM (fun x => Real.exp (-(c / 2 * x))) := .of_continuous (by fun_prop) ⟨1, fun x hx => by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by have := mul_pos (half_pos hc) hx; linarith)⟩
    have w1 := h4 ψ (fun x => Real.exp (-(c / 2 * x))) 1 (K5 * Y) zero_le_one (by positivity) hme (fun x _ => by rw [abs_of_pos (Real.exp_pos _), one_mul]) pt
    have w2 : Vq P ψ ≤ C * ‖mulL (fun x => Real.exp (-(c / 2 * x))) (H1.toL2 ψ)‖ ^ 2 := by
      rw [L2.norm_sq, ← integral_const_mul]
      refine integral_mono_ae (Vq_integrable P ψ) (((L2.memLp _).norm.integrable_sq).const_mul C) ?_
      filter_upwards [mulL_ae hme (H1.toL2 ψ), H1.ae_eq ψ, ae_μp_pos] with x e1 e2 hx
      rw [e1, e2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul, ← mul_assoc]
      have : ((2:ℕ):ℝ) * (-(c / 2 * x)) = -(c * x) := by push_cast; ring
      rw [this]
      gcongr
      exact (le_abs_self _).trans (P.V_dec x hx.le)
    have w3 : nk2 k ψ = Qr P k ψ + Vq P ψ := by unfold Qr; ring
    have w4 : Qr P k ψ ≤ X := by rw [hXd]; have : 0 ≤ 16 * K1 / k * μ ^ 2 := by positivity
                                 linarith
    calc nk2 k ψ ≤ X + C * (K4 * 1 * (K5 * Y)) ^ 2 := by
          rw [w3]; exact add_le_add w4 (w2.trans (by gcongr))
      _ = X + C * (K4 * 1 * K5) ^ 2 * Y ^ 2 := by ring
      _ = (k + C * (K4 * 1 * K5) ^ 2) / k * X := by rw [hY2]; field_simp
      _ ≤ _ := by
        have : 0 ≤ K5 + K3 * C * K5 := by positivity
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hk.le) hX0


/-- `‖F'χ - Fχ'‖ + k‖Fχ‖ ≤ K N` (second part of (8.5)) -/
theorem mom_bd (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) : ∃ K, 0 < K ∧ ∀ (P : Prof c C) (k X : ℝ), 0 < k → k ≤ kb → 0 ≤ X → ∀ y : H1,
    ‖H1.f y 0‖ ^ 2 ≤ 10 * (k * X) → Qr P k (y - H1.f y 0 • P.e k) ≤ 2 * X →
    ‖mulL P.F1 (H1.toL2 y) - mulL P.F (H1.d y)‖ + k * ‖mulL P.F (H1.toL2 y)‖ ≤ K * √X := by
  obtain ⟨K, hK, h⟩ := outer_bounds hc hC kb hkb
  have hC0 : 0 < C := by linarith
  refine ⟨2 * C + 4 * (K * C) + (C * 2 + 4 * (C * K)), by positivity, fun P k X hk hkk hX y h1 h2 => ?_⟩
  have hE := h P k hk hkk
  set p := H1.f y 0 with hp
  have hvm : y - p • P.e k ∈ H10 := by rw [mem_H10, H1.f_sub, H1.f_smul, (P.outer hk).e0, ← hp]; ring
  set v : H10 := ⟨y - p • P.e k, hvm⟩ with hv
  have hy : y = (v:H1) + p • P.e k := by rw [hv]; simp
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hsk2 : √k ^ 2 = k := Real.sq_sqrt hk.le
  have hsX := Real.sqrt_nonneg X
  have hsX2 : √X ^ 2 = X := Real.sq_sqrt hX
  have hpb : ‖p‖ ≤ 4 * (√k * √X) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, hsk2, hsX2]; nlinarith [mul_nonneg hk.le hX]
  have hS : √(SSq P v) ≤ 2 * √X := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, hsX2]; have := SSq_le P k v; linarith
  -- weights
  have ex := exp_w_int (a := 2 * k) (by positivity)
  have exq : ∀ {g : L2} {M : ℝ}, 0 ≤ M → (∀ᵐ x ∂μp, ‖g x‖ ≤ M * Real.exp (-(k * x))) → ‖g‖ ≤ M * (√k)⁻¹ := fun {g M} hM hg => by
    refine L2_norm_le_of (by positivity) (G := fun x => M ^ 2 * Real.exp (-(2 * k * x))) ?_ (ex.1.const_mul _) ?_
    · filter_upwards [hg] with x hx
      calc _ ≤ (M * Real.exp (-(k * x))) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    · rw [integral_const_mul, ex.2, mul_pow, inv_pow, hsk2]
      gcongr
      rw [one_div]; gcongr; linarith
  -- the outer solution
  have w1 : ‖mulL P.F1 (H1.toL2 (P.e k)) - mulL P.F (H1.d (P.e k))‖ ≤ K * C * (√k)⁻¹ := by
    refine exq (by positivity) ?_
    filter_upwards [Lp.coeFn_sub (mulL P.F1 (H1.toL2 (P.e k))) (mulL P.F (H1.d (P.e k))), mulL_ae P.bddF1 (H1.toL2 (P.e k)), mulL_ae P.bddF (H1.d (P.e k)),
      H1.ae_eq (P.e k), P.d_e hk, ae_μp_pos] with x a1 a2 a3 a4 a5 hx
    rw [a1, Pi.sub_apply, a2, a3, a4, a5, P.f_e hk hx.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨i1, e1⟩ := P.erF_int hk
    have i2 := i1.mono_set (Ioi_subset_Ioi hx.le)
    have e2 := intervalIntegral.integral_interval_add_Ioi i1 i2
    have e3 := P.wronskian hk hx.le
    have e4 : P.F1 x * P.er k x - P.F x * P.er1 k x = k ^ 2 * ∫ t in Ioi x, P.er k t * P.F t := by
      rw [← e2] at e1; linarith
    obtain ⟨j1, j2⟩ := exp_int k hk x
    have e5 : |∫ t in Ioi x, P.er k t * P.F t| ≤ K / k * C * (Real.exp (-(k * x)) / k) := by
      rw [← j2, ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (j1.const_mul _) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
      have ht0 : 0 ≤ t := hx.le.trans (le_of_lt ht)
      have ht1 := P.F_nonneg ht0
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg ht1]
      calc _ ≤ K / k * Real.exp (-(k * t)) * C := mul_le_mul (hE.e_le t ht0) (P.F_le t ht0) ht1 (by positivity)
        _ = _ := by ring
    rw [e4, abs_mul, abs_of_nonneg (sq_nonneg k)]
    calc _ ≤ k ^ 2 * (K / k * C * (Real.exp (-(k * x)) / k)) := by gcongr
      _ = _ := by field_simp
  have w2 : ‖mulL P.F (H1.toL2 (P.e k))‖ ≤ C * (K / k) * (√k)⁻¹ := by
    refine exq (by positivity) ?_
    filter_upwards [mulL_ae P.bddF (H1.toL2 (P.e k)), H1.ae_eq (P.e k), ae_μp_pos] with x a2 a4 hx
    rw [a2, a4, P.f_e hk hx.le, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (P.F_nonneg hx.le), Real.norm_eq_abs, mul_assoc C]
    gcongr; exacts [P.F_le x hx.le, hE.e_le x hx.le]
  -- the part vanishing at `0`
  have v1 : ‖mulL P.F1 (H1.toL2 (v:H1)) - mulL P.F (H1.d (v:H1))‖ ≤ C * (2 * √X) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hS hC0.le)
    refine L2_norm_le_of (by positivity) (G := fun x => C ^ 2 * ‖H1.d (v:H1) x - P.g x * H1.f (v:H1) x‖ ^ 2) ?_ ((ground_state P k v).1.const_mul _) ?_
    · filter_upwards [Lp.coeFn_sub (mulL P.F1 (H1.toL2 (v:H1))) (mulL P.F (H1.d (v:H1))), mulL_ae P.bddF1 (H1.toL2 (v:H1)), mulL_ae P.bddF (H1.d (v:H1)),
        H1.ae_eq (v:H1), ae_μp_pos] with x a1 a2 a3 a4 hx
      have hFx := P.F_pos hx
      have hFc : (P.F x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hFx.ne'
      rw [a1, Pi.sub_apply, a2, a3, a4]
      have e : (P.F1 x : ℂ) * H1.f (v:H1) x - P.F x * H1.d (v:H1) x = -(P.F x * (H1.d (v:H1) x - P.g x * H1.f (v:H1) x)) := by
        unfold Prof.g; push_cast; field_simp; ring
      rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hFx.le, mul_pow]
      gcongr; exact P.F_le x hx.le
    · rw [integral_const_mul, mul_pow, Real.sq_sqrt (SSq_nonneg P v)]; exact le_rfl
  have v2 : k * ‖mulL P.F (H1.toL2 (v:H1))‖ ≤ C * (2 * √X) := by
    have a1 : ‖mulL P.F (H1.toL2 (v:H1))‖ ≤ C * ‖H1.toL2 (v:H1)‖ := mulL_norm_le P.bddF hC0.le (fun x hx => by rw [abs_of_nonneg (P.F_nonneg hx.le)]; exact P.F_le x hx.le) _
    have a2 : k * ‖H1.toL2 (v:H1)‖ ≤ 2 * √X := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, hsX2]; have := Qr_ge P k v; linarith
    calc _ ≤ k * (C * ‖H1.toL2 (v:H1)‖) := by gcongr
      _ = C * (k * ‖H1.toL2 (v:H1)‖) := by ring
      _ ≤ _ := by gcongr
  have s1 : mulL P.F1 (H1.toL2 y) - mulL P.F (H1.d y) = (mulL P.F1 (H1.toL2 (v:H1)) - mulL P.F (H1.d (v:H1))) + p • (mulL P.F1 (H1.toL2 (P.e k)) - mulL P.F (H1.d (P.e k))) := by
    conv_lhs => rw [hy]
    simp only [map_add, map_smul, smul_sub]; abel
  have s2 : mulL P.F (H1.toL2 y) = mulL P.F (H1.toL2 (v:H1)) + p • mulL P.F (H1.toL2 (P.e k)) := by
    conv_lhs => rw [hy]
    simp only [map_add, map_smul]
  have f1 : ‖mulL P.F1 (H1.toL2 y) - mulL P.F (H1.d y)‖ ≤ C * (2 * √X) + 4 * (√k * √X) * (K * C * (√k)⁻¹) := by
    rw [s1]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul]; gcongr
  have f2 : k * ‖mulL P.F (H1.toL2 y)‖ ≤ C * (2 * √X) + k * (4 * (√k * √X) * (C * (K / k) * (√k)⁻¹)) := by
    rw [s2]
    calc _ ≤ k * (‖mulL P.F (H1.toL2 (v:H1))‖ + ‖p • mulL P.F (H1.toL2 (P.e k))‖) := by gcongr; exact norm_add_le _ _
      _ = k * ‖mulL P.F (H1.toL2 (v:H1))‖ + k * (‖p‖ * ‖mulL P.F (H1.toL2 (P.e k))‖) := by rw [norm_smul]; ring
      _ ≤ _ := by gcongr
  refine (add_le_add f1 f2).trans (le_of_eq ?_)
  field_simp

end

end Tearing
