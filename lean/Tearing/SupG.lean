import Tearing.SupF

/-! # Lemma 4.1: asymptotics of `J_k` -/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Tearing

noncomputable section

variable {c C : ℝ}

theorem exp1_int {a : ℝ} (ha : 0 < a) : IntegrableOn (fun x => Real.exp (-(a * (x - 1)))) (Ioi 1) ∧ ∫ x in Ioi (1:ℝ), Real.exp (-(a * (x - 1))) = 1 / a := by
  have h := exp_int a ha 1
  have e : ∀ x : ℝ, Real.exp (-(a * (x - 1))) = Real.exp a * Real.exp (-(a * x)) := fun x => by rw [← Real.exp_add]; congr 1; ring
  simp only [e]
  refine ⟨h.1.const_mul _, ?_⟩
  rw [integral_const_mul, h.2, mul_one, ← mul_div_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- lower bound for `J_k` -/
theorem Jk_low (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 0 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ) (hk : 0 < k),
    k * P.B ^ 2 / P.b ^ 2 - K * k ^ 2 ≤ Qr P k (Gk P hk) := by
  have hC0 : 0 < C := by linarith
  have hKG : 0 < KG c C := by unfold KG; positivity
  have hKD : 0 < KD c C := by unfold KD; positivity
  set K1 := C * (C * KD c C + C ^ 2 * KD c C / c * KG c C) with hK1
  have hK1p : 0 < K1 := by positivity
  refine ⟨(2 * C ^ 2 / c + K1) / c ^ 2, by positivity, fun P k hk => ?_⟩
  have hb := P.b_pos; have hB := P.B_pos; have he := P.er_pos hk (zero_le_one); have hm := P.minf_pos hk
  have hbc := P.b_ge; have hBC := P.B_le
  have hF1 := P.F_pos one_pos
  have hF1c : c ≤ P.F 1 := by simpa using P.F_ge 1 zero_le_one
  obtain ⟨i1, -⟩ := P.erF_int hk
  have i1' := i1.mono_set (Ioi_subset_Ioi zero_le_one)
  have e0 : ∀ x, P.er k x = Real.exp (-(k * x)) * P.mm k x := fun x => by unfold Prof.mm; rw [← mul_assoc, ← Real.exp_add]; simp
  have hmm1 := P.mm_pos hk (zero_le_one' ℝ)
  have pw : ∀ x ∈ Ioi (1:ℝ), Real.exp (-(k * (x - 1))) * (P.B ^ 2 - K1 * k) - 2 * C ^ 2 * Real.exp (-(c * x)) ≤ P.F 1 / P.er k 1 * (P.er k x * P.F x) := fun x hx => by
    have hx1 : 1 < x := hx
    have hx0 : 0 ≤ x := by linarith
    set a := P.mm k x / P.minf k with ha
    set a1 := P.mm k 1 / P.minf k with ha1
    have hap : 0 < a := div_pos (P.mm_pos hk hx0) hm
    have ha1p : 0 < a1 := div_pos hmm1 hm
    have b1 := (P.mm_compare hk (zero_le_one' ℝ)).1
    have b2 := (P.mm_compare hk hx0).1
    have l1 : Real.exp (-(c / 2 * 1)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have l2 : Real.exp (-(c / 2 * x)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hc.le hx0; linarith)
    have b1' : a1 ≤ P.F 1 / P.B + KD c C * k := by
      have := (abs_le.1 b1).2
      have : KD c C * k * Real.exp (-(c / 2 * 1)) ≤ KD c C * k * 1 := by gcongr
      linarith
    have b2' : P.F x / P.B - KD c C * k ≤ a := by
      have := (abs_le.1 b2).1
      have : KD c C * k * Real.exp (-(c / 2 * x)) ≤ KD c C * k * 1 := by gcongr
      linarith
    have b3 : a ≤ KG c C := by
      have := (P.mm_bounds hk x hx0).1
      rw [abs_of_pos hm] at this
      rw [ha, div_le_iff₀ hm]; exact (le_abs_self _).trans this
    have q1 : P.B - C ^ 2 * KD c C / c * k ≤ P.F 1 / a1 := by
      rw [le_div_iff₀ ha1p]
      rcases le_or_gt (P.B - C ^ 2 * KD c C / c * k) 0 with h | h
      · exact (mul_nonpos_of_nonpos_of_nonneg h ha1p.le).trans hF1.le
      calc _ ≤ (P.B - P.B ^ 2 * KD c C * k / P.F 1) * (P.F 1 / P.B + KD c C * k) := by
            have h3 : P.B ^ 2 * KD c C * k / P.F 1 ≤ C ^ 2 * KD c C / c * k := by
              rw [mul_div_right_comm]; gcongr
            gcongr
            linarith
        _ = P.F 1 - P.B ^ 2 * KD c C ^ 2 * k ^ 2 / P.F 1 := by field_simp; ring
        _ ≤ P.F 1 := by have : 0 ≤ P.B ^ 2 * KD c C ^ 2 * k ^ 2 / P.F 1 := by positivity
                        linarith
    have hFx := P.F_nonneg hx0; have hFC := P.F_le x hx0
    have q2 : P.F x - (C * KD c C + C ^ 2 * KD c C / c * KG c C) * k ≤ P.F 1 / a1 * a := by
      calc _ ≤ P.B * (P.F x / P.B - KD c C * k) - C ^ 2 * KD c C / c * k * KG c C := by
            have : P.B * (P.F x / P.B - KD c C * k) = P.F x - P.B * KD c C * k := by field_simp
            rw [this]
            have : P.B * KD c C * k ≤ C * KD c C * k := by gcongr
            linarith
        _ ≤ P.B * a - C ^ 2 * KD c C / c * k * a := by gcongr
        _ = (P.B - C ^ 2 * KD c C / c * k) * a := by ring
        _ ≤ _ := by gcongr
    have q3 : P.B ^ 2 - 2 * C ^ 2 * Real.exp (-(c * x)) - K1 * k ≤ P.F 1 / a1 * a * P.F x := by
      have h1 := (sq_diff P hx0).1
      have h2 := (abs_le.1 h1).2
      calc _ ≤ P.F x ^ 2 - K1 * k := by linarith
        _ ≤ (P.F x - (C * KD c C + C ^ 2 * KD c C / c * KG c C) * k) * P.F x := by
            have : (C * KD c C + C ^ 2 * KD c C / c * KG c C) * k * P.F x ≤ (C * KD c C + C ^ 2 * KD c C / c * KG c C) * k * C := by gcongr
            rw [hK1]; linarith
        _ ≤ _ := by gcongr
    have e1 : P.F 1 / P.er k 1 * (P.er k x * P.F x) = Real.exp (-(k * (x - 1))) * (P.F 1 / a1 * a * P.F x) := by
      rw [e0, e0, ha, ha1, show Real.exp (-(k * x)) = Real.exp (-(k * (x - 1))) * Real.exp (-(k * 1)) by rw [← Real.exp_add]; congr 1; ring]
      have := Real.exp_pos (-(k * 1))
      field_simp
    rw [e1]
    have l3 : Real.exp (-(k * (x - 1))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have l4 := Real.exp_pos (-(k * (x - 1)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q3 l4.le)
    have : Real.exp (-(k * (x - 1))) * (2 * C ^ 2 * Real.exp (-(c * x))) ≤ 1 * (2 * C ^ 2 * Real.exp (-(c * x))) := by gcongr
    linarith
  obtain ⟨j1, j2⟩ := exp1_int hk
  obtain ⟨j3, j4⟩ := exp_int c hc 1
  have h1 := setIntegral_mono_on ((j1.mul_const (P.B ^ 2 - K1 * k)).sub (j3.const_mul (2 * C ^ 2))) (i1'.const_mul (P.F 1 / P.er k 1)) measurableSet_Ioi pw
  have h2 : ∫ x in Ioi (1:ℝ), (Real.exp (-(k * (x - 1))) * (P.B ^ 2 - K1 * k) - 2 * C ^ 2 * Real.exp (-(c * x))) =
      1 / k * (P.B ^ 2 - K1 * k) - 2 * C ^ 2 * (Real.exp (-(c * 1)) / c) := by
    rw [integral_sub (j1.mul_const _) (j3.const_mul _), integral_mul_const, integral_const_mul, j2, j4]
  have h1' := h2 ▸ h1
  rw [integral_const_mul] at h1'
  set I := ∫ x in Ioi (1:ℝ), P.er k x * P.F x with hI
  rw [Qr_Gk P hk, jG_eq P hk, ← hI]
  have h3 : 0 ≤ ∫ x in (0:ℝ)..1, (P.F x / P.b) ^ 2 := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have h4 : 2 * C ^ 2 * (Real.exp (-(c * 1)) / c) ≤ 2 * C ^ 2 / c := by
    have : Real.exp (-(c * 1)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc _ ≤ 2 * C ^ 2 * (1 / c) := by gcongr
      _ = _ := by ring
  have h5 : P.B ^ 2 / k - (2 * C ^ 2 / c + K1) ≤ P.F 1 / P.er k 1 * I := by
    have : 1 / k * (P.B ^ 2 - K1 * k) = P.B ^ 2 / k - K1 := by field_simp
    linarith
  have h6 : k ^ 2 / P.b ^ 2 * (P.B ^ 2 / k - (2 * C ^ 2 / c + K1)) ≤ k ^ 2 / P.b ^ 2 * (P.F 1 / P.er k 1 * I) := by gcongr
  have h7 : k ^ 2 / P.b ^ 2 * (P.F 1 / P.er k 1 * I) = k ^ 2 / (P.b * P.er k 1) * I * (P.F 1 / P.b) := by field_simp
  have h8 : k ^ 2 / P.b ^ 2 * (P.B ^ 2 / k - (2 * C ^ 2 / c + K1)) = k * P.B ^ 2 / P.b ^ 2 - (2 * C ^ 2 / c + K1) / P.b ^ 2 * k ^ 2 := by field_simp
  have h9 : (2 * C ^ 2 / c + K1) / P.b ^ 2 * k ^ 2 ≤ (2 * C ^ 2 / c + K1) / c ^ 2 * k ^ 2 := by gcongr
  have h10 : 0 ≤ k ^ 2 * ∫ x in (0:ℝ)..1, (P.F x / P.b) ^ 2 := by positivity
  linarith

/-- upper bound for `J_k`, from the trial function `F(x)e^{-k(x-1)_+}/b` -/
theorem Jk_up (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 0 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ) (hk : 0 < k),
    Qr P k (Gk P hk) ≤ k * P.B ^ 2 / P.b ^ 2 + K * k ^ 2 := by
  have hC0 : 0 < C := by linarith
  refine ⟨2 * (C ^ 2 + 2 * C ^ 2 / c) / c ^ 2, by positivity, fun P k hk => ?_⟩
  have hb := P.b_pos; have hB := P.B_pos; have hbc := P.b_ge
  have hed : ∀ x : ℝ, HasDerivAt (fun x => Real.exp (-(k * (x - 1)))) (-k * Real.exp (-(k * (x - 1)))) x := fun x =>
    ((((hasDerivAt_id' x).sub_const 1).const_mul k).fun_neg.exp).congr_deriv (by ring)
  have hem : MemLp (fun x => ((Real.exp (-(k * (x - 1))) : ℝ) : ℂ)) 2 μp := by
    refine (ek_mem hk (Real.exp k)).ae_eq (Eventually.of_forall fun x => ?_)
    simp only; rw [← Real.exp_add]; congr 2; ring
  have hF' : MemLp (fun x => ((P.F x / P.b * Real.exp (-(k * (x - 1))) : ℝ) : ℂ)) 2 μp := by
    refine (memLp_mul (P.bddF) hem).const_mul ((P.b⁻¹ : ℝ) : ℂ) |>.ae_eq (Eventually.of_forall fun x => ?_)
    push_cast; ring
  have hF1' : MemLp (fun x => ((P.F1 x / P.b * Real.exp (-(k * (x - 1))) + P.F x / P.b * (-k * Real.exp (-(k * (x - 1)))) : ℝ) : ℂ)) 2 μp := by
    refine (((memLp_mul (P.bddF1) hem).const_mul ((P.b⁻¹ : ℝ) : ℂ)).add (hF'.const_mul (-k : ℂ))).ae_eq (Eventually.of_forall fun x => ?_)
    rw [Pi.add_apply]; push_cast; ring
  have cE : Continuous fun x => Real.exp (-(k * (x - 1))) := by fun_prop
  obtain ⟨t, tf, td⟩ := gluo_H1 (u := fun x => P.F x / P.b) (u1 := fun x => P.F1 x / P.b) (v := fun x => P.F x / P.b * Real.exp (-(k * (x - 1))))
    (v1 := fun x => P.F1 x / P.b * Real.exp (-(k * (x - 1))) + P.F x / P.b * (-k * Real.exp (-(k * (x - 1)))))
    (P.F_cont.div_const _) (P.F1_cont.div_const _) (fun x hx => (P.hF x hx).div_const _)
    ((P.F_cont.div_const _).mul cE).continuousOn
    (((P.F1_cont.div_const _).mul cE).add ((P.F_cont.div_const _).mul (continuous_const.mul cE))).continuousOn
    (fun x hx => ((P.hF x (zero_lt_one.trans hx)).div_const _).fun_mul (hed x)) (by simp) (mem_rest hF') (mem_rest hF1')
  -- `Q(t) ≥ Q(G)`
  have t0 : H1.f t 0 = 0 := by rw [tf 0 le_rfl, gluo, if_pos zero_le_one, P.F0]; simp
  have cmp : Qr P k (Gk P hk) ≤ Qr P k t := by
    set χ := t - Gk P hk with hχ
    have χf : ∀ x, 0 ≤ x → x ≤ 1 → H1.f χ x = 0 := fun x hx hx1 => by
      rw [hχ, H1.f_sub, tf x hx, Gk_f P hk hx, Gkf, gluo, gluo, if_pos hx1, if_pos hx1, sub_self]
    have h0 : Qs P k (Gk P hk) χ = 0 := by
      rw [Qs_Gk P hk, χf 0 le_rfl zero_le_one, χf 1 zero_le_one le_rfl, intervalIntegral.integral_congr (g := fun _ => 0) (fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx; simp only; rw [χf x hx.1 hx.2, map_zero, mul_zero])]
      simp
    have h1 : t = Gk P hk + χ := by rw [hχ]; abel
    have h2 : Qs P k t t = Qs P k (Gk P hk) (Gk P hk) + Qs P k χ χ := by
      have h3 : Qs P k χ (Gk P hk) = 0 := by rw [← Qs_conj, h0, map_zero]
      rw [h1, Qs_add_left, Qs_add_right, Qs_add_right, h0, h3]; ring
    rw [Qs_self, Qs_self, Qs_self] at h2
    have h3 : 0 ≤ Qr P k χ := le_trans (by positivity) (Qr_ge P k ⟨χ, χf 0 le_rfl zero_le_one⟩)
    have h4 : Qr P k t = Qr P k (Gk P hk) + Qr P k χ := by exact_mod_cast h2
    linarith
  refine cmp.trans ?_
  rw [Qr_SSq P k ⟨t, t0⟩]
  -- majorant
  set M : ℝ → ℝ := fun x => (Ioc (0:ℝ) 1).indicator (fun _ => C ^ 2) x + ((Ioi (1:ℝ)).indicator (fun x => P.B ^ 2 * Real.exp (-(k * (x - 1)))) x + 2 * C ^ 2 * Real.exp (-(c * x))) with hM
  obtain ⟨j1, j2⟩ := exp1_int hk
  obtain ⟨j1', j2'⟩ := exp1_int (a := 2 * k) (by positivity)
  obtain ⟨j3, j4⟩ := exp_int c hc 0
  set M : ℝ → ℝ := fun x => (Ioc (0:ℝ) 1).indicator (fun _ => C ^ 2) x + ((Ioi (1:ℝ)).indicator (fun x => P.B ^ 2 * Real.exp (-(2 * k * (x - 1)))) x + 2 * C ^ 2 * Real.exp (-(c * x))) with hM
  have iM1 : IntegrableOn ((Ioc (0:ℝ) 1).indicator (fun _ => C ^ 2)) (Ioi 0) := by
    have : IntegrableOn (fun _ : ℝ => C ^ 2) (Ioc 0 1) := by simp
    exact (integrable_indicator_iff measurableSet_Ioc).2 this |>.integrableOn
  have iM2 : IntegrableOn ((Ioi (1:ℝ)).indicator (fun x => P.B ^ 2 * Real.exp (-(2 * k * (x - 1))))) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioi).2 (j1'.const_mul _)).integrableOn
  have iM3 : IntegrableOn (fun x => 2 * C ^ 2 * Real.exp (-(c * x))) (Ioi 0) := j3.const_mul _
  have iM : IntegrableOn M (Ioi 0) := iM1.add (iM2.add iM3)
  have hMI : ∫ x in Ioi (0:ℝ), M x = C ^ 2 + (P.B ^ 2 / (2 * k) + 2 * C ^ 2 / c) := by
    have g1 := integral_add iM1 (iM2.add iM3)
    have g2 := integral_add iM2 iM3
    refine (g1.trans (congrArg _ g2)).trans ?_
    rw [setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 Ioc_sub, inter_eq_right.2 (Ioi_subset_Ioi zero_le_one),
      integral_const_mul, integral_const_mul, j2', j4]
    simp; ring
  have bF : ∀ x > 0, (gluo (fun x => P.F x / P.b) (fun x => P.F x / P.b * Real.exp (-(k * (x - 1)))) x) ^ 2 ≤ 1 / P.b ^ 2 * M x := fun x hx => by
    have p1 := Real.exp_pos (-(c * x)); have p2 := P.F_nonneg hx.le; have p3 := P.F_le x hx.le
    rcases le_or_gt x 1 with h | h
    · rw [gluo, if_pos h, hM]; simp only
      rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx, h⟩), indicator_of_notMem (show x ∉ Ioi (1:ℝ) from not_lt.2 h), div_pow, one_div, div_eq_inv_mul]
      gcongr
      have : P.F x ^ 2 ≤ C ^ 2 := by gcongr
      have : 0 ≤ 2 * C ^ 2 * Real.exp (-(c * x)) := by positivity
      linarith
    · rw [gluo, if_neg (not_le.2 h), hM]; simp only
      rw [indicator_of_notMem (fun h' : x ∈ Ioc (0:ℝ) 1 => not_le.2 h h'.2), indicator_of_mem (show x ∈ Ioi (1:ℝ) from h), zero_add]
      have q1 := (abs_le.1 (sq_diff P hx.le).1).1
      have q2 : Real.exp (-(k * (x - 1))) ^ 2 = Real.exp (-(2 * k * (x - 1))) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have q3 : Real.exp (-(2 * k * (x - 1))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have q4 := Real.exp_pos (-(2 * k * (x - 1)))
      rw [mul_pow, q2, div_pow, div_mul_eq_mul_div, one_div, div_eq_inv_mul]
      gcongr
      calc _ ≤ (P.B ^ 2 + 2 * C ^ 2 * Real.exp (-(c * x))) * Real.exp (-(2 * k * (x - 1))) := by gcongr; linarith
        _ = P.B ^ 2 * Real.exp (-(2 * k * (x - 1))) + 2 * C ^ 2 * Real.exp (-(c * x)) * Real.exp (-(2 * k * (x - 1))) := by ring
        _ ≤ P.B ^ 2 * Real.exp (-(2 * k * (x - 1))) + 2 * C ^ 2 * Real.exp (-(c * x)) * 1 := by gcongr
        _ = _ := by ring
  have b1 : ‖H1.toL2 t‖ ^ 2 ≤ 1 / P.b ^ 2 * (C ^ 2 + (P.B ^ 2 / (2 * k) + 2 * C ^ 2 / c)) := by
    rw [H1.norm_toL2_sq, ← hMI, ← integral_const_mul]
    refine setIntegral_mono_on (H1.f_memLp t).norm.integrable_sq (iM.const_mul _) measurableSet_Ioi fun x hx => ?_
    rw [tf x (le_of_lt hx), Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact bF x hx
  have b2 : SSq P t ≤ k ^ 2 * (1 / P.b ^ 2 * (C ^ 2 + (P.B ^ 2 / (2 * k) + 2 * C ^ 2 / c))) := by
    rw [← hMI, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae (ground_state P k ⟨t, t0⟩).1 ((iM.const_mul _).const_mul _) ?_
    filter_upwards [td, ae_μp_pos] with x hd hx
    have hF := P.F_pos hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (bF x hx) (sq_nonneg k))
    rw [hd, tf x hx.le, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rcases le_or_gt x 1 with h | h
    · simp only [gluo, if_pos h]
      rw [show P.F1 x / P.b - P.g x * (P.F x / P.b) = 0 by unfold Prof.g; field_simp; ring, zero_pow two_ne_zero]; positivity
    · simp only [gluo, if_neg (not_le.2 h)]
      refine le_of_eq ?_
      unfold Prof.g; field_simp; ring
  have b3 : k ^ 2 * ‖H1.toL2 t‖ ^ 2 ≤ k ^ 2 * (1 / P.b ^ 2 * (C ^ 2 + (P.B ^ 2 / (2 * k) + 2 * C ^ 2 / c))) := by gcongr
  refine (add_le_add b2 b3).trans ?_
  have e : k ^ 2 * (1 / P.b ^ 2 * (C ^ 2 + (P.B ^ 2 / (2 * k) + 2 * C ^ 2 / c))) + k ^ 2 * (1 / P.b ^ 2 * (C ^ 2 + (P.B ^ 2 / (2 * k) + 2 * C ^ 2 / c))) =
    k * P.B ^ 2 / P.b ^ 2 + 2 * (C ^ 2 + 2 * C ^ 2 / c) / P.b ^ 2 * k ^ 2 := by field_simp; ring
  rw [e]; gcongr

end

end Tearing
