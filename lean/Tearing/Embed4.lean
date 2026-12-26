import Tearing.Embed3

/-! # No eigenvalues near the imaginary axis away from the origin -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem S_zero (P : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : z ≠ 0) {U : HH}
    (hU : ∀ W, ⟪W, PcOp P k η z U⟫ = 0) (hw : ‖z‖ / η * ‖wL P U‖ ≤ ‖Vψ P U‖)
    (hn : nk k (HH.x U) ≤ 2 * C * (k / ‖z‖ ^ 2) * ‖Vψ P U‖) (hS : ‖Vψ P U‖ = 0) : U = 0 := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [hS] at hw hn
  have h1 : ‖wL P U‖ = 0 := by
    by_contra h
    have : 0 < ‖wL P U‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    have : 0 < ‖z‖ / η * ‖wL P U‖ := by positivity
    linarith
  have h2 : HH.x U = 0 := by
    have h3 := L2_le_nk hk (HH.x U)
    apply H1.toL2_injective
    rw [map_zero, ← norm_eq_zero]
    by_contra h
    have h4 : 0 < ‖H1.toL2 (HH.x U)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    have := mul_pos hk h4
    rw [mul_zero] at hn; linarith
  refine HH.ext' ?_ (by rw [h2, map_zero])
  have h5 := norm_eq_zero.1 h1
  rw [wL_apply, wv, h2] at h5
  rw [map_zero]
  exact H1.toL2_injective (by simpa using h5)

set_option maxHeartbeats 1000000 in
theorem embed_VF (P : Prof c C) {k d ρ r0 M J : ℝ}
    (hd0 : 0 < d) (hdρ : d ≤ ρ) (hρ0 : 0 < ρ) {f : L2}
    (hf : ∀ᵐ x ∂μp, ‖f x‖ ≤ M) (hJ : ∫ x in Ioi (0:ℝ), (|P.V x| * P.F x) ^ 2 * (ρ ^ 2 / (bf P k r0 x ^ 2 + ρ ^ 2)) ≤ J) :
    ‖mulL P.V (mulL P.F f)‖ ^ 2 ≤ M ^ 2 * J + C ^ 4 / ρ * wq (fun x => bf P k r0 x * hh P k r0 d x) f := by
  have hC0 := P.C_pos
  have hbh : ∀ x, 0 ≤ bf P k r0 x * hh P k r0 d x := fun x => by
    unfold hh; rw [mul_div_assoc']; exact div_nonneg (mul_self_nonneg _) (Real.sqrt_nonneg _)
  have hbc : Continuous (bf P k r0) := continuous_const.add (continuous_const.mul (P.F_cont.pow 2))
  have hbdb : BddM (fun x => bf P k r0 x * hh P k r0 d x) := by
    refine .of_continuous (hbc.mul (hh_C1 P k r0 hd0).cont) ⟨(|r0| + k ^ 2 * C ^ 2) * 1, fun x hx => ?_⟩
    rw [abs_mul]
    have hp : 0 < bf P k r0 x ^ 2 + d ^ 2 := by positivity
    have h2 : |hh P k r0 d x| ≤ 1 := by
      unfold hh
      rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hp), div_le_one (Real.sqrt_pos.2 hp)]
      apply Real.abs_le_sqrt; nlinarith [sq_nonneg d]
    have h3 : |bf P k r0 x| ≤ |r0| + k ^ 2 * C ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ k ^ 2 * P.F x ^ 2)]
      have := P.F_le x (le_of_lt hx); have := P.F_nonneg (le_of_lt hx); gcongr
    exact mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
  have i1 : IntegrableOn (fun x => (|P.V x| * P.F x) ^ 2 * (ρ ^ 2 / (bf P k r0 x ^ 2 + ρ ^ 2))) (Ioi 0) := by
    refine (VF_int P).mono' ?_ ?_
    · exact (((P.V_cont.abs.mul P.F_cont).pow 2).mul (continuous_const.div ((hbc.pow 2).add continuous_const) fun x =>
        (by positivity : (0:ℝ) < bf P k r0 x ^ 2 + ρ ^ 2).ne')).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (sq_nonneg _) (by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (bf P k r0 x)])
  have i2 : IntegrableOn (fun x => bf P k r0 x * hh P k r0 d x * ‖f x‖ ^ 2) (Ioi 0) := wq_int hbdb _
  rw [L2.norm_sq]
  calc _ ≤ ∫ x in Ioi (0:ℝ), (M ^ 2 * ((|P.V x| * P.F x) ^ 2 * (ρ ^ 2 / (bf P k r0 x ^ 2 + ρ ^ 2))) +
          C ^ 4 / ρ * (bf P k r0 x * hh P k r0 d x * ‖f x‖ ^ 2)) := by
        apply integral_mono_ae ((L2.memLp _).norm.integrable_sq) ((i1.const_mul _).add (i2.const_mul _))
        filter_upwards [mulL_ae P.bddV (mulL P.F (f)), mulL_ae P.bddF (f),
          hf, ae_μp_pos] with x a1 a2 hξs hx
        rw [a1, a2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (P.F_nonneg hx.le)]
        set y := ‖f x‖
        have hy : 0 ≤ y := norm_nonneg _
        have hF := P.F_nonneg hx.le
        have hp : 0 < bf P k r0 x ^ 2 + ρ ^ 2 := by positivity
        have s1 : (|P.V x| * (P.F x * y)) ^ 2 = y ^ 2 * ((|P.V x| * P.F x) ^ 2 * (ρ ^ 2 / (bf P k r0 x ^ 2 + ρ ^ 2))) +
            (|P.V x| * P.F x) ^ 2 * (bf P k r0 x ^ 2 / (bf P k r0 x ^ 2 + ρ ^ 2)) * y ^ 2 := by field_simp; ring
        have s2 : bf P k r0 x ^ 2 / (bf P k r0 x ^ 2 + ρ ^ 2) ≤ bf P k r0 x * hh P k r0 d x / ρ := by
          unfold hh
          have hp2 : 0 < bf P k r0 x ^ 2 + d ^ 2 := by positivity
          have hsp := Real.sqrt_pos.2 hp2
          have s3 : √(bf P k r0 x ^ 2 + d ^ 2) ≤ √(bf P k r0 x ^ 2 + ρ ^ 2) := by
            apply Real.sqrt_le_sqrt; gcongr
          have s4 : ρ ≤ √(bf P k r0 x ^ 2 + ρ ^ 2) := by
            apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg (bf P k r0 x)]
          have s5 : √(bf P k r0 x ^ 2 + d ^ 2) * ρ ≤ bf P k r0 x ^ 2 + ρ ^ 2 := by
            calc _ ≤ √(bf P k r0 x ^ 2 + ρ ^ 2) * √(bf P k r0 x ^ 2 + ρ ^ 2) := by gcongr
              _ = _ := Real.mul_self_sqrt hp.le
          rw [mul_div_assoc', div_div, ← sq]
          gcongr
        have s6 : (|P.V x| * P.F x) ^ 2 ≤ C ^ 4 := by
          calc _ ≤ (C * C) ^ 2 := by gcongr; exacts [P.V_le hx.le, P.F_le x hx.le]
            _ = _ := by ring
        have s7 := hbh x
        rw [s1]
        refine add_le_add ?_ ?_
        · show _ ≤ M ^ 2 * ((|P.V x| * P.F x) ^ 2 * (ρ ^ 2 / (bf P k r0 x ^ 2 + ρ ^ 2)))
          gcongr
        · calc _ ≤ C ^ 4 * (bf P k r0 x * hh P k r0 d x / ρ) * y ^ 2 := by gcongr
            _ = _ := by ring
    _ = M ^ 2 * (∫ x in Ioi (0:ℝ), (|P.V x| * P.F x) ^ 2 * (ρ ^ 2 / (bf P k r0 x ^ 2 + ρ ^ 2))) + C ^ 4 / ρ * wq (fun x => bf P k r0 x * hh P k r0 d x) f := by
        rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]; rfl
    _ ≤ _ := by gcongr

/-- total smallness function -/
def Rη (C K0 N Q τ A0 Z d J η : ℝ) : ℝ := 2 * C ^ 2 * (η / τ) ^ 2 +
  Q * ((2 * A0 * η * Z) / d * J * N ^ 2 + K0 * ((1 + K0 + C) * ((η / τ +
    √(√(2 * (η / τ) * N) * N + η / τ * N)) * ((3 * C + C * (2 * K0 * (C * C) / d)) * N))))

set_option maxHeartbeats 1000000 in
/-- no eigenvalues with `|z| ≥ τ` and `Re z = O(η)`; only the level set condition is used -/
theorem no_large_z (hc : 0 < c) (hC : 1 ≤ C) (P : Prof c C) (hP : P.Lev) {ka kb τ A0 : ℝ} (hka : 0 < ka)
    (hτ : 0 < τ) (hA0 : 0 ≤ A0) : ∃ η0, 0 < η0 ∧ ∀ (k η : ℝ) (z : ℂ) (U : HH), ka ≤ k → k ≤ kb →
      0 < η → η ≤ η0 → τ ≤ ‖z‖ → |z.re| ≤ A0 * η → (∀ W, ⟪W, PcOp P k η z U⟫ = 0) →
      ‖z‖ / η * ‖wL P U‖ ≤ ‖Vψ P U‖ → U = 0 := by
  have hC0 : 0 < C := by linarith
  obtain ⟨N, hN, hap⟩ := apriori (ka := ka) (kb := kb) (τ := τ) hc hC hka hτ
  have hN0 : 0 < N := by linarith
  set K0 := kb ^ 2 + 1 with hK0
  have hK00 : 0 < K0 := by positivity
  obtain ⟨ρ, hρ0, hρJ⟩ := lev_unif hP hka (VF_int P) (fun x _ => sq_nonneg _) (ε := 1 / (16 * N ^ 2)) (by positivity)
  set Q := 2 * C ^ 4 / (ρ * ka ^ 2) with hQ
  have hQ0 : 0 < Q := by positivity
  set J := 1 / (8 * (Q * N ^ 2)) with hJ
  have hJ0 : 0 < J := by positivity
  obtain ⟨d1, hd1, hdJ⟩ := lev_unif hP hka (FF1_int P) (fun x _ => abs_nonneg _) (ε := J / (2 * K0)) (by positivity)
  set d := min ρ d1 with hd
  have hd0 : 0 < d := lt_min hρ0 hd1
  set Z := 8 * C ^ 3 + 1 with hZ
  have hZ0 : 0 < Z := by positivity
  obtain ⟨η1, hη1, hR⟩ : ∃ η1, 0 < η1 ∧ ∀ η, 0 < η → η ≤ η1 → Rη C K0 N Q τ A0 Z d J η ≤ 1 / 8 := by
    have h1 : Continuous (Rη C K0 N Q τ A0 Z d J) := by unfold Rη; fun_prop
    have h2 : Rη C K0 N Q τ A0 Z d J 0 = 0 := by unfold Rη; simp
    have h3 := h1.tendsto 0
    rw [h2] at h3
    have h4 := h3.eventually_le_const (by norm_num : (0:ℝ) < 1/8)
    obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 h4
    refine ⟨δ / 2, by positivity, fun η h6 h7 => h5 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos h6]; linarith
  refine ⟨min η1 (min τ (τ / (4 * C))), lt_min hη1 (lt_min hτ (by positivity)), fun k η z U hka' hkb' hη hη0 hz ha hU hw => ?_⟩
  have e1 : η ≤ η1 := hη0.trans (min_le_left _ _)
  have e2 : η ≤ τ := hη0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : η ≤ τ / (4 * C) := hη0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hk : 0 < k := hka.trans_le hka'
  have hz0 : 0 < ‖z‖ := hτ.trans_le hz
  have hzc : z ≠ 0 := norm_pos_iff.1 hz0
  have hk2 : k ^ 2 ≤ K0 := by
    have : k ^ 2 ≤ kb ^ 2 := by gcongr
    rw [hK0]; linarith
  obtain ⟨hn, ξ1, w1, hA⟩ := hap P k η z U hka' hkb' hη e2 hz hU hw
  apply S_zero P hk hη hzc hU hw hn
  set S := ‖Vψ P U‖ with hS
  have hS0 : 0 ≤ S := norm_nonneg _
  have hψ : H1.toL2 (HH.p1 U) = wL P U + mulL P.F (H1.toL2 (HH.x U)) := by rw [wL_apply, wv]; abel
  -- bounded `z`
  by_cases hzZ : 8 * C ^ 3 ≤ ‖z‖ ^ 2
  · have h1 : ‖H1.toL2 (HH.x U)‖ ≤ 2 * C / ‖z‖ ^ 2 * S := by
      have := (L2_le_nk hk (HH.x U)).trans hn
      have h2 : k * ‖H1.toL2 (HH.x U)‖ ≤ k * (2 * C / ‖z‖ ^ 2 * S) := by
        calc _ ≤ _ := this
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 hk
    have h3 : S ≤ C * (η / τ * S + C * (2 * C / ‖z‖ ^ 2 * S)) := by
      calc S ≤ C * ‖H1.toL2 (HH.p1 U)‖ := V_norm_le P _
        _ ≤ _ := by
          rw [hψ]; gcongr
          exact (norm_add_le _ _).trans (add_le_add hA.w_le ((F_norm_le P _).trans (by gcongr)))
    have h4 : C * (η / τ) ≤ 1 / 4 := by
      calc _ ≤ C * (τ / (4 * C) / τ) := by gcongr
        _ = _ := by field_simp
    have h5 : C * (C * (2 * C / ‖z‖ ^ 2)) ≤ 1 / 4 := by
      have : C * (C * (2 * C / ‖z‖ ^ 2)) = 2 * C ^ 3 / ‖z‖ ^ 2 := by ring
      rw [this, div_le_iff₀ (by positivity)]; linarith
    have h6 : C * (η / τ * S + C * (2 * C / ‖z‖ ^ 2 * S)) = (C * (η / τ) + C * (C * (2 * C / ‖z‖ ^ 2))) * S := by ring
    rw [h6] at h3
    nlinarith
  · push Not at hzZ
    have hzZ' : ‖z‖ ≤ Z := by rw [hZ]; nlinarith [sq_nonneg (‖z‖ - 1)]
    have hIm : |(z ^ 2).im| ≤ 2 * A0 * η * Z := by
      have : (z ^ 2).im = 2 * z.re * z.im := by rw [sq, Complex.mul_im]; ring
      rw [this, abs_mul, abs_mul, abs_two]
      have := (Complex.abs_im_le_norm z).trans hzZ'
      calc _ ≤ 2 * (A0 * η) * Z := by gcongr
        _ = _ := by ring
    have hJ1 : ∫ x in Ioi (0:ℝ), |bf' P k x| * (d ^ 2 / (bf P k (z ^ 2).re x ^ 2 + d ^ 2)) ≤ J := by
      have q1 := hdJ d hd0 (min_le_right _ _) k (z ^ 2).re hka'
      have q2 : ∀ x, |bf' P k x| * (d ^ 2 / (bf P k (z ^ 2).re x ^ 2 + d ^ 2)) = 2 * k ^ 2 * (|P.F x * P.F1 x| * (d ^ 2 / (bf P k (z ^ 2).re x ^ 2 + d ^ 2))) := fun x => by
        unfold bf'; rw [abs_mul, abs_of_nonneg (by positivity)]; ring
      simp only [q2]
      rw [integral_const_mul]
      calc _ ≤ 2 * K0 * (J / (2 * K0)) := by
            refine mul_le_mul (by linarith) q1 (setIntegral_nonneg measurableSet_Ioi fun x _ => by positivity) (by positivity)
        _ = _ := by field_simp
    have hI := embed_I P hk hk2 hd0 hN0.le hA hU hIm hJ1
    rw [← hS] at hI
    set r0 := (z ^ 2).re with hr0
    set W1 := wq (fun x => bf P k r0 x * hh P k r0 d x) (H1.d (HH.x U)) with hW1
    set W2 := wq (fun x => bf P k r0 x * hh P k r0 d x) (H1.toL2 (HH.x U)) with hW2
    have hbh : ∀ x, 0 ≤ bf P k r0 x * hh P k r0 d x := fun x => by
      unfold hh; rw [mul_div_assoc']; exact div_nonneg (mul_self_nonneg _) (Real.sqrt_nonneg _)
    have hW10 : 0 ≤ W1 := wq_nonneg (fun x _ => hbh x) _
    -- size of the slip
    have hdw : ‖H1.d (wH P U)‖ ≤ √(√(2 * (η / τ) * N) * N + η / τ * N) * S := by
      have := hA.dw_small hN0.le (by positivity)
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact this
    set E9 := K0 * ((1 + K0 + C) * ((η / τ + √(√(2 * (η / τ) * N) * N + η / τ * N)) *
      ((3 * C + C * (2 * K0 * (C * C) / d)) * N))) with hE9
    have hI2 : ka ^ 2 * W2 ≤ ((1 + 2 * A0 * η * Z / d) * J * N ^ 2 + E9) * S ^ 2 := by
      have hW20 : 0 ≤ W2 := wq_nonneg (fun x _ => hbh x) _
      calc ka ^ 2 * W2 ≤ k ^ 2 * W2 := by gcongr
        _ ≤ W1 + k ^ 2 * W2 := by linarith
        _ ≤ _ := hI
        _ ≤ (1 + 2 * A0 * η * Z / d) * J * N ^ 2 * S ^ 2 +
            K0 * ((1 + K0 + C) * ((η / τ * S + √(√(2 * (η / τ) * N) * N + η / τ * N) * S) *
              ((3 * C + C * (2 * K0 * (C * C) / d)) * (N * S)))) := by gcongr; exact hA.w_le
        _ = _ := by rw [hE9]; ring
    have hVF : ‖mulL P.V (mulL P.F (H1.toL2 (HH.x U)))‖ ^ 2 ≤ (N * S) ^ 2 * (1 / (16 * N ^ 2)) + C ^ 4 / ρ * W2 :=
      embed_VF P hd0 (min_le_left _ _) hρ0 (r0 := r0) (f := H1.toL2 (HH.x U)) (M := N * S)
        ((H1.ae_eq (HH.x U)).mono fun x hx => by rw [hx]; exact hA.ξs x) (hρJ ρ hρ0 le_rfl k r0 hka')
    -- conclusion
    have hS2 : S ^ 2 ≤ 2 * (C * (η / τ * S)) ^ 2 + 2 * ‖mulL P.V (mulL P.F (H1.toL2 (HH.x U)))‖ ^ 2 := by
      have h1 : ‖Vψ P U‖ ≤ C * (η / τ * ‖Vψ P U‖) + ‖mulL P.V (mulL P.F (H1.toL2 (HH.x U)))‖ := by
        have e0 : Vψ P U = mulL P.V (wL P U) + mulL P.V (mulL P.F (H1.toL2 (HH.x U))) := by rw [Vψ, hψ, map_add]
        nth_rewrite 1 [e0]
        exact (norm_add_le _ _).trans (add_le_add ((V_norm_le P _).trans (by gcongr; exact hA.w_le)) le_rfl)
      have h2 : 0 ≤ C * (η / τ * S) := by positivity
      calc _ ≤ (C * (η / τ * S) + ‖mulL P.V (mulL P.F (H1.toL2 (HH.x U)))‖) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (C * (η / τ * S) - ‖mulL P.V (mulL P.F (H1.toL2 (HH.x U)))‖)]
    have hR' := hR η hη e1
    have t2 : Q * (J * N ^ 2) = 1 / 8 := by rw [hJ]; field_simp
    have t3 : 2 * (C ^ 4 / ρ * W2) ≤ Q * ((1 + 2 * A0 * η * Z / d) * J * N ^ 2 + E9) * S ^ 2 := by
      calc _ = Q * (ka ^ 2 * W2) := by rw [hQ]; field_simp
        _ ≤ Q * (((1 + 2 * A0 * η * Z / d) * J * N ^ 2 + E9) * S ^ 2) := by gcongr
        _ = _ := by ring
    have hRe : Rη C K0 N Q τ A0 Z d J η = 2 * C ^ 2 * (η / τ) ^ 2 + Q * ((2 * A0 * η * Z) / d * J * N ^ 2 + E9) := by
      rw [hE9]; unfold Rη; ring
    have hfin : S ^ 2 ≤ (3 / 8) * S ^ 2 := by
      calc S ^ 2 ≤ 2 * (C * (η / τ * S)) ^ 2 + 2 * ((N * S) ^ 2 * (1 / (16 * N ^ 2)) + C ^ 4 / ρ * W2) := hS2.trans (by gcongr)
        _ = 2 * C ^ 2 * (η / τ) ^ 2 * S ^ 2 + 1 / 8 * S ^ 2 + 2 * (C ^ 4 / ρ * W2) := by field_simp; ring
        _ ≤ 2 * C ^ 2 * (η / τ) ^ 2 * S ^ 2 + 1 / 8 * S ^ 2 + Q * ((1 + 2 * A0 * η * Z / d) * J * N ^ 2 + E9) * S ^ 2 := by gcongr
        _ = (Rη C K0 N Q τ A0 Z d J η + Q * (J * N ^ 2) + 1 / 8) * S ^ 2 := by rw [hRe]; ring
        _ ≤ (1 / 8 + 1 / 8 + 1 / 8) * S ^ 2 := by rw [t2]; gcongr
        _ = _ := by ring
    have : S ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

end

end Tearing
