import Tearing.VA4

/-! # Bound of the residual of the varying-flux trial pair -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- `N + √δ |A|` -/
def NT (P : Prof c C) (k δ κ : ℝ) (m : ℝ → ℝ) (U : HH) : ℝ := NV P k m κ U + √δ * ‖iA P U‖

/-- pointwise bounds of test functions -/
theorem test_bounds (hc : 0 < c) (hC : 1 ≤ C) {l0 l1 M0 : ℝ} (hl0 : 0 < l0) (hM0 : 0 ≤ M0) : ∃ K d1, 1 ≤ K ∧ 0 < d1 ∧ d1 ≤ 1 ∧
    ∀ (P : Prof c C) (k δ l σ κ : ℝ) (m : ℝ → ℝ), VP P l0 l1 M0 d1 k δ l σ κ m → ∀ W : HH,
      0 ≤ NT P k δ κ m W ∧ NV P k m κ W ≤ NT P k δ κ m W ∧ ‖HH.p0 W‖ ≤ K * √δ * NT P k δ κ m W ∧
      (∀ x, 0 ≤ x → ‖H1.f (HH.p1 W) x‖ ≤ K * √δ * (1 + x / δ) * NT P k δ κ m W) ∧
      √κ * nk k (HH.x W) ≤ NT P k δ κ m W ∧
      (∀ x, 0 ≤ x → ‖H1.f (HH.x W) x‖ ≤ K / δ * √x * NT P k δ κ m W) := by
  obtain ⟨K1, d1, hK1, hd1, hd11, h1⟩ := p_bound hc hC (l1 := l1) hl0 hM0
  obtain ⟨K2, hK2, h2⟩ := e1_facts hc hC
  have hKp : 0 < Kp c C := by unfold Kp; have : 0 < C := by linarith
                              positivity
  set K := K1 * K2 + 2 * Kp c C + 1 / (l0 * c) with hK
  have q1 : 0 < 1 / (l0 * c) := by positivity
  have hK12 : 1 ≤ K1 * K2 := by nlinarith
  refine ⟨K, d1, by linarith, hd1, hd11, fun P k δ l σ κ m h W => ?_⟩
  have hδ := h.hδ
  have hδ1 : δ ≤ 1 := h.hδ1.trans hd11
  have hb := P.b_pos; have hl : 0 < l := hl0.trans_le h.hl
  have hκ0 : 0 < κ := by rw [h.hκ]; positivity
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := NV_parts (P := P) (κ := κ) h.hk h.hm0 hκ0.le W
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have hA := norm_nonneg (iA P W)
  set N := NV P k m κ W with hN
  set T := NT P k δ κ m W with hT
  have hT' : T = N + √δ * ‖iA P W‖ := rfl
  have hT0 : 0 ≤ T := by rw [hT']; positivity
  have hNT : N ≤ T := by rw [hT']; have : 0 ≤ √δ * ‖iA P W‖ := by positivity
                         linarith
  have hAT : √δ * ‖iA P W‖ ≤ T := by rw [hT']; linarith
  have hK1' : K1 ≤ K1 * K2 := le_mul_of_one_le_right (by linarith) hK2
  have hp : ‖HH.p0 W‖ ≤ K1 * √δ * T := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (h1 P k δ l σ κ m h W).trans ?_
    rw [← n1]
    have e1 : N ^ 2 + δ * ‖iA P W‖ ^ 2 ≤ T ^ 2 := by
      rw [hT', add_sq, mul_pow, Real.sq_sqrt hδ.le]
      have : 0 ≤ 2 * N * (√δ * ‖iA P W‖) := by positivity
      linarith
    calc _ ≤ K1 * δ * T ^ 2 := by gcongr
      _ ≤ K1 ^ 2 * δ * T ^ 2 := by gcongr; nlinarith
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hδ.le]
  have hx1 : √κ * nk k (HH.x W) ≤ T := by
    refine le_trans ?_ hNT
    rw [hN, NV, nk, ← Real.sqrt_mul hκ0.le]; exact Real.sqrt_le_sqrt n6
  refine ⟨hT0, hNT, hp.trans ?_, fun x hx => ?_, hx1, fun x hx => ?_⟩
  · gcongr; linarith
  · have hX : 0 ≤ x / δ := by positivity
    rw [p1_chi P W, H1.f_add, H1.f_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have b1 := chi_point P k W hx
    have b2 := (h2 P).1 x hx
    have b3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have b4 : √x ≤ √δ * (1 + x / δ) := by
      have : √x = √δ * √(x / δ) := by rw [← Real.sqrt_mul hδ.le]; congr 1; field_simp
      rw [this]; gcongr; exact sqrt_le_one_add hX
    have b5 : min x 1 * ‖iA P W‖ ≤ √δ * (1 + x / δ) * T := by
      calc _ ≤ x * ‖iA P W‖ := by gcongr; exact min_le_left _ _
        _ = √δ * (x / δ) * (√δ * ‖iA P W‖) := by
            have : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
            calc _ = (√δ * √δ) * (x / δ) * ‖iA P W‖ := by rw [this]; field_simp
              _ = _ := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hsδ.le) hAT (by positivity) (by positivity)
    have b6 : √x * √(Qr P k (chi P W)) ≤ √δ * (1 + x / δ) * T := by gcongr; exact n2.trans hNT
    calc _ ≤ Kp c C * (√δ * (1 + x / δ) * T + √δ * (1 + x / δ) * T) + (K1 * √δ * T) * (K2 * 1) := by
          gcongr
          · exact b1.trans (by gcongr)
          · exact b2.trans (by gcongr)
      _ ≤ Kp c C * (√δ * (1 + x / δ) * T + √δ * (1 + x / δ) * T) + (K1 * √δ * (1 + x / δ) * T) * K2 := by
          rw [mul_one]
          have q : K1 * √δ ≤ K1 * √δ * (1 + x / δ) := le_mul_of_one_le_right (by positivity) (by linarith)
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q hT0) (by linarith))
      _ = (K1 * K2 + 2 * Kp c C) * √δ * (1 + x / δ) * T := by ring
      _ ≤ _ := by gcongr; linarith
  · have b1 := H10_le_sqrt k ⟨HH.x W, HH.x_mem W⟩ hx
    have e1 : √κ = l * P.b * δ := by rw [h.hκ, Real.sqrt_sq (by positivity)]
    have b2 : nk k (HH.x W) ≤ 1 / (l0 * c) / δ * T := by
      rw [e1] at hx1
      rw [div_div, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
      refine le_trans ?_ hx1
      have := nk_nonneg k (HH.x W); have := h.hl; have := P.b_ge
      gcongr
    calc _ ≤ √x * nk k (HH.x W) := b1
      _ ≤ √x * (1 / (l0 * c) / δ * T) := by gcongr
      _ = 1 / (l0 * c) / δ * √x * T := by ring
      _ ≤ _ := by gcongr; linarith

/-- integrals `∫ x^p/(1+(x/δ)²)^n ≤ K δ^{p+1}` -/
theorem wintδ {p : ℝ} {n : ℕ} (hp : -1 < p) (hn : p + 1 < 2 * n) : ∃ K, 0 < K ∧ ∀ δ : ℝ, 0 < δ →
    IntegrableOn (fun x : ℝ => x ^ p / (1 + (x / δ) ^ 2) ^ n) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), x ^ p / (1 + (x / δ) ^ 2) ^ n ≤ K * δ ^ (p + 1) := by
  obtain ⟨K, hK, h⟩ := wint hp hn
  refine ⟨K, hK, fun δ hδ => ?_⟩
  obtain ⟨h1, h2⟩ := h ((δ ^ 2)⁻¹) (by positivity)
  have e : (fun x : ℝ => x ^ p / (1 + (δ ^ 2)⁻¹ * x ^ 2) ^ n) = fun x : ℝ => x ^ p / (1 + (x / δ) ^ 2) ^ n := by
    funext x; congr 3; field_simp
  rw [e] at h1 h2
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [← Real.rpow_natCast δ 2, ← Real.rpow_neg hδ.le, ← Real.rpow_mul hδ.le]
  congr 2; push_cast; ring

/-- norms of the remainders in the displacement -/
theorem RA_norm (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) : ∃ K, 1 ≤ K ∧
    ∀ (P : Prof c C) (k δ l : ℝ) (h : TQ P Ko Ki l0 l1 k δ l),
      ‖H1.d (ZA h) - H1.toL2 (QB h) + H1.d (YA h)‖ ≤ K ∧ k * ‖H1.toL2 (ZA h + YA h)‖ ≤ K := by
  obtain ⟨K1, hK1, h1⟩ := zA_bounds hc hC Ki hKi
  obtain ⟨K2, hK2, h2⟩ := y1_bounds hc hC Ko hKo
  have hsc : 0 < √(c / 2) := by positivity
  have hKs : 0 < K2 / √(c / 2) := by positivity
  refine ⟨2 * K1 + K2 / √(c / 2) + K2 + 2 * K2, by linarith, fun P k δ l h => ?_⟩
  have hk := h.hk; have hk1 := h.hk1
  have b1 := h1 P δ l h.hδ h.hδ1 h.hI
  obtain ⟨b2, b3⟩ := h2 P k hk hk1 h.hO
  have hK10 : 0 ≤ K1 := zero_le_one.trans hK1
  have hK20 : 0 ≤ K2 := zero_le_one.trans hK2
  have hsk : √k * √k = k := Real.mul_self_sqrt hk.le
  have hsk0 : 0 < √k := Real.sqrt_pos.2 hk
  have hsk1 : √k ≤ 1 := by rw [Real.sqrt_le_one]; exact hk1
  have n1 : ‖H1.d (ZA h) - H1.toL2 (QB h)‖ ≤ 2 * K1 := by
    refine (memLp_exp1 (rA_cont (P := P) h.l_pos δ) hK10 fun x hx => (b1 x hx).2).2 _ ?_
    have a1 : (H1.d (ZA h) : ℝ → ℂ) =ᵐ[μp] fun x => ((qA P δ l x + rA P δ l x : ℝ) : ℂ) := H1.ofR_d
    filter_upwards [Lp.coeFn_sub (H1.d (ZA h)) (H1.toL2 (QB h)), a1, H1.ae_eq (QB h), ae_μp_pos] with x a b d hx
    rw [a, Pi.sub_apply, b, d, QB, H1.ofR_f (le_of_lt hx)]; push_cast; ring
  have cY : ContinuousOn (y1' P k) (Ioi 0) := by
    intro x hx
    have hF := (P.F_pos hx).ne'
    exact ((((nO1_cont P k).continuousAt).div P.F_cont.continuousAt hF).sub
      ((((nO_cont P k).continuousAt).mul P.F1_cont.continuousAt).div (P.F_cont.continuousAt.pow 2) (pow_ne_zero 2 hF))).continuousWithinAt
  have n2 : ‖H1.d (YA h)‖ ≤ K2 / √(c / 2) + K2 := by
    refine ((memLp_exp2 cY (a1 := c / 2) (a2 := k) (by positivity) hk hK20 (by positivity) b3).2 _ H1.ofR_d).trans ?_
    gcongr
    rw [div_le_iff₀ hsk0]
    have := mul_le_mul_of_nonneg_left hsk1 hsk0.le
    nlinarith
  have n3 : ‖H1.toL2 (ZA h)‖ ≤ 2 * K1 := by
    refine (memLp_exp1 (zA_cont (P := P) h.l_pos δ) hK10 fun x hx => (b1 x hx).1).2 _ ?_
    filter_upwards [H1.ae_eq (ZA h), ae_μp_pos] with x d hx
    rw [d, ZA, H1.ofR_f (le_of_lt hx)]
  have n4 : k * ‖H1.toL2 (YA h)‖ ≤ 2 * K2 := by
    have := (memLp_exp2 ((y1_mem h).1.mono Ioi_subset_Ici_self) (a1 := k / 2) (a2 := 1) (by positivity) one_pos hK20 le_rfl
      fun x hx => ((b2 x (le_of_lt hx)).2).trans (by simp)).2 (H1.toL2 (YA h)) (by
        filter_upwards [H1.ae_eq (YA h), ae_μp_pos] with x d hx
        rw [d, YA, H1.ofR_f (le_of_lt hx)])
    rw [zero_div, add_zero] at this
    have e : √k / 2 ≤ √(k / 2) := by
      apply Real.le_sqrt_of_sq_le; rw [div_pow, Real.sq_sqrt hk.le]; linarith
    calc _ ≤ k * (K2 / √(k / 2)) := by gcongr
      _ ≤ k * (K2 / (√k / 2)) := by gcongr
      _ = 2 * K2 * √k := by rw [div_div_eq_mul_div]; nth_rewrite 1 [← hsk]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsk1
  constructor
  · refine (norm_add_le _ _).trans ?_; linarith
  · rw [map_add]
    calc _ ≤ k * (‖H1.toL2 (ZA h)‖ + ‖H1.toL2 (YA h)‖) := by gcongr; exact norm_add_le _ _
      _ ≤ 1 * (2 * K1) + 2 * K2 := by rw [mul_add]; gcongr
      _ ≤ _ := by have : 0 < K2 / √(c / 2) := by positivity
                  linarith

end

end Tearing
