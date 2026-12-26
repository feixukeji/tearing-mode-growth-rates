import Tearing.WL14
import Tearing.CFA

/-! # Whole line, constant-flux regime: the trial pair satisfies the abstract hypotheses -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

set_option maxHeartbeats 1000000 in
/-- the value `ζ(0)` from the slip on a window `(L, 2L)` -/
theorem window (P : Prof c C) {m : ℝ → ℝ} (hm : BddM m) (hm0 : ∀ x > 0, 0 ≤ m x) {σ L A B : ℝ} (hσ0 : 0 < σ) (hL : 0 < L) (hL1 : L ≤ 1)
    (mlow : ∀ x ∈ Ioo L (2 * L), σ / 2 ≤ m x) (W : HS) (a1 : ∀ x ∈ Ioo L (2 * L), ‖H1.f (HS.p W) x‖ ≤ A) (a3 : ∀ x ∈ Ioo L (2 * L), ‖H1.f (HS.x W) x - H1.f (HS.x W) 0‖ ≤ B) :
    c ^ 2 * L ^ 3 * ‖H1.f (HS.x W) 0‖ ^ 2 ≤ 6 / σ * wq m (wS P W) + (3 * A ^ 2 + 12 * C ^ 2 * L ^ 2 * B ^ 2) * L := by
  have hc := P.c_pos
  have hC := P.C_pos
  set z0 := ‖H1.f (HS.x W) 0‖ with hz0
  have hz00 : 0 ≤ z0 := norm_nonneg _
  have hSm : Ioo L (2 * L) ⊆ Ioi (0:ℝ) := fun x hx => hL.trans hx.1
  have key : ∀ᵐ x ∂μp, (Ioo L (2 * L)).indicator (fun _ => (c * L * z0) ^ 2) x ≤
      6 / σ * (m x * ‖wS P W x‖ ^ 2) + (Ioo L (2 * L)).indicator (fun _ => 3 * A ^ 2 + 12 * C ^ 2 * L ^ 2 * B ^ 2) x := by
    filter_upwards [Lp.coeFn_sub (H1.toL2 (HS.p W)) (mulL P.F (H1.toL2 (HS.x W))), H1.ae_eq (HS.p W), H1.ae_eq (HS.x W), mulL_ae P.bddF (H1.toL2 (HS.x W)), ae_μp_pos] with x e1 e2 e3 e4 hxp
    by_cases hx : x ∈ Ioo L (2 * L)
    swap
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, add_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (hm0 x hxp) (sq_nonneg _))
    rw [indicator_of_mem hx, indicator_of_mem hx]
    have hx0 : 0 < x := hL.trans hx.1
    have ew : wS P W x = H1.f (HS.p W) x - P.F x * H1.f (HS.x W) x := by
      have : wS P W x = (H1.toL2 (HS.p W) - mulL P.F (H1.toL2 (HS.x W)) : L2) x := rfl
      rw [this, e1, Pi.sub_apply, e2, e4, e3]
    have hFl : c * L ≤ P.F x := by
      refine le_trans ?_ (P.F_ge x hx0.le)
      gcongr; exact le_min hx.1.le hL1
    have hFu : P.F x ≤ 2 * C * L := (P.F_le_mul hx0.le).trans (by nlinarith [hx.2])
    have hF0 : 0 ≤ P.F x := P.F_nonneg hx0.le
    have e7 := a1 x hx
    have e8 := a3 x hx
    have hB0 : 0 ≤ B := (norm_nonneg _).trans e8
    have f1 : c * L * z0 ≤ ‖wS P W x‖ + A + 2 * C * L * B := by
      have e5 : (P.F x : ℂ) * H1.f (HS.x W) 0 = -(wS P W x) + H1.f (HS.p W) x - P.F x * (H1.f (HS.x W) x - H1.f (HS.x W) 0) := by rw [ew]; ring
      have e6 : P.F x * z0 = ‖(P.F x : ℂ) * H1.f (HS.x W) 0‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hF0]
      calc _ ≤ P.F x * z0 := by gcongr
        _ = ‖-(wS P W x) + H1.f (HS.p W) x - P.F x * (H1.f (HS.x W) x - H1.f (HS.x W) 0)‖ := by rw [e6, e5]
        _ ≤ ‖wS P W x‖ + ‖H1.f (HS.p W) x‖ + P.F x * ‖H1.f (HS.x W) x - H1.f (HS.x W) 0‖ := by
            refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by rw [norm_neg])) ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hF0]
        _ ≤ _ := by gcongr
    have f4 : ‖wS P W x‖ ^ 2 ≤ 2 / σ * (m x * ‖wS P W x‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_right (mlow x hx) (sq_nonneg ‖wS P W x‖)
      calc _ = 2 / σ * (σ / 2 * ‖wS P W x‖ ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    have f5 : ∀ a b d : ℝ, (a + b + d) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * d ^ 2 := fun a b d => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
    have f6 := (pow_le_pow_left₀ (by positivity) f1 2).trans (f5 _ _ _)
    have f7 : 6 / σ * (m x * ‖wS P W x‖ ^ 2) = 3 * (2 / σ * (m x * ‖wS P W x‖ ^ 2)) := by ring
    rw [f7]
    have f8 : (2 * C * L * B) ^ 2 = 4 * C ^ 2 * L ^ 2 * B ^ 2 := by ring
    rw [f8] at f6
    linarith
  have hfin : volume (Ioo L (2 * L)) ≠ ⊤ := by simp
  have hi : ∀ a : ℝ, IntegrableOn ((Ioo L (2 * L)).indicator (fun _ : ℝ => a)) (Ioi 0) := fun a =>
    ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const hfin)).integrableOn
  have hv : ∀ a : ℝ, ∫ x in Ioi (0:ℝ), (Ioo L (2 * L)).indicator (fun _ : ℝ => a) x = a * L := fun a => by
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hSm, setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
  have g1 := integral_mono_ae (hi _) (((wq_int hm (wS P W)).const_mul (6 / σ)).add (hi _)) key
  have g0 := integral_add ((wq_int hm (wS P W)).const_mul (6 / σ)) (hi (3 * A ^ 2 + 12 * C ^ 2 * L ^ 2 * B ^ 2))
  rw [integral_const_mul, hv] at g0
  rw [hv] at g1
  have g1 := g1.trans (le_of_eq g0)
  calc _ = (c * L * z0) ^ 2 * L := by ring
    _ ≤ _ := g1

set_option maxHeartbeats 1000000 in
/-- residual of one side against a test pair with `ψ(0) = 0`, up to the common term -/
theorem res2_side (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {M0 : ℝ} (hM0 : 0 ≤ M0) : ∃ K, 0 < K ∧
    ∀ (P : Prof c C) (k E σ κ a N : ℝ) (h : CFP P kb k E σ κ a) (m : ℝ → ℝ), BddM m → (∀ x > 0, 0 ≤ m x) →
      (∀ x > 0, |m x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) → 4 * M0 ≤ σ → M0 * a ^ (-(1/4):ℝ) ≤ 1 / 8 → σ ≤ a →
      ∀ W : HS, H1.f (HS.p W) 0 = 0 → 0 ≤ N → Qr P k (HS.p W) + wq m (wS P W) + κ * nk2 k (HS.x W) ≤ N ^ 2 →
      ‖⟪W, EmS P k m κ (HS.of (Ua P h))⟫ - conj (H1.f (HS.x W) 0) * Rcm P.b σ κ a‖ ≤ K * rhoR E σ a * N := by
  obtain ⟨K1, hK1, h1⟩ := cf_res hc hC kb hkb hM0
  obtain ⟨K2, hK2, h2⟩ := H10_pointwise hc hC kb hkb
  obtain ⟨K3, hK3, h3⟩ := Rph_val hc hC kb hkb hM0
  have hC0 : 0 < C := by linarith
  set Z := (6 + 48 * K2 ^ 2 + 24 * C ^ 2 / c ^ 2) / c ^ 2 with hZ
  have hZ0 : 0 < Z := by positivity
  set Y := 2 + 2 * Z * C ^ 2 * (1 + kb ^ 2) with hY
  have hY0 : 0 < Y := by positivity
  refine ⟨K1 * √Y + K3 * √Z, by positivity, fun P k E σ κ a N h m hm hm0 hms s1 s2 s3 W hW hN hE => ?_⟩
  have hk := h.hk; have ha0 := h.a0; have ha1 := h.a1; have hσ0 : 0 < σ := one_pos.trans_le h.hσ
  have hE0 := h.E0; have hE1 := h.hE.E1; have hb := P.b_pos; have hbC := P.b_le; have hbc := P.b_ge
  have hκ0 := h.hκ
  have hs : 0 < √a := Real.sqrt_pos.2 ha0
  have hs1 : 1 ≤ √a := Real.one_le_sqrt.2 ha1
  have hs2 : √a ^ 2 = a := Real.sq_sqrt ha0.le
  have q0 := Qr_nonneg0 P k (HS.p W) hW
  have q1 := wq_nonneg hm0 (wS P W)
  have q2 : 0 ≤ κ * nk2 k (HS.x W) := mul_nonneg hκ0.le (nk2_nonneg _ _)
  set L := (√a)⁻¹ with hL
  have hL0 : 0 < L := by positivity
  have hL1 : L ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hL2 : L ^ 2 = a⁻¹ := by rw [hL, inv_pow, hs2]
  have a14 : a ^ (1/4:ℝ) * L = √L := by
    have e1 : L = a ^ (-(1/2):ℝ) := by rw [hL, Real.sqrt_eq_rpow, Real.rpow_neg ha0.le]
    rw [Real.sqrt_eq_rpow, e1, ← Real.rpow_mul ha0.le, ← Real.rpow_add ha0]; norm_num
  have hκ : κ = σ * P.b ^ 2 / a ^ 2 := by rw [eq_div_iff (by positivity)]; exact h.hrel
  -- bound of `ζ(0)`
  have hz : ‖H1.f (HS.x W) 0‖ ^ 2 ≤ Z * (a ^ (3/2:ℝ) / σ) * N ^ 2 := by
    have w := window P hm hm0 hσ0 hL0 hL1 (A := 4 * K2 * N * √L) (B := √(2 * L) * (a / (c * √σ) * N)) (fun x hx => ?_) W (fun x hx => ?_) (fun x hx => ?_)
    · have e1 : (4 * K2 * N * √L) ^ 2 = 16 * K2 ^ 2 * N ^ 2 * L := by rw [mul_pow, Real.sq_sqrt hL0.le]; ring
      have e2 : (√(2 * L) * (a / (c * √σ) * N)) ^ 2 = 2 * L * (a ^ 2 / (c ^ 2 * σ)) * N ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, div_pow, mul_pow, Real.sq_sqrt hσ0.le]; ring
      rw [e1, e2] at w
      have e3 : L ^ 3 = L * a⁻¹ := by rw [← hL2]; ring
      have e4 : (3 * (16 * K2 ^ 2 * N ^ 2 * L) + 12 * C ^ 2 * L ^ 2 * (2 * L * (a ^ 2 / (c ^ 2 * σ)) * N ^ 2)) * L ≤ (48 * K2 ^ 2 + 24 * C ^ 2 / c ^ 2) / σ * N ^ 2 := by
        have : (3 * (16 * K2 ^ 2 * N ^ 2 * L) + 12 * C ^ 2 * L ^ 2 * (2 * L * (a ^ 2 / (c ^ 2 * σ)) * N ^ 2)) * L =
            48 * K2 ^ 2 * L ^ 2 * N ^ 2 + 24 * C ^ 2 * (L ^ 2 * L ^ 2) * (a ^ 2 / (c ^ 2 * σ)) * N ^ 2 := by ring
        rw [this, hL2]
        have e5 : 24 * C ^ 2 * (a⁻¹ * a⁻¹) * (a ^ 2 / (c ^ 2 * σ)) * N ^ 2 = 24 * C ^ 2 / c ^ 2 / σ * N ^ 2 := by field_simp
        rw [e5]
        have e6 : a⁻¹ ≤ σ⁻¹ := inv_anti₀ hσ0 s3
        calc _ ≤ 48 * K2 ^ 2 * σ⁻¹ * N ^ 2 + 24 * C ^ 2 / c ^ 2 / σ * N ^ 2 := by gcongr
          _ = _ := by ring
      have e7 : 6 / σ * wq m (wS P W) ≤ 6 / σ * N ^ 2 := by gcongr; linarith
      have e8 : c ^ 2 * L ^ 3 * ‖H1.f (HS.x W) 0‖ ^ 2 ≤ c ^ 2 * Z / σ * N ^ 2 := by
        have : c ^ 2 * Z = 6 + 48 * K2 ^ 2 + 24 * C ^ 2 / c ^ 2 := by rw [hZ]; field_simp
        rw [this]
        calc _ ≤ _ := w
          _ ≤ 6 / σ * N ^ 2 + (48 * K2 ^ 2 + 24 * C ^ 2 / c ^ 2) / σ * N ^ 2 := add_le_add e7 e4
          _ = _ := by ring
      have e9 : L ^ 3 * a ^ (3/2:ℝ) = 1 := by
        have : L = a ^ (-(1/2):ℝ) := by rw [hL, Real.sqrt_eq_rpow, Real.rpow_neg ha0.le]
        rw [this, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le, ← Real.rpow_add ha0]; norm_num
      have e10 : c ^ 2 * L ^ 3 * ‖H1.f (HS.x W) 0‖ ^ 2 ≤ c ^ 2 * L ^ 3 * (Z * (a ^ (3/2:ℝ) / σ) * N ^ 2) := by
        refine e8.trans (le_of_eq ?_)
        calc _ = c ^ 2 * Z / σ * N ^ 2 * (L ^ 3 * a ^ (3/2:ℝ)) := by rw [e9, mul_one]
          _ = _ := by ring
      exact le_of_mul_le_mul_left e10 (by positivity)
    · have hx0 : 0 < x := hL0.trans hx.1
      have g := (abs_le.1 (hms x hx0)).1
      have g2 : x ^ (3/4:ℝ) ≤ 2 * a ^ (-(1/4):ℝ) := by
        rcases le_total x 1 with hx1 | hx1
        · calc x ^ (3/4:ℝ) ≤ x ^ (1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num)
            _ ≤ (2 * L) ^ (1/2:ℝ) := Real.rpow_le_rpow hx0.le hx.2.le (by norm_num)
            _ = 2 ^ (1/2:ℝ) * a ^ (-(1/4):ℝ) := by
                have : L = a ^ (-(1/2):ℝ) := by rw [hL, Real.sqrt_eq_rpow, Real.rpow_neg ha0.le]
                rw [Real.mul_rpow (by norm_num) hL0.le, this, ← Real.rpow_mul ha0.le]; norm_num
            _ ≤ _ := by
                gcongr
                calc (2:ℝ) ^ (1/2:ℝ) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one _
        · calc x ^ (3/4:ℝ) ≤ (2 * L) ^ (3/4:ℝ) := Real.rpow_le_rpow hx0.le hx.2.le (by norm_num)
            _ = 2 ^ (3/4:ℝ) * a ^ (-(3/8):ℝ) := by
                have : L = a ^ (-(1/2):ℝ) := by rw [hL, Real.sqrt_eq_rpow, Real.rpow_neg ha0.le]
                rw [Real.mul_rpow (by norm_num) hL0.le, this, ← Real.rpow_mul ha0.le]; norm_num
            _ ≤ 2 ^ (1:ℝ) * a ^ (-(1/4):ℝ) :=
                mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
                  (Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)) (by positivity) (by positivity)
            _ = _ := by rw [Real.rpow_one]
      have g3 : M0 * (σ * x ^ (3/4:ℝ)) ≤ σ / 4 := by
        calc _ ≤ M0 * (σ * (2 * a ^ (-(1/4):ℝ))) := by gcongr
          _ = 2 * σ * (M0 * a ^ (-(1/4):ℝ)) := by ring
          _ ≤ 2 * σ * (1 / 8) := by gcongr
          _ = _ := by ring
      linarith
    · have hx0 : 0 < x := hL0.trans hx.1
      refine (h2 P k hk h.hkb ⟨HS.p W, hW⟩ x hx0.le).trans ?_
      have b2 : √(Qr P k (HS.p W)) ≤ N := Real.sqrt_le_iff.2 ⟨hN, by linarith⟩
      have b3 : √x ≤ 2 * √L := by
        calc √x ≤ √(2 ^ 2 * L) := Real.sqrt_le_sqrt (by linarith [hx.2])
          _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have b4 : (√k)⁻¹ * min x 1 ≤ 2 * √L := by
        have : 0 ≤ min x 1 := le_min hx0.le zero_le_one
        calc _ ≤ a ^ (1/4:ℝ) * (2 * L) := by gcongr; exacts [h.ka, (min_le_left _ _).trans hx.2.le]
          _ = _ := by rw [← a14]; ring
      calc _ ≤ K2 * (2 * √L + 2 * √L) * N := by gcongr
        _ = _ := by ring
    · have hx0 : 0 < x := hL0.trans hx.1
      refine (H1.f_sub_zero_le (HS.x W) hx0.le).trans ?_
      have b1 : √κ * nk k (HS.x W) ≤ N := by
        rw [nk, ← Real.sqrt_mul hκ0.le]; exact Real.sqrt_le_iff.2 ⟨hN, by linarith⟩
      rw [h.sκ] at b1
      have hsσ : 0 < √σ := Real.sqrt_pos.2 hσ0
      have hn := nk_nonneg k (HS.x W)
      have b2 : ‖H1.d (HS.x W)‖ ≤ a / (c * √σ) * N := by
        refine (d_le_nk k _).trans ?_
        have : √σ * c / a * nk k (HS.x W) ≤ N := le_trans (by gcongr) b1
        calc nk k (HS.x W) = a / (c * √σ) * (√σ * c / a * nk k (HS.x W)) := by field_simp
          _ ≤ _ := by gcongr
      gcongr
      exact hx.2.le
  have hz' : ‖H1.f (HS.x W) 0‖ ≤ √Z * (a ^ (3/4:ℝ) * (√σ)⁻¹) * N := by
    apply le_of_sq_le_sq _ (by positivity)
    refine hz.trans (le_of_eq ?_)
    have e34 : (a ^ (3/4:ℝ)) ^ 2 = a ^ (3/2:ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
    rw [mul_pow, mul_pow, Real.sq_sqrt hZ0.le, mul_pow, inv_pow, Real.sq_sqrt hσ0.le, e34, div_eq_mul_inv]
  -- the reduced test pair
  set W0 := Wt0 h.a0 W hW with hW0
  have hp0 : HH.p0 W0 = 0 := hW
  have hN0 : N0 P k κ W0 ≤ √Y * N := by
    rw [N0, hp0, zero_smul, sub_zero]
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hY0.le]
    have e1 : nk2 k (HH.x W0) ≤ 2 * nk2 k (HS.x W) + 2 * (‖H1.f (HS.x W) 0‖ ^ 2 * ((1 + kb ^ 2) * √a)) := by
      have : HH.x W0 = HS.x W + (-H1.f (HS.x W) 0) • phiE h.a0 := by
        change HS.x W - H1.f (HS.x W) 0 • phiE h.a0 = _; module
      rw [this]
      refine (nk2_le_two _ _ _).trans ?_
      rw [nk2_smul, norm_neg]
      gcongr
      exact phiE_nk ha1 (by have := h.hkb; gcongr)
    have e2 : κ * (‖H1.f (HS.x W) 0‖ ^ 2 * ((1 + kb ^ 2) * √a)) ≤ Z * C ^ 2 * (1 + kb ^ 2) * N ^ 2 := by
      have e3 : a ^ (3/2:ℝ) * √a = a ^ 2 := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha0, ← Real.rpow_two]; norm_num
      calc _ ≤ κ * (Z * (a ^ (3/2:ℝ) / σ) * N ^ 2 * ((1 + kb ^ 2) * √a)) := by gcongr
        _ = κ * (a ^ (3/2:ℝ) * √a) / σ * (Z * (1 + kb ^ 2) * N ^ 2) := by ring
        _ = P.b ^ 2 * (Z * (1 + kb ^ 2) * N ^ 2) := by rw [e3, hκ]; field_simp
        _ ≤ C ^ 2 * (Z * (1 + kb ^ 2) * N ^ 2) := by gcongr
        _ = _ := by ring
    have e4 := mul_le_mul_of_nonneg_left e1 hκ0.le
    have e5 : HH.p1 W0 = HS.p W := rfl
    rw [e5, hY]; linarith
  rw [res_split P h m W hW]
  have e : ⟪Wt0 h.a0 W hW, Em P k m κ (Ua P h)⟫ + conj (H1.f (HS.x W) 0) * Rph P h m - conj (H1.f (HS.x W) 0) * Rcm P.b σ κ a =
      ⟪W0, Em P k m κ (Ua P h)⟫ + conj (H1.f (HS.x W) 0) * (Rph P h m - Rcm P.b σ κ a) := by ring
  rw [e]
  have hr0 : 0 ≤ rhoR E σ a := by unfold rhoR; positivity
  have t1 := h1 P k E σ κ a h m hm hms W0 hp0
  have t2 := h3 P k E σ κ a h m hm hms
  have hsσ : 0 < √σ := Real.sqrt_pos.2 hσ0
  have hsσ2 : √σ * √σ = σ := Real.mul_self_sqrt hσ0.le
  have t3 : (a ^ (3/4:ℝ) * (√σ)⁻¹) * (σ * E * a ^ (-(3/2):ℝ) + a ^ (-1:ℝ) + σ * a ^ (-(11/8):ℝ)) ≤ rhoR E σ a := by
    have r1 : a ^ (3/4:ℝ) * a ^ (-(3/2):ℝ) = a ^ (-(3/4):ℝ) := by rw [← Real.rpow_add ha0]; norm_num
    have r2 : a ^ (3/4:ℝ) * a ^ (-1:ℝ) = a ^ (-(1/4):ℝ) := by rw [← Real.rpow_add ha0]; norm_num
    have r3 : a ^ (3/4:ℝ) * a ^ (-(11/8):ℝ) = a ^ (-(5/8):ℝ) := by rw [← Real.rpow_add ha0]; norm_num
    have r4 : a ^ (-(5/8):ℝ) ≤ a ^ (-(3/8):ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    have g4 : (√σ)⁻¹ * σ = √σ := by nth_rewrite 2 [← hsσ2]; rw [inv_mul_cancel_left₀ hsσ.ne']
    calc _ = E * ((√σ)⁻¹ * σ) * (a ^ (3/4:ℝ) * a ^ (-(3/2):ℝ)) + (√σ)⁻¹ * (a ^ (3/4:ℝ) * a ^ (-1:ℝ)) + ((√σ)⁻¹ * σ) * (a ^ (3/4:ℝ) * a ^ (-(11/8):ℝ)) := by ring
      _ = E * √σ * a ^ (-(3/4):ℝ) + (√σ)⁻¹ * a ^ (-(1/4):ℝ) + √σ * a ^ (-(5/8):ℝ) := by rw [r1, r2, r3, g4]
      _ ≤ E * √σ * a ^ (-(3/4):ℝ) + (√σ)⁻¹ * a ^ (-(1/4):ℝ) + √σ * a ^ (-(3/8):ℝ) := by gcongr
      _ ≤ _ := by unfold rhoR; have : 0 ≤ σ * a ^ (-(3/4):ℝ) := by positivity
                  linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  calc _ ≤ K1 * rhoR E σ a * (√Y * N) + (√Z * (a ^ (3/4:ℝ) * (√σ)⁻¹) * N) * (K3 * (σ * E * a ^ (-(3/2):ℝ) + a ^ (-1:ℝ) + σ * a ^ (-(11/8):ℝ))) := by
        refine add_le_add (t1.trans (by gcongr)) (mul_le_mul hz' t2 (norm_nonneg _) (by positivity))
    _ = K1 * √Y * rhoR E σ a * N + K3 * √Z * ((a ^ (3/4:ℝ) * (√σ)⁻¹) * (σ * E * a ^ (-(3/2):ℝ) + a ^ (-1:ℝ) + σ * a ^ (-(11/8):ℝ))) * N := by ring
    _ ≤ K1 * √Y * rhoR E σ a * N + K3 * √Z * rhoR E σ a * N := by gcongr
    _ = _ := by ring

end

end Tearing
