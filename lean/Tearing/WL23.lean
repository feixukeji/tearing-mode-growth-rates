import Tearing.WL22

/-! # Whole line, small wavenumbers: exclusion for constant resistivity -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- pointwise bound of the uncorrected slip -/
theorem slip_pt (w : L2) (h : H10) {Kh G f : ℝ} {a : ℂ} (hK : ‖H1.d (h:H1)‖ ≤ Kh) (ha : ‖a‖ ≤ f) (hf : 0 ≤ f) (hG : f * Kh ≤ G) :
    ∀ᵐ x ∂μp, ‖w x‖ ≤ ‖(w + a • H1.toL2 (h:H1) : L2) x‖ + G * √x := by
  filter_upwards [Lp.coeFn_add w (a • H1.toL2 (h:H1)), Lp.coeFn_smul a (H1.toL2 (h:H1)), H1.ae_eq (h:H1), ae_μp_pos] with x a1 a2 a3 hx
  have e : w x = (w + a • H1.toL2 (h:H1) : L2) x - a * H1.f (h:H1) x := by
    rw [a1, Pi.add_apply, a2, Pi.smul_apply, a3, smul_eq_mul]; ring
  have b1 := H1.f_sub_zero_le (h:H1) (le_of_lt hx)
  rw [show H1.f (h:H1) 0 = 0 from h.2, sub_zero] at b1
  calc ‖w x‖ ≤ ‖(w + a • H1.toL2 (h:H1) : L2) x‖ + ‖a‖ * ‖H1.f (h:H1) x‖ := by
        conv_lhs => rw [e]
        exact (norm_sub_le _ _).trans (by rw [norm_mul])
    _ ≤ ‖(w + a • H1.toL2 (h:H1) : L2) x‖ + f * (√x * Kh) := by gcongr; exact b1.trans (by gcongr)
    _ ≤ _ := by have := mul_le_mul_of_nonneg_right hG (Real.sqrt_nonneg x); linarith

/-- the outer amplitude in terms of the energy, `s ≤ 1` -/
theorem amp1 (hc : 0 < c) {Kf : ℝ} (hKf : 0 < Kf) (hff : ∀ (P : Prof c C) (k σ s G En : ℝ) (v : L2) (W : HS),
    0 < k → 1 ≤ σ → 0 < s → 0 ≤ G → 0 ≤ En → Qr P k (chS P W) ≤ En → σ / 2 * ‖v‖ ^ 2 ≤ En → s ^ 2 / k ^ 2 * nk2 k (HS.x W) ≤ En →
    (∀ᵐ x ∂μp, ‖wS P W x‖ ≤ ‖v x‖ + G * √x) →
    ‖faS P W‖ ≤ Kf * (√En + G + ‖H1.f (HS.p W) 0‖ + √En * √k / s)) {K1 k σ s G En pn : ℝ} (hK1 : 0 < K1) (hk : 0 < k) (hk1 : k ≤ 1) (hσ1 : 1 ≤ σ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hG0 : 0 ≤ G) (hEn : 0 < En)
    (hpb : pn ≤ K1 * (√En + G)) (P : Prof c C) (W : HS) (v : L2) (b1 : Qr P k (chS P W) ≤ En) (b2 : σ / 2 * ‖v‖ ^ 2 ≤ En) (b3 : s ^ 2 / k ^ 2 * nk2 k (HS.x W) ≤ En) (b4 : ‖H1.f (HS.p W) 0‖ = pn)
    (b5 : ∀ᵐ x ∂μp, ‖wS P W x‖ ≤ ‖v x‖ + G * √x) : ‖faS P W‖ ≤ (Kf * (3 + 2 * K1) + 4 * C / c / c) * (√En / √s + G) := by
  have hC0 := P.C_pos
  have hss0 : 0 < √s := Real.sqrt_pos.2 hs0
  have hss1 : √s ≤ 1 := Real.sqrt_le_one.2 hs1
  set q := √En with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hEn
  have hqs : q ≤ q / √s := by rw [le_div_iff₀ hss0]; exact mul_le_of_le_one_right hq0.le hss1
  have hk0 : 0 < 4 * C / c / c := by positivity
  rcases le_total k s with hks | hks
  · have g1 := hff P k σ s G En v W hk hσ1 hs0 hG0 hEn.le b1 b2 b3 b5
    rw [b4, ← hq] at g1
    have g2 : q * √k / s ≤ q / √s := by
      rw [div_le_div_iff₀ hs0 hss0]
      have : √k * √s ≤ s := by
        calc _ ≤ √s * √s := by gcongr
          _ = s := Real.mul_self_sqrt hs0.le
      calc _ = q * (√k * √s) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ Kf * (q + G + pn + q * √k / s) := g1
      _ ≤ Kf * (q / √s + G + K1 * (q / √s + G) + q / √s) := by gcongr; exact hpb.trans (by gcongr)
      _ ≤ (Kf * (3 + 2 * K1)) * (q / √s + G) := by
          have h0 : 0 ≤ q / √s := by positivity
          have : (Kf * (3 + 2 * K1)) * (q / √s + G) - Kf * (q / √s + G + K1 * (q / √s + G) + q / √s) = Kf * ((1 + K1) * (q / √s) + (2 + K1) * G) := by ring
          have : 0 ≤ Kf * ((1 + K1) * (q / √s) + (2 + K1) * G) := by positivity
          linarith
      _ ≤ _ := by gcongr; linarith
  · have g1 := H10_at_one P hk hk1 (chS P W)
    have g2 : √(Qr P k (chS P W)) ≤ q := Real.sqrt_le_sqrt b1
    have g3 : (√k)⁻¹ ≤ (√s)⁻¹ := by gcongr
    have hF1 : c ≤ P.F 1 := by have := P.F_ge 1 zero_le_one; simpa using this
    rw [pow_one] at g1
    unfold faS
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hc.le.trans hF1)]
    have : 0 < Kf * (3 + 2 * K1) := by positivity
    calc _ ≤ 4 * C / c * (√s)⁻¹ * q / c := by gcongr; exact g1.trans (by gcongr)
      _ = 4 * C / c / c * (q / √s + 0) := by ring
      _ ≤ _ := by gcongr; linarith

/-- closing the bound of the correction -/
theorem ampG {τ ρ σ s Kh Kg q G f1 f2 e : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hσ : σ = τ / ρ ^ 2) (hs : √s = √τ * ρ) (hKh : 0 < Kh) (hKg : 0 < Kg) (hq : 0 < q)
    (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) (hG : G = Kh / σ * (f1 + f2)) (F1 : f1 ≤ Kg * (q / √s + G)) (F2 : f2 ≤ Kg * (q / √s + G))
    (r1 : 4 * Kh * Kg / τ * ρ ≤ 1) (r2 : 4 * Kh * Kg / (τ * √τ) * ρ ≤ e) (q3 : ρ ≤ 1) :
    f1 ≤ 2 * Kg * (q / √s) ∧ f2 ≤ 2 * Kg * (q / √s) ∧ G ≤ e * q := by
  have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hss : 0 < √s := by rw [hs]; positivity
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have G1 : G ≤ 1 / 2 * (q / √s + G) := by
    have hh : Kh / σ * (2 * Kg) ≤ 1 / 2 := by
      calc _ = 4 * Kh * Kg / τ * ρ * ρ / 2 := by rw [hσ]; field_simp; norm_num
        _ ≤ 1 * 1 / 2 := by gcongr
        _ = _ := by norm_num
    calc G ≤ Kh / σ * (Kg * (q / √s + G) + Kg * (q / √s + G)) := by conv_lhs => rw [hG]
                                                                    gcongr
      _ = Kh / σ * (2 * Kg) * (q / √s + G) := by ring
      _ ≤ _ := by gcongr
  have G2 : q / √s + G ≤ 2 * (q / √s) := by linarith
  have F' : Kg * (q / √s + G) ≤ 2 * Kg * (q / √s) := by
    calc _ ≤ Kg * (2 * (q / √s)) := by gcongr
      _ = _ := by ring
  refine ⟨F1.trans F', F2.trans F', ?_⟩
  calc G ≤ Kh / σ * (2 * Kg * (q / √s) + 2 * Kg * (q / √s)) := by rw [hG]; gcongr; exact F1.trans F'; exact F2.trans F'
    _ = 4 * Kh * Kg / (τ * √τ) * ρ * q := by rw [hσ, hs]; field_simp; norm_num
    _ ≤ _ := by gcongr

/-- the final comparison -/
theorem finC {τ ρ σ s KR Kp Kh Kg q En D R1 R2 δ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hσ : σ = τ / ρ ^ 2) (hs : √s = √τ * ρ) (hKR : 0 < KR) (hKp : 0 < Kp) (hKh : 0 < Kh) (hKg : 0 < Kg) (hq : 0 < q)
    (hqq : q * q = En) (hδ : δ = τ / (8 * Kg)) (q3 : ρ ≤ 1) (r1 : 2 * KR ^ 2 * (Kp + 1) ^ 2 / τ * ρ ≤ 1 / 8) (r2 : 4 * Kh * Kg * (Kp + 1) / (τ * √τ) * ρ ≤ 1 / 8)
    (h1 : 0 ≤ R1) (h2 : 0 ≤ R2) (hR1 : R1 ≤ KR * ((Kp + 1) * q) + 2 * Kg * (q / √s) * δ) (hR2 : R2 ≤ KR * ((Kp + 1) * q) + 2 * Kg * (q / √s) * δ)
    (hD : -(1 / 4 * En) ≤ D)
    (main : En + D ≤ 1 / σ * ((R1 ^ 2 + R2 ^ 2) / 2 + (2 * Kg * (q / √s) * (Kh * ((Kp + 1) * q)) + 2 * Kg * (q / √s) * (Kh * ((Kp + 1) * q))))) : False := by
  have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hEn : 0 < En := by rw [← hqq]; positivity
  set T := KR * ((Kp + 1) * q) + 2 * Kg * (q / √s) * δ with hT
  have R1' := pow_le_pow_left₀ h1 hR1 2
  have R2' := pow_le_pow_left₀ h2 hR2 2
  have hT2 : 1 / σ * T ^ 2 ≤ En / 4 := by
    have a1 : T ^ 2 ≤ 2 * (KR * ((Kp + 1) * q)) ^ 2 + 2 * (2 * Kg * (q / √s) * δ) ^ 2 := by
      rw [hT]; nlinarith only [sq_nonneg (KR * ((Kp + 1) * q) - 2 * Kg * (q / √s) * δ)]
    have a2 : 1 / σ * (2 * (KR * ((Kp + 1) * q)) ^ 2) = 2 * KR ^ 2 * (Kp + 1) ^ 2 / τ * ρ * ρ * (q * q) := by rw [hσ]; field_simp
    have a3 : 1 / σ * (2 * (2 * Kg * (q / √s) * δ) ^ 2) = 1 / 8 * (q * q) := by
      have : √s ^ 2 = τ * ρ ^ 2 := by rw [hs, mul_pow, Real.sq_sqrt hτ.le]
      rw [mul_pow, mul_pow, div_pow, this, hδ, hσ]; field_simp; norm_num
    calc _ ≤ 1 / σ * (2 * (KR * ((Kp + 1) * q)) ^ 2 + 2 * (2 * Kg * (q / √s) * δ) ^ 2) := by gcongr
      _ = 2 * KR ^ 2 * (Kp + 1) ^ 2 / τ * ρ * ρ * (q * q) + 1 / 8 * (q * q) := by rw [mul_add, a2, a3]
      _ ≤ 1 / 8 * 1 * (q * q) + 1 / 8 * (q * q) := by gcongr
      _ = _ := by rw [hqq]; ring
  have hY3 : 1 / σ * (2 * Kg * (q / √s) * (Kh * ((Kp + 1) * q)) + 2 * Kg * (q / √s) * (Kh * ((Kp + 1) * q))) ≤ En / 8 := by
    calc _ = 4 * Kh * Kg * (Kp + 1) / (τ * √τ) * ρ * (q * q) := by rw [hσ, hs]; field_simp; norm_num
      _ ≤ 1 / 8 * (q * q) := by gcongr
      _ = _ := by rw [hqq]; ring
  have hfin : 1 / σ * ((R1 ^ 2 + R2 ^ 2) / 2) ≤ 1 / σ * T ^ 2 := by gcongr; linarith
  rw [mul_add] at main
  linarith

set_option maxHeartbeats 2000000 in
/-- **small wavenumbers, constant resistivity**: no spectrum in `Re z ≥ τ η^{1/2}` for `k ≤ κ₀ η^{1/4}` (here `η = ρ⁴`) -/
theorem smallC (hc : 0 < c) (hC : 1 ≤ C) {τ : ℝ} (hτ : 0 < τ) : ∃ κ0, 0 < κ0 ∧ ∀ (P1 P2 : Prof c C) (F V r : ℝ → ℝ), LP F V r P1 P2 →
    ∃ ρ0, 0 < ρ0 ∧ ∀ k ρ : ℝ, 0 < k → 0 < ρ → ρ ≤ ρ0 → k ≤ κ0 * ρ → ∀ z : ℂ, τ * ρ ^ 2 ≤ z.re → z ∈ (GcR F V k (ρ ^ 4)).resolventSet := by
  obtain ⟨Kp, hKp, hcore⟩ := coreL hc hC hτ
  obtain ⟨H, N, e, ρ1, hH, hN, he, hρ1, hρ11, hcore⟩ := hcore (1 / 4) (by norm_num)
  obtain ⟨K1, H1', ρ2, hK1, hH1, hρ2, hpf⟩ := p_first hc hC hτ
  obtain ⟨Kf, hKf, hff⟩ := f_first hc hC
  obtain ⟨KR, hKR, hR⟩ := Vs_side hc hC
  have hC0 : 0 < C := by linarith
  have hN0 : 0 < N := by linarith
  have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ
  set Kg := Kf * (3 + 2 * K1) + 4 * C / c / c with hKg
  have hKg0 : 0 < Kg := by positivity
  set κ0 := min 1 (τ / N) with hκ0
  have hκ00 : 0 < κ0 := lt_min one_pos (by positivity)
  refine ⟨κ0, hκ00, fun P1 P2 F V r L => ?_⟩
  set δ := τ / (8 * Kg) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨h1, hh1⟩ := dense10 (VFL P1) hδ0
  obtain ⟨h2, hh2⟩ := dense10 (VFL P2) hδ0
  obtain ⟨Kh1, hKh1, dh1, hY1⟩ := Qs_side P1 h1
  obtain ⟨Kh2, hKh2, dh2, hY2⟩ := Qs_side P2 h2
  set Kh := max Kh1 Kh2 with hKh
  have hKh0 : 0 < Kh := lt_max_of_lt_left hKh1
  set A1 := 2 * KR ^ 2 * (Kp + 1) ^ 2 / τ with hA1
  set A2 := 4 * Kh * Kg * (Kp + 1) / (τ * √τ) with hA2
  set A3 := 4 * Kh * Kg / (τ * √τ) with hA3
  set A4 := 4 * Kh * Kg / τ with hA4
  have hKR0 : 0 < KR := by linarith
  have p1 : 0 < A1 := by positivity
  have p2 : 0 < A2 := by positivity
  have p3 : 0 < A3 := by positivity
  have p4 : 0 < A4 := by positivity
  set ν := A1 + A2 + A3 + A4 + 1 / τ + τ + 1 with hν
  have hν0 : 0 < ν := by positivity
  set ρ0 := min (min ρ1 ρ2) (min 1 (min 1 e / (8 * ν))) with hρ0
  have hρ00 : 0 < ρ0 := lt_min (lt_min hρ1 hρ2) (lt_min one_pos (by positivity))
  refine ⟨ρ0, hρ00, fun k ρ hk hρ hρρ hkρ => ?_⟩
  have q1 : ρ ≤ ρ1 := hρρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have q2 : ρ ≤ ρ2 := hρρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have q3 : ρ ≤ 1 := hρρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have q4 : ν * ρ ≤ min 1 e / 8 := by
    have := hρρ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have q5 : ν * ρ ≤ 1 / 8 := q4.trans (by have := min_le_left 1 e; linarith)
  have q6 : ν * ρ ≤ e := q4.trans (by have := min_le_right 1 e; linarith)
  have small : ∀ A : ℝ, 0 ≤ A → A ≤ ν → A * ρ ≤ ν * ρ := fun A _ h => by gcongr
  have r1 := small A1 p1.le (by have : 0 < 1 / τ := by positivity
                                linarith)
  have r2 := small A2 p2.le (by have : 0 < 1 / τ := by positivity
                                linarith)
  have r3 := small A3 p3.le (by have : 0 < 1 / τ := by positivity
                                linarith)
  have r4 := small A4 p4.le (by have : 0 < 1 / τ := by positivity
                                linarith)
  have r5 := small (1 / τ) (by positivity) (by linarith)
  have r6 := small τ hτ.le (by have : 0 < 1 / τ := by positivity
                               linarith)
  have hk1 : k ≤ 1 := hkρ.trans (by have := min_le_left 1 (τ / N); nlinarith)
  have hη : 0 < ρ ^ 4 := by positivity
  set s := τ * ρ ^ 2 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [hs]; nlinarith
  set σ := τ / ρ ^ 2 with hσ
  have hσ0 : 0 < σ := by positivity
  have hσe : s / ρ ^ 4 = σ := by rw [hs, hσ]; field_simp
  have hσe' : ρ ^ 4 / s = 1 / σ := by rw [hs, hσ]; field_simp
  have hσi : 1 / σ = ρ * (1 / τ * ρ) := by rw [hσ]; field_simp
  have hσi1 : 1 / σ ≤ 1 := by rw [hσi]; nlinarith [mul_pos (by positivity : 0 < 1 / τ) hρ]
  have hσ1 : 1 ≤ σ := by rwa [div_le_one hσ0] at hσi1
  set κ := s ^ 2 / k ^ 2 with hκ
  have hκp : 0 < κ := by positivity
  have hκN : (N * ρ) ^ 2 ≤ κ := by
    rw [hκ, ← div_pow]
    gcongr
    rw [le_div_iff₀ hk]
    calc _ ≤ N * ρ * (τ / N * ρ) := by gcongr; exact hkρ.trans (by gcongr; exact min_le_right _ _)
      _ = _ := by rw [hs]; field_simp
  have hκ1 : ρ ^ 2 ≤ κ := le_trans (by gcongr; exact le_mul_of_one_le_left hρ.le hN) hκN
  intro z hz
  have hz0 := hs0.trans_le hz
  have hzn := Complex.re_le_norm z
  rw [Gc_resolventR L hk hη hz0]
  intro U hU
  by_contra hne
  set f1 := faS P1 (HR.P U) with hf1
  set f2 := faS P2 (HR.M U) with hf2
  set p := HR.p0 U with hp
  set v1 := wS P1 (HR.P U) + ((ρ ^ 4 : ℝ) / z : ℂ) • H1.toL2 ((f1 • h1 : H10) : H1) with hv1
  set v2 := wS P2 (HR.M U) + ((ρ ^ 4 : ℝ) / z : ℂ) • H1.toL2 ((f2 • h2 : H10) : H1) with hv2
  have hid := slipL hη hz0 hU (f1 • h1) (f2 • h2)
  rw [← hv1, ← hv2] at hid
  -- the energy
  have Q1 := Q_chS P1 k (HR.P U)
  have Q2 := Q_chS P2 k (HR.M U)
  have X1 := mul_nonneg hκp.le (nk2_nonneg k (HS.x (HR.P U)))
  have X2 := mul_nonneg hκp.le (nk2_nonneg k (HS.x (HR.M U)))
  have W1 : 0 ≤ σ / 2 * ‖v1‖ ^ 2 := by positivity
  have W2 : 0 ≤ σ / 2 * ‖v2‖ ^ 2 := by positivity
  have hEn := En_pos P1 P2 (v1 := 0) (v2 := 0) hk hκp W1 W2 hne (fun h hf => by
    have : ‖v1‖ = 0 := by
      by_contra h0
      have : 0 < ‖v1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have : 0 < σ / 2 * ‖v1‖ ^ 2 := by positivity
      linarith
    rw [norm_eq_zero, hv1, show f1 = 0 from hf, zero_smul] at this
    simpa using this)
  set En := Qr P1 k (chS P1 (HR.P U)) + Qr P2 k (chS P2 (HR.M U)) + (σ / 2 * ‖v1‖ ^ 2 + σ / 2 * ‖v2‖ ^ 2) +
    κ * (nk2 k (HS.x (HR.P U)) + nk2 k (HS.x (HR.M U))) with hEnd
  set q := √En with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hEn
  have hqq : q * q = En := Real.mul_self_sqrt hEn.le
  -- the correction
  set G := Kh / σ * (‖f1‖ + ‖f2‖) with hG
  have hG0 : 0 ≤ G := by positivity
  have hzη : ∀ f : ℂ, ‖((ρ ^ 4 : ℝ) / z * f : ℂ)‖ ≤ 1 / σ * ‖f‖ := fun f => by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le, ← hσe']
    gcongr; exact hz.trans hzn
  have hsm : ∀ (f : ℂ) (h : H10), ((ρ ^ 4 : ℝ) / z : ℂ) • H1.toL2 ((f • h : H10) : H1) = ((ρ ^ 4 : ℝ) / z * f : ℂ) • H1.toL2 (h : H1) := fun f h => by
    rw [Submodule.coe_smul, map_smul, smul_smul]
  have pt1 : ∀ᵐ x ∂μp, ‖wS P1 (HR.P U) x‖ ≤ ‖v1 x‖ + G * √x := by
    rw [hv1, hsm]
    refine slip_pt (Kh := Kh) _ h1 (dh1.trans (le_max_left _ _)) (hzη f1) (by positivity) ?_
    rw [hG]
    have : 0 ≤ Kh / σ * ‖f2‖ := by positivity
    calc _ = Kh / σ * ‖f1‖ := by ring
      _ ≤ _ := by rw [mul_add]; linarith
  have pt2 : ∀ᵐ x ∂μp, ‖wS P2 (HR.M U) x‖ ≤ ‖v2 x‖ + G * √x := by
    rw [hv2, hsm]
    refine slip_pt (Kh := Kh) _ h2 (dh2.trans (le_max_right _ _)) (hzη f2) (by positivity) ?_
    rw [hG]
    have : 0 ≤ Kh / σ * ‖f1‖ := by positivity
    calc _ = Kh / σ * ‖f2‖ := by ring
      _ ≤ _ := by rw [mul_add]; linarith
  have D : SmD P1 P2 k σ κ G En (fun _ => σ / 2) (fun _ => σ / 2) v1 v2 U :=
    ⟨hk, hk1, hσ0, hκp, hG0, hEn.le, bdd_const _, bdd_const _, fun _ _ => by positivity, fun _ _ => by positivity, pt1, pt2,
      by linarith only [hEnd, Q2, X1, X2, W1, W2], by linarith only [hEnd, Q1, X1, X2, W1, W2], by rw [wq_const, wq_const]; linarith only [hEnd, Q1, Q2, X1, X2],
      by linarith only [hEnd, Q1, Q2, X2, W1, W2], by linarith only [hEnd, Q1, Q2, X1, W1, W2]⟩
  have hpb := hpf P1 P2 k σ κ G En _ _ v1 v2 U hEn D ρ hρ q2 rfl hκ1 (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  rw [← hp, ← hq] at hpb
  have hsρ1 : √ρ ≤ 1 := Real.sqrt_le_one.2 q3
  have hpb' : ‖p‖ ≤ K1 * (q + G) := hpb.trans (by
    calc _ ≤ K1 * 1 * (q + G) := by gcongr
      _ = _ := by ring)
  -- the amplitudes
  have hss : √s = √τ * ρ := by rw [hs, Real.sqrt_mul hτ.le, Real.sqrt_sq hρ.le]
  have hss0 : 0 < √s := Real.sqrt_pos.2 hs0
  have hss1 : √s ≤ 1 := Real.sqrt_le_one.2 hs1
  have hqs : q ≤ q / √s := by rw [le_div_iff₀ hss0]; exact mul_le_of_le_one_right hq0.le hss1
  have F1 := amp1 hc hKf hff hK1 hk hk1 hσ1 hs0 hs1 hG0 hEn hpb' P1 (HR.P U) v1 (by linarith only [hEnd, Q2, X1, X2, W1, W2]) (by linarith only [hEnd, Q1, Q2, X1, X2, W2]) (by linarith only [hEnd, Q1, Q2, X2, W1, W2]) rfl pt1
  have F2 := amp1 hc hKf hff hK1 hk hk1 hσ1 hs0 hs1 hG0 hEn hpb' P2 (HR.M U) v2 (by linarith only [hEnd, Q1, X1, X2, W1, W2]) (by linarith only [hEnd, Q1, Q2, X1, X2, W1]) (by linarith only [hEnd, Q1, Q2, X1, W1, W2]) (by rw [hp, HR.p0_M]) pt2
  obtain ⟨F1', F2', G3⟩ := ampG hτ hρ hσ hss hKh0 hKg0 hq0 (norm_nonneg f1) (norm_nonneg f2) hG F1 F2 (r4.trans (q5.trans (by norm_num))) (r3.trans q6) q3
  obtain ⟨c1, c2⟩ := hcore P1 P2 k σ κ G En _ _ v1 v2 U L.hb D ρ hρ q1 rfl hκN G3 (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  rw [← hp, ← hq] at c1
  have c1' : ‖p‖ ≤ Kp * q := c1.trans (by
    calc _ ≤ Kp * 1 * q := by gcongr
      _ = _ := by ring)
  have c3 := (abs_le.1 c2).1
  -- the right side
  have hRb : ∀ (P : Prof c C) (W : HS) (h : H10), Qr P k (chS P W) ≤ En → H1.f (HS.p W) 0 = p → ‖VFL P - H1.toL2 (h:H1)‖ ≤ δ → ‖faS P W‖ ≤ 2 * Kg * (q / √s) →
      ‖Vs P W - H1.toL2 ((faS P W • h : H10) : H1)‖ ≤ KR * ((Kp + 1) * q) + 2 * Kg * (q / √s) * δ := fun P W h b1 b2 b3 b4 => by
    have b5 := hR P k W
    rw [b2] at b5
    have e0 : Vs P W - H1.toL2 ((faS P W • h : H10) : H1) = (Vs P W - faS P W • VFL P) + faS P W • (VFL P - H1.toL2 (h:H1)) := by
      rw [Submodule.coe_smul, map_smul, smul_sub]; abel
    rw [e0]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have g2 : √(Qr P k (chS P W)) ≤ q := Real.sqrt_le_sqrt b1
    gcongr
    refine b5.trans ?_
    gcongr; linarith only [c1', g2]
  have R1 := hRb P1 (HR.P U) h1 D.E1 rfl hh1 F1'
  have R2 := hRb P2 (HR.M U) h2 D.E2 (HR.p0_M U).symm hh2 F2'
  have hYb : ∀ (P : Prof c C) (W : HS) (h : H10) (K : ℝ), K ≤ Kh → 0 < K → (∀ (k : ℝ) (W : HS), 0 < k → k ≤ 1 → ‖Qs P k (HS.p W) (h:H1)‖ ≤ K * (‖H1.f (HS.p W) 0‖ + √(Qr P k (chS P W)))) →
      Qr P k (chS P W) ≤ En → H1.f (HS.p W) 0 = p → ‖faS P W‖ ≤ 2 * Kg * (q / √s) →
      |(Qs P k (HS.p W) ((faS P W • h : H10) : H1)).re| ≤ 2 * Kg * (q / √s) * (Kh * ((Kp + 1) * q)) := fun P W h K b0 b00 b1 b2 b3 b4 => by
    have b5 := b1 k W hk hk1
    rw [b3] at b5
    have g2 : √(Qr P k (chS P W)) ≤ q := Real.sqrt_le_sqrt b2
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [Submodule.coe_smul, Qs_smul_right, norm_mul, RCLike.norm_conj]
    gcongr
    refine b5.trans ?_
    gcongr; linarith only [c1', g2]
  have Y1 := hYb P1 (HR.P U) h1 Kh1 (le_max_left _ _) hKh1 hY1 D.E1 rfl F1'
  have Y2 := hYb P2 (HR.M U) h2 Kh2 (le_max_right _ _) hKh2 hY2 D.E2 (HR.p0_M U).symm F2'
  have hX : ∀ v R : L2, |(conj z * ⟪v, R⟫).re| ≤ ‖z‖ * (‖v‖ * ‖R‖) := fun v R => by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]; gcongr; exact norm_inner_le_norm _ _
  have hN' : 0 ≤ NtL k U := add_nonneg (nk2_nonneg _ _) (nk2_nonneg _ _)
  have main := slip_ar hη hs0 hz hzn hN' hid (hX _ _) (hX _ _) ((abs_add_le _ _).trans (add_le_add Y1 Y2))
  rw [hσe, hσe', ← hκ] at main
  have e1 : QtL P1 P2 k U + κ * NtL k U + σ / 2 * (‖v1‖ ^ 2 + ‖v2‖ ^ 2) =
      En + (QtL P1 P2 k U - (Qr P1 k (chS P1 (HR.P U)) + Qr P2 k (chS P2 (HR.M U)))) := by rw [hEnd]; unfold NtL; ring
  rw [e1] at main
  exact finC hτ hρ hσ hss hKR0 hKp hKh0 hKg0 hq0 hqq hδ q3 (r1.trans q5) (r2.trans q5) (norm_nonneg _) (norm_nonneg _) R1 R2 c3 main

end

end Tearing
