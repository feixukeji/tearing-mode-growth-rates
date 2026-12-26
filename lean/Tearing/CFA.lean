import Tearing.CFV
import Tearing.OuterD
import Tearing.Barston2

/-! # The constant-flux regime `k ≫ η^{1/4}`: choice of parameters -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

variable {c C : ℝ}

theorem exp_sq_int {μ : ℝ} (hμ : 0 < μ) : IntegrableOn (fun x : ℝ => Real.exp (-(μ * x))) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), Real.exp (-(μ * x)) = 1 / μ := by
  have h1 := integrableOn_exp_mul_Ioi (show -μ < 0 by linarith) 0
  have h2 := integral_exp_mul_Ioi (show -μ < 0 by linarith) 0
  have e : (fun x : ℝ => Real.exp (-(μ * x))) = fun x => Real.exp (-μ * x) := by funext x; congr 1; ring
  rw [e]
  refine ⟨h1, h2.trans ?_⟩
  simp; 

/-- the amplitude bounds `EB` hold with `E = K/k` -/
theorem EB_of (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) : ∃ K, 1 ≤ K ∧
    ∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ kb → EB P k (K / k) ∧ (√k)⁻¹ ≤ √(K / k) ∧ |P.D k| ≤ K / k := by
  obtain ⟨K, hK, h⟩ := outer_bounds hc hC kb hkb
  have hC0 : 0 < C := by linarith
  set S := √(2 / c + kb) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  refine ⟨K * (2 + kb + S) + kb + K * kb + (C / c) ^ 2, ?_, fun P k hk hkb' => ?_⟩
  · have : 0 ≤ (C / c) ^ 2 := by positivity
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ K) hkb.le]
  set L := K * (2 + kb + S) + kb + K * kb + (C / c) ^ 2 with hL
  have hK0 : 0 < K := by linarith
  have hq0 : 0 ≤ (C / c) ^ 2 := by positivity
  have hKkb : 0 ≤ K * kb := by positivity
  have hL1 : K ≤ L := by nlinarith
  have hL2 : K * (1 + kb) ≤ L := by nlinarith
  have hL3 : K * S ≤ L := by nlinarith
  have hL4 : kb ≤ L := by nlinarith
  have hL0 : 0 < L := by linarith
  have hb := h P k hk hkb'
  have hex : ∀ x, 0 ≤ x → Real.exp (-(k * x)) ≤ 1 := fun x hx => Real.exp_le_one_iff.2 (by nlinarith)
  have hex2 : ∀ x, 0 ≤ x → Real.exp (-(c / 2 * x)) ≤ 1 := fun x hx =>
    Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hc.le hx])
  obtain ⟨i1, l1⟩ := exp_sq_int (μ := 2 * k) (by positivity)
  obtain ⟨i2, l2⟩ := exp_sq_int hc
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [le_div_iff₀ hk]; linarith
  · intro x hx
    refine (hb.e_le x hx).trans ?_
    calc _ ≤ K / k * 1 := by gcongr; exact hex x hx
      _ ≤ _ := by rw [mul_one]; gcongr
  · intro x hx
    refine (hb.e1_le x hx).trans ?_
    calc _ ≤ K / k * 1 * (1 + kb) := by gcongr; exacts [hex x hx, hex2 x hx]
      _ = K * (1 + kb) / k := by ring
      _ ≤ _ := by gcongr
  · have hsq : ‖H1.d (P.e k)‖ ^ 2 ≤ (K / k * S) ^ 2 := by
      rw [L2.norm_sq]
      have hG : IntegrableOn (fun x => (K / k) ^ 2 * (2 * Real.exp (-(c * x)) + 2 * k ^ 2 * Real.exp (-(2 * k * x)))) (Ioi 0) :=
        ((i2.const_mul 2).add (i1.const_mul (2 * k ^ 2))).const_mul _
      calc _ ≤ ∫ x in Ioi (0:ℝ), (K / k) ^ 2 * (2 * Real.exp (-(c * x)) + 2 * k ^ 2 * Real.exp (-(2 * k * x))) := by
            apply integral_mono_ae ((L2.memLp _).norm.integrable_sq) hG
            filter_upwards [P.d_e hk, ae_μp_pos] with x b1 hx
            rw [b1, Complex.norm_real, Real.norm_eq_abs]
            have g1 := hb.e1_le x hx.le
            have g2 : Real.exp (-(c / 2 * x)) ^ 2 = Real.exp (-(c * x)) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            have g3 : Real.exp (-(k * x)) ^ 2 = Real.exp (-(2 * k * x)) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            have g4 := hex x hx.le
            have g5 := Real.exp_pos (-(k * x))
            have g6 := Real.exp_pos (-(c / 2 * x))
            calc |P.er1 k x| ^ 2 ≤ (K / k * Real.exp (-(k * x)) * (Real.exp (-(c / 2 * x)) + k)) ^ 2 := by gcongr
              _ = (K / k) ^ 2 * (Real.exp (-(k * x)) * Real.exp (-(c / 2 * x)) + k * Real.exp (-(k * x))) ^ 2 := by ring
              _ ≤ (K / k) ^ 2 * (2 * Real.exp (-(c / 2 * x)) ^ 2 + 2 * k ^ 2 * Real.exp (-(k * x)) ^ 2) := by
                  gcongr
                  have g7 : Real.exp (-(k * x)) * Real.exp (-(c / 2 * x)) ≤ Real.exp (-(c / 2 * x)) :=
                    mul_le_of_le_one_left g6.le g4
                  have g8 := mul_pos g5 g6
                  nlinarith [sq_nonneg (Real.exp (-(k * x)) * Real.exp (-(c / 2 * x)) - k * Real.exp (-(k * x)))]
              _ = _ := by rw [g2, g3]
        _ = (K / k) ^ 2 * (2 / c + k) := by
            rw [integral_const_mul]
            congr 1
            refine (integral_add (i2.const_mul 2) (i1.const_mul (2 * k ^ 2))).trans ?_
            rw [integral_const_mul, integral_const_mul, l1, l2]; field_simp
        _ ≤ (K / k) ^ 2 * (2 / c + kb) := by gcongr
        _ = _ := by rw [mul_pow, hS, Real.sq_sqrt (by positivity)]
    have := abs_le_of_sq_le_sq hsq (by positivity)
    rw [abs_of_nonneg (norm_nonneg _)] at this
    refine this.trans ?_
    calc _ = K * S / k := by ring
      _ ≤ _ := by gcongr
  · have hsq : (√k * ‖H1.toL2 (P.e k)‖) ^ 2 ≤ (K / k) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hk.le, H1.norm_toL2_sq]
      have hG : IntegrableOn (fun x => (K / k) ^ 2 * Real.exp (-(2 * k * x))) (Ioi 0) := i1.const_mul _
      have : ∫ x in Ioi (0:ℝ), ‖H1.f (P.e k) x‖ ^ 2 ≤ (K / k) ^ 2 * (1 / (2 * k)) := by
        rw [← l1, ← integral_const_mul]
        apply integral_mono_ae ((H1.f_memLp _).norm.integrable_sq) hG
        filter_upwards [ae_μp_pos] with x hx
        rw [P.f_e hk hx.le, Complex.norm_real, Real.norm_eq_abs]
        have g3 : Real.exp (-(k * x)) ^ 2 = Real.exp (-(2 * k * x)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [← g3, ← mul_pow]; gcongr; exact hb.e_le x hx.le
      calc _ ≤ k * ((K / k) ^ 2 * (1 / (2 * k))) := by gcongr
        _ = (K / k) ^ 2 * (1 / 2) := by field_simp
        _ ≤ _ := by have : 0 ≤ (K / k) ^ 2 := by positivity
                    linarith
    have := abs_le_of_sq_le_sq hsq (by positivity)
    rw [abs_of_nonneg (by positivity)] at this
    exact this.trans (by gcongr)
  · rw [← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    rw [inv_eq_one_div]; gcongr; linarith
  · have h1 := abs_le.1 hb.D_asym
    have hBc : c ≤ P.B := by
      have := P.F_ge 1 zero_le_one
      rw [min_self, mul_one] at this
      exact le_trans P.B_ge le_rfl
    have h2 : 0 ≤ P.b ^ 2 / (P.B ^ 2 * k) := by have := P.b_pos; positivity
    have h3 : P.b ^ 2 / (P.B ^ 2 * k) ≤ (C / c) ^ 2 / k := by
      rw [← div_div, ← div_pow]
      have := P.b_pos
      have h5 : 0 < P.B := by linarith
      have h6 := P.b_le
      gcongr
    have h4 : K ≤ K * kb / k := by rw [le_div_iff₀ hk]; gcongr
    have h5 : K * kb / k + (C / c) ^ 2 / k ≤ L / k := by
      rw [← add_div]; gcongr; rw [hL]; nlinarith
    rw [abs_le]; constructor <;> linarith

/-- `G(s) = (s/η) ℓ` with `ℓ⁴ = sη/(kb)²` -/
def Gf (b k η s : ℝ) : ℝ := s / η * (b * k / √(s * η)) ^ (-(1/2):ℝ)

theorem Gf_eq {b k η s : ℝ} (hb : 0 < b) (hk : 0 < k) (hη : 0 < η) (hs : 0 < s) :
    Gf b k η s = s ^ (5/4:ℝ) * (η ^ (-(3/4):ℝ) * (k * b) ^ (-(1/2):ℝ)) := by
  unfold Gf
  rw [Real.sqrt_eq_rpow, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    Real.mul_rpow hs.le hη.le, mul_comm b k, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg_one η, mul_inv,
    ← Real.rpow_neg hs.le, ← Real.rpow_neg hη.le]
  have e1 : s ^ (5/4:ℝ) = s * s ^ (-(1/2 * -(1/2)):ℝ) := by
    nth_rewrite 2 [← Real.rpow_one s]; rw [← Real.rpow_add hs]; norm_num
  have e2 : η ^ (-(3/4):ℝ) = η ^ (-1:ℝ) * η ^ (-(1/2 * -(1/2)):ℝ) := by
    rw [← Real.rpow_add hη]; norm_num
  rw [e1, e2]; ring

/-- the FKR rate `((D/C₀)^{4/5} (kb)^{2/5} η^{3/5}` -/
def gF (P : Prof c C) (k η : ℝ) : ℝ := (P.D k / C0) ^ (4/5:ℝ) * (k * P.b) ^ (2/5:ℝ) * η ^ (3/5:ℝ)

theorem C0_pos : 0 < C0 := by
  rw [C0_eq]
  have := Real.Gamma_pos_of_pos (show (0:ℝ) < 3/4 by norm_num)
  positivity

theorem gF_pos (P : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) (hD : 0 < P.D k) : 0 < gF P k η := by
  have := P.b_pos; have := C0_pos; unfold gF; positivity

theorem Gf_gF (P : Prof c C) {k η Λ : ℝ} (hk : 0 < k) (hη : 0 < η) (hD : 0 < P.D k) (hΛ : 0 < Λ) :
    Gf P.b k η (Λ * gF P k η) = Λ ^ (5/4:ℝ) * (P.D k / C0) := by
  have hb := P.b_pos; have hC := C0_pos
  have hg := gF_pos P hk hη hD
  have hDC : 0 < P.D k / C0 := by positivity
  have hkb : 0 < k * P.b := by positivity
  rw [Gf_eq hb hk hη (by positivity), Real.mul_rpow hΛ.le hg.le]
  unfold gF
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hDC.le, ← Real.rpow_mul hkb.le, ← Real.rpow_mul hη.le]
  have e1 : (P.D k / C0) ^ (4/5 * (5/4):ℝ) = P.D k / C0 := by norm_num
  have e2 : (k * P.b) ^ (2/5 * (5/4):ℝ) * (k * P.b) ^ (-(1/2):ℝ) = 1 := by
    rw [← Real.rpow_add hkb]; norm_num
  have e3 : η ^ (3/5 * (5/4):ℝ) * η ^ (-(3/4):ℝ) = 1 := by rw [← Real.rpow_add hη]; norm_num
  rw [e1]
  calc _ = Λ ^ (5/4:ℝ) * (P.D k / C0) * ((k * P.b) ^ (2/5 * (5/4):ℝ) * (k * P.b) ^ (-(1/2):ℝ)) *
        (η ^ (3/5 * (5/4):ℝ) * η ^ (-(3/4):ℝ)) := by ring
    _ = _ := by rw [e2, e3]; ring

/-- **Parameters.** If `G(s) ≍ 1/k` and `k ≥ M η^{1/4}`, the constant-flux energy applies with small error. -/
theorem cf_apply (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) (g1 g2 : ℝ) (hg1 : 0 < g1) (hg2 : 0 < g2) :
    ∃ K, 1 ≤ K ∧ (∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ kb → EB P k (K / k) ∧ |P.D k| ≤ K / k) ∧
    ∀ ε > 0, ∃ M, 0 < M ∧ ∀ (P : Prof c C) (k η s : ℝ), 0 < k → k ≤ kb → 0 < η → M * η ≤ k ^ 4 → 0 < s →
      g1 / k ≤ Gf P.b k η s → Gf P.b k η s ≤ g2 / k →
      CFP P kb k (K / k) (s / η) (s ^ 2 / k ^ 2) (P.b * k / √(s * η)) ∧
        omR (K / k) (s / η) (P.b * k / √(s * η)) ≤ ε ∧ η / (s * k) ≤ ε := by
  obtain ⟨K, hK, hEB⟩ := EB_of hc hC kb hkb
  refine ⟨K, hK, fun P k hk hkb' => ⟨(hEB P k hk hkb').1, (hEB P k hk hkb').2.2⟩, fun ε hε => ?_⟩
  have hK0 : 0 < K := by linarith
  -- target size of `τ = ℓ/k`
  set τ0 := min (1 / K) (min (g1 / kb ^ 2) (min (ε / (4 * (K + g2 + 1))) (min ((ε / 4) ^ 2 / kb) (min (ε * g1 / (4 * kb ^ 2)) (ε * g1 / kb))))) with hτ0
  have hτ0p : 0 < τ0 := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity)))))
  have T1 : τ0 ≤ 1 / K := min_le_left _ _
  have T2 : τ0 ≤ g1 / kb ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have T3 : τ0 ≤ ε / (4 * (K + g2 + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have T4 : τ0 ≤ (ε / 4) ^ 2 / kb := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have T5 : τ0 ≤ ε * g1 / (4 * kb ^ 2) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have T6 : τ0 ≤ ε * g1 / kb := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨√(g2 / (c ^ 2 * τ0 ^ 5)), Real.sqrt_pos.2 (by positivity), fun P k η s hk hkb' hη hM hs hG1 hG2 => ?_⟩
  have hb := P.b_pos; have hbc := P.b_ge
  obtain ⟨hE, hkE, -⟩ := hEB P k hk hkb'
  set σ := s / η with hσd
  set a := P.b * k / √(s * η) with had
  have hsη : 0 < √(s * η) := Real.sqrt_pos.2 (by positivity)
  have hσ0 : 0 < σ := by positivity
  have ha0 : 0 < a := by positivity
  set l := a ^ (-(1/2):ℝ) with hl
  have hl0 : 0 < l := by positivity
  have hG : Gf P.b k η s = σ * l := rfl
  rw [hG] at hG1 hG2
  have hl2 : l ^ 2 = a⁻¹ := by
    rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le, ← Real.rpow_neg_one]; norm_num
  have hl4 : l ^ 4 * (P.b * k) ^ 2 = s * η := by
    have : l ^ 4 = (l ^ 2) ^ 2 := by ring
    rw [this, hl2, had, inv_div, div_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hl5 : l ^ 5 * (P.b * k) ^ 2 = σ * l * η ^ 2 := by
    calc _ = l * (l ^ 4 * (P.b * k) ^ 2) := by ring
      _ = _ := by rw [hl4, hσd]; field_simp
  -- smallness
  set τ := l / k with hτ
  have hlτ : l = τ * k := by rw [hτ]; field_simp
  have hτp : 0 < τ := by positivity
  have hττ : τ ≤ τ0 := by
    have h1 : l ^ 5 * (c * k) ^ 2 ≤ g2 / k * η ^ 2 := by
      calc _ ≤ l ^ 5 * (P.b * k) ^ 2 := by gcongr
        _ = σ * l * η ^ 2 := hl5
        _ ≤ _ := by gcongr
    have h2 : g2 / (c ^ 2 * τ0 ^ 5) * η ^ 2 ≤ k ^ 8 := by
      have : (√(g2 / (c ^ 2 * τ0 ^ 5)) * η) ^ 2 ≤ (k ^ 4) ^ 2 := by gcongr
      rw [mul_pow, Real.sq_sqrt (by positivity)] at this
      calc _ ≤ _ := this
        _ = _ := by ring
    have h3 : τ ^ 5 ≤ τ0 ^ 5 := by
      have h4 : τ ^ 5 * (c ^ 2 * k ^ 8) ≤ τ0 ^ 5 * (c ^ 2 * k ^ 8) := by
        calc _ = l ^ 5 * (c * k) ^ 2 * k := by rw [hlτ]; ring
          _ ≤ g2 / k * η ^ 2 * k := by gcongr
          _ = τ0 ^ 5 * c ^ 2 * (g2 / (c ^ 2 * τ0 ^ 5) * η ^ 2) := by field_simp
          _ ≤ τ0 ^ 5 * c ^ 2 * k ^ 8 := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right h4 (by positivity)
    exact le_of_pow_le_pow_left₀ (by norm_num) hτ0p.le h3
  have hσi : σ⁻¹ ≤ kb ^ 2 / g1 * τ := by
    rw [inv_le_iff_one_le_mul₀ hσ0]
    have h1 : g1 ≤ σ * l * k := by rw [div_le_iff₀ hk] at hG1; exact hG1
    have h2 : g1 ≤ σ * τ * k ^ 2 := by rw [hlτ] at h1; linarith
    calc 1 ≤ σ * τ * k ^ 2 / g1 := by rw [le_div_iff₀ hg1]; linarith
      _ ≤ σ * τ * kb ^ 2 / g1 := by gcongr
      _ = _ := by ring
  have hσ1 : 1 ≤ σ := by
    have : σ⁻¹ ≤ 1 := by
      calc _ ≤ kb ^ 2 / g1 * (g1 / kb ^ 2) := hσi.trans (by gcongr; exact hττ.trans T2)
        _ = 1 := by field_simp
    exact (inv_le_one₀ hσ0).1 this
  have hl12 : √a = l⁻¹ := by rw [hl, Real.rpow_neg ha0.le, inv_inv, Real.sqrt_eq_rpow]
  have hEl : K / k * l ≤ K * τ := le_of_eq (by rw [hτ]; ring)
  have hEa : (K / k) ^ 2 ≤ a := by
    have h1 : K / k * l ≤ 1 := hEl.trans (by
      calc _ ≤ K * (1 / K) := by gcongr; exact hττ.trans T1
        _ = 1 := by field_simp)
    have h2 : K / k ≤ √a := by rw [hl12, ← one_div, le_div_iff₀ hl0]; exact h1
    calc _ ≤ √a ^ 2 := by gcongr
      _ = a := Real.sq_sqrt ha0.le
  refine ⟨⟨hk, hkb', hE, hkE, hσ1, hEa, by positivity, ?_⟩, ?_, ?_⟩
  · rw [had, div_pow, Real.sq_sqrt (by positivity), hσd]; field_simp
  · unfold omR
    have o1 : K / k * a ^ (-(1/2):ℝ) + σ * a⁻¹ ≤ (K + g2) * τ := by
      have h1 : σ * a⁻¹ ≤ g2 * τ := by
        rw [← hl2]
        calc _ = σ * l * l := by ring
          _ ≤ g2 / k * l := by gcongr
          _ = _ := by rw [hτ]; ring
      linarith
    have o2 : a ^ (-(1/4):ℝ) ≤ √(kb * τ) := by
      have : a ^ (-(1/4):ℝ) = √l := by
        rw [hl, Real.sqrt_eq_rpow, ← Real.rpow_mul ha0.le]; norm_num
      rw [this]; apply Real.sqrt_le_sqrt; rw [hlτ, mul_comm]; gcongr
    have o3 : √(kb * τ) ≤ ε / 4 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc _ ≤ kb * ((ε / 4) ^ 2 / kb) := by gcongr; exact hττ.trans T4
        _ = _ := by field_simp
    have o4 : (K + g2) * τ ≤ ε / 4 := by
      calc _ ≤ (K + g2 + 1) * (ε / (4 * (K + g2 + 1))) := mul_le_mul (by linarith) (hττ.trans T3) hτp.le (by positivity)
        _ = _ := by field_simp
    have o5 : σ⁻¹ ≤ ε / 4 := by
      calc _ ≤ kb ^ 2 / g1 * (ε * g1 / (4 * kb ^ 2)) := hσi.trans (by gcongr; exact hττ.trans T5)
        _ = _ := by field_simp
    linarith
  · have h1 : g1 ≤ σ * l * k := by rw [div_le_iff₀ hk] at hG1; exact hG1
    have h3 : η / (s * k) = 1 / (σ * k) := by rw [hσd]; field_simp
    rw [h3, div_le_iff₀ (by positivity)]
    have h4 : τ * kb / g1 ≤ ε := by
      rw [div_le_iff₀ hg1]
      calc _ ≤ ε * g1 / kb * kb := by gcongr; exact hττ.trans T6
        _ = _ := by field_simp
    calc 1 ≤ σ * l * k / g1 := by rw [le_div_iff₀ hg1]; linarith
      _ = τ * k / g1 * (σ * k) := by rw [hlτ]; ring
      _ ≤ τ * kb / g1 * (σ * k) := by gcongr
      _ ≤ _ := by gcongr

end

end Tearing
