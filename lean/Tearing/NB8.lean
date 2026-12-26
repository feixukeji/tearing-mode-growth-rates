import Tearing.NB7

/-! # The MHD system: abstract instability -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace Tearing

noncomputable section

/-- an eigenvector gives a mild solution `e^{λt}W` of the linear equation -/
theorem Par.eig_sol {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] (Q : Par H) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hs : 11 * Q.CK * ‖Q.L‖ * τ ^ (1/4 : ℝ) ≤ 1 / 2) {lam0 : ℂ} {W : H} (hE : Q.E 0 W = W)
    (hmild : ∀ t : ℝ, 0 < t → t ≤ 1 → Complex.exp (lam0 * t) • W = Q.E t W + ∫ s in (0:ℝ)..t, Q.K (t - s) (Q.L (Complex.exp (lam0 * s) • W))) :
    Q.TT hτ hs W = Complex.exp (lam0 * τ) • W := by
  set w0 : Par.Cc τ H := ⟨fun t => Complex.exp (lam0 * (t:ℝ)) • W, by fun_prop⟩ with hw0
  have hsol : Q.SolL hτ W w0 := by
    unfold Par.SolL
    ext1 t
    change Complex.exp (lam0 * (t:ℝ)) • W = Q.E t W + Q.V0 hτ (Par.Lc Q.L w0) t
    rw [Q.V0_eq hτ _ t.2]
    rcases (show (0:ℝ) ≤ t from t.2.1).eq_or_lt with h | h
    · rw [← h]; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, intervalIntegral.integral_same, add_zero]
      rw [hE]
    · rw [hmild t h (t.2.2.trans hτ1)]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le h.le] at hs
      have hs' : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans t.2.2⟩
      change _ = Q.K (t - s) (Par.ext hτ (Par.Lc Q.L w0) s)
      rw [Par.ext_eq hτ _ hs']; rfl
  exact Q.TT_of_sol hτ hs hsol

variable {k : ℝ} (hk : 0 < k) {F F1 F2 F3 : ℝ → ℝ} (h1 : C2b F F1 F2) (h2 : C2b F1 F2 F3) {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η)

local notation "𝒬" => mhd hk F F1 F2 F3 hν hη

theorem mhd_E (t : ℝ) (w : H4) : (𝒬).E t w = Dg (fun i => rc (he k (nu ν η i) t)) (P0 k w) := rfl
theorem mhd_K (t : ℝ) (w : H4) : (𝒬).K t w = Dg (fun i => rc (kh k (nu ν η i) t)) (P0 k w) := rfl
theorem mhd_L : (𝒬).L = LL k F F1 F2 F3 := rfl
theorem mhd_B : (𝒬).B = BB hk := rfl

theorem mG_one (f : LG) : mG μZ (fun _ => 1) f = f := by rw [mG_const, one_smul]

theorem mhd_E0 (w : H4) : (𝒬).E 0 w = P0 k w := by
  rw [mhd_E]; funext i; rw [Dg_apply]
  refine Eq.trans (mG_cong (b := fun _ => 1) (fun p => ?_) _) (mG_one _)
  simp only [rc, he_zero, Complex.ofReal_one]

theorem mhd_E0E (t : ℝ) (ht : 0 ≤ t) (w : H4) : (𝒬).E 0 ((𝒬).E t w) = (𝒬).E t w := by
  rw [mhd_E0, mhd_E, ← Dg_P0 k (fun i => he_Bd (nu_pos hν hη i).le ht) rfl rfl, P0_P0]
theorem mhd_E0K (t : ℝ) (ht : 0 < t) (w : H4) : (𝒬).E 0 ((𝒬).K t w) = (𝒬).K t w := by
  rw [mhd_E0, mhd_K, ← Dg_P0 k (fun i => kh_Bd (nu_pos hν hη i) ht) rfl rfl, P0_P0]

theorem mhd_cE (t : ℝ) (ht : 0 ≤ t) (w : H4) : cH ((𝒬).E t w) = (𝒬).E t (cH w) := by
  rw [mhd_E, mhd_E, cH_Dg (fun i => he_Bd (nu_pos hν hη i).le ht) (fun i p => by unfold he; rw [La_neg]), cH_P0]
theorem mhd_cK (t : ℝ) (ht : 0 < t) (w : H4) : cH ((𝒬).K t w) = (𝒬).K t (cH w) := by
  rw [mhd_K, mhd_K, cH_Dg (fun i => kh_Bd (nu_pos hν hη i) ht) (fun i p => by unfold kh he; rw [La_neg]), cH_P0]

variable (k) in
/-- the `L²` size of a state: `U = Λ^{-7/2} w` -/
def JJ : H4 →L[ℂ] H4 := Dg fun _ => rc fun p => La k p ^ (-(7/4):ℝ)

variable (k) in
def chiR (R : ℝ) (p : ℝ × ℤ) : ℝ := if La k p ≤ R then 1 else 0
theorem chi_BM (R : ℝ) : BM (rc (chiR k R)) 1 := rc_BM (Measurable.ite (setR R) measurable_const measurable_const) fun p => by unfold chiR; split_ifs <;> simp

include hν hη in
theorem mhd_hf (δ : ℝ) (hδ : 0 < δ) : ∃ (Pr : H4 →L[ℂ] H4) (C : ℝ), 0 ≤ C ∧ (∀ v, ‖Pr v‖ ≤ C * ‖JJ k v‖) ∧
    ∀ t, 0 < t → ∀ v, ‖(𝒬).E t (v - Pr v)‖ ≤ δ * t ^ (-(1/8):ℝ) * ‖v‖ := by
  set n0 := min ν η with hn0
  have hn : 0 < n0 := lt_min hν hη
  set c := (‖P0 k‖ + 1) / δ with hc
  have hc0 : 0 < c := by positivity
  set X := c ^ 8 / n0 with hX
  have hX0 : 0 < X := by positivity
  set R := 1 + X with hR
  have hR0 : 0 < R := by positivity
  refine ⟨Dg fun _ => rc (chiR k R), R ^ (7/4:ℝ), by positivity, fun v => ?_, fun t ht v => ?_⟩
  · have b : BM (rc fun p => chiR k R p * La k p ^ (7/4:ℝ)) (R ^ (7/4:ℝ)) := by
      refine rc_BM (by have := La_rpow_meas k (7/4); have : Measurable (chiR k R) := Measurable.ite (setR R) measurable_const measurable_const; fun_prop) fun p => ?_
      have hL := La_pos k p
      unfold chiR; split_ifs with h
      · rw [one_mul, abs_of_pos (by positivity)]; gcongr
      · rw [zero_mul, abs_zero]; positivity
    have e : Dg (fun _ => rc (chiR k R)) v = Dg (fun _ => rc fun p => chiR k R p * La k p ^ (7/4:ℝ)) (JJ k v) := by
      funext i
      unfold JJ
      rw [Dg_apply, Dg_apply, Dg_apply, mG_comp' ⟨_, by positivity, b⟩ (La_Bd (by norm_num))]
      refine mG_cong (fun p => ?_) _
      have hL := La_pos k p
      have : La k p ^ (7/4:ℝ) * La k p ^ (-(7/4):ℝ) = 1 := by rw [← Real.rpow_add hL]; norm_num
      rw [rc_mul]
      simp only [rc]; rw [mul_assoc, this, mul_one]
    rw [e]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact Dg_norm (by positivity) fun _ => b)
  · set D := Dg fun i => rc fun p => he k (nu ν η i) t p * (1 - chiR k R p) with hD
    have hi : ∀ i, Bd (rc (he k (nu ν η i) t)) := fun i => he_Bd (nu_pos hν hη i).le ht.le
    have hchi : Bd (rc (chiR k R)) := ⟨1, zero_le_one, chi_BM R⟩
    have b : ∀ i, BM (rc fun p => he k (nu ν η i) t p * (1 - chiR k R p)) (c⁻¹ * t ^ (-(1/8):ℝ)) := fun i => by
      refine rc_BM (by have := he_meas (k := k) (nu ν η i) t; have : Measurable (chiR k R) := Measurable.ite (setR R) measurable_const measurable_const; fun_prop) fun p => ?_
      unfold chiR; split_ifs with h
      · rw [sub_self, mul_zero, abs_zero]; positivity
      · rw [sub_zero, mul_one, abs_of_pos (he_pos _ _ _)]
        push Not at h
        have hni : n0 ≤ nu ν η i := by fin_cases i <;> [exact min_le_left _ _; exact min_le_left _ _; exact min_le_right _ _; exact min_le_right _ _]
        set x := n0 * t * X with hx
        have hx0 : 0 < x := by positivity
        have a1 : he k (nu ν η i) t p ≤ Real.exp (-x) := by
          have hXL : X ≤ La k p - 1 := by linarith
          have hq : n0 * t * X ≤ nu ν η i * t * (La k p - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hni ht.le) hXL hX0.le (mul_nonneg (nu_pos hν hη i).le ht.le)
          unfold he; exact Real.exp_le_exp.2 (neg_le_neg hq)
        have a2 : x ^ (1/8:ℝ) * Real.exp (-x) ≤ 1 := by
          have : x ^ (1/8:ℝ) ≤ Real.exp x := by
            calc x ^ (1/8:ℝ) ≤ (x + 1) ^ (1/8:ℝ) := by gcongr; linarith
              _ ≤ (x + 1) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              _ = x + 1 := Real.rpow_one _
              _ ≤ _ := Real.add_one_le_exp x
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact this
        have a3 : x ^ (1/8:ℝ) = c * t ^ (1/8:ℝ) := by
          have : x = c ^ 8 * t := by rw [hx, hX]; field_simp
          rw [this, Real.mul_rpow (by positivity) ht.le, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
        rw [a3] at a2
        have ht8 : 0 < t ^ (1/8:ℝ) := by positivity
        rw [Real.rpow_neg ht.le, ← mul_inv, ← one_div, le_div_iff₀ (by positivity)]
        calc _ ≤ Real.exp (-x) * (c * t ^ (1/8:ℝ)) := by gcongr
          _ = c * t ^ (1/8:ℝ) * Real.exp (-x) := mul_comm _ _
          _ ≤ 1 := a2
    have e : (𝒬).E t (v - Dg (fun _ => rc (chiR k R)) v) = D (P0 k v) := by
      rw [mhd_E, map_sub, ← Dg_P0 k (fun _ => hchi) rfl rfl]
      funext i
      rw [hD, Dg_apply, Dg_apply, Pi.sub_apply, map_sub, Dg_apply, mG_comp' (hi i) hchi, sub_eq_iff_eq_add]
      obtain ⟨C, hC, bb⟩ := (hi i).mul hchi
      rw [← mG_add (by positivity) (b i) hC bb]
      refine mG_cong (fun p => ?_) _
      simp only [rc]; push_cast; ring
    rw [e]
    have hc' : c⁻¹ * (‖P0 k‖ + 1) = δ := by rw [hc]; field_simp
    calc _ ≤ (c⁻¹ * t ^ (-(1/8):ℝ)) * (‖P0 k‖ * ‖v‖) := (D.le_opNorm _).trans (by gcongr; exacts [Dg_norm (by positivity) b, (P0 k).le_opNorm v])
      _ ≤ (c⁻¹ * t ^ (-(1/8):ℝ)) * ((‖P0 k‖ + 1) * ‖v‖) := by gcongr; linarith
      _ = (c⁻¹ * (‖P0 k‖ + 1)) * t ^ (-(1/8):ℝ) * ‖v‖ := by ring
      _ = _ := by rw [hc']

include h1 h2 in
/-- abstract nonlinear instability for the MHD system: an unstable eigenvector (as a mild solution `e^{λt}W` of the linear equation) gives chains of
nonlinear mild solutions on intervals of length `τ` -/
theorem mhd_instab {lam0 : ℂ} (hl : 0 < lam0.re) {W : H4} (hW : W ≠ 0)
    (hmild : ∀ t : ℝ, 0 < t → t ≤ 1 → Complex.exp (lam0 * t) • W = (𝒬).E t W + ∫ s in (0:ℝ)..t, (𝒬).K (t - s) ((𝒬).L (Complex.exp (lam0 * s) • W)))
    (hP : P0 k W = W) :
    ∃ τ, ∃ hτ : 0 < τ, τ ≤ 1 ∧ ∃ c0 > 0, ∃ C0 > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 → ∃ (n : ℕ) (u : ℕ → H4) (w : ℕ → Par.Cc τ H4), ‖u 0‖ ≤ ε ∧
      (∀ j ≤ n, cH (u j) = u j ∧ P0 k (u j) = u j) ∧
      (∀ j < n, (𝒬).Sol hτ (u j) (w j) ∧ Par.evE hτ (w j) = u (j + 1) ∧ ∀ t, cH (w j t) = w j t) ∧ c0 ≤ ‖JJ k (u n)‖ ∧ (n + 1) * τ ≤ C0 * Real.log (1 / ε) := by
  have hCK := (𝒬).CK_pos
  set D := 22 * (𝒬).CK * (‖(𝒬).L‖ + 1) + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; have : 0 ≤ 22 * (𝒬).CK * (‖(𝒬).L‖ + 1) := by positivity
                         linarith
  set τ := D⁻¹ ^ 4 with hτd
  have hτ : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hD1)
  have hτ4 : τ ^ (1/4:ℝ) = D⁻¹ := by rw [hτd, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hs : 11 * (𝒬).CK * ‖(𝒬).L‖ * τ ^ (1/4:ℝ) ≤ 1 / 2 := by
    rw [hτ4, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [hD]; nlinarith [norm_nonneg (𝒬).L]
  refine ⟨τ, hτ, hτ1, ?_⟩
  have hTW : (𝒬).TT hτ hs W = Complex.exp (lam0 * τ) • W := (𝒬).eig_sol hτ hτ1 hs (by rw [mhd_E0, hP]) hmild
  have hz : 1 < ‖Complex.exp (lam0 * τ)‖ := by
    rw [Complex.norm_exp, Real.one_lt_exp_iff]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; positivity
  have key := (𝒬).instab hτ hs cH cH_cH (fun t ht v => mhd_cE hk hν hη t ht v) (fun t ht v => mhd_cK hk hν hη t ht v)
    (fun v => cH_L hk h1 h2 v) (fun u v => cH_B hk u v) (fun t ht v => mhd_E0E hk hν hη t ht v) (fun t ht v => mhd_E0K hk hν hη t ht v) (JJ k)
    (fun δ hδ => by
      obtain ⟨Pr, C, a1, a2, a3⟩ := mhd_hf hk (F := F) (F1 := F1) (F2 := F2) (F3 := F3) hν hη δ hδ
      exact ⟨Pr, C, a1, a2, fun t ht _ v => a3 t ht v⟩) hz hW hTW
  simpa only [mhd_E0] using key

end

end Tearing
