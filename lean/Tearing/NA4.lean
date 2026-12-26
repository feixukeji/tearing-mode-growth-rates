import Tearing.NA3

/-! # Abstract semilinear parabolic equations: nonlinear instability -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- real data growing like `ρ^j` up to time `n`, with a lower bound in the weak norm `‖J ·‖` -/
theorem real_dir [CompleteSpace H] [Nontrivial H] (T J E0 : H →L[ℂ] H) (c : H →ₗᵢ⋆[ℂ] H) (hcc : ∀ v, c (c v) = v) (hT : ∀ v, c (T v) = T (c v)) (hE0 : ∀ v, c (E0 v) = E0 (c v))
    (hET : ∀ v, E0 (T v) = T v) {Cq : ℝ} (hCq : 0 < Cq) (hq : ∀ v, ‖T v‖ ≤ 1 / 2 * ‖v‖ + Cq * ‖J v‖) {ρ : ℝ} (hρ : 1 < ρ)
    (hs : spectralRadius ℂ T = ENNReal.ofReal ρ) :
    ∃ a > 0, ∃ κ > 0, ∀ n : ℕ, ∃ w, c w = w ∧ E0 w = w ∧ (∀ j ≤ n, ‖(T ^ j) w‖ ≤ a * ρ ^ j) ∧ κ * ρ ^ n ≤ ‖J ((T ^ n) w)‖ := by
  obtain ⟨z, hz, -, happ⟩ := approx_eig T
  have hzρ : ‖z‖ = ρ := by
    rw [hs] at hz
    have h1 := congrArg ENNReal.toReal hz
    rw [ENNReal.toReal_ofReal (by linarith)] at h1; simpa using h1
  refine ⟨‖T‖ + 1, by positivity, 1 / (8 * Cq), by positivity, fun n => ?_⟩
  obtain ⟨C, hC, hpow⟩ := approx_pow T z (n + 1)
  have hTn : 0 ≤ ‖T‖ := norm_nonneg _
  set κ := min (ρ - 1) (1 / 6 / (C * (‖T‖ + 1))) with hκ
  have hκ0 : 0 < κ := lt_min (by linarith) (by positivity)
  obtain ⟨v, hv1, hv2⟩ := happ κ hκ0
  -- `w = T v`
  set w := T v with hw
  have w1 : 1 ≤ ‖w‖ := by
    have h1 := norm_sub_norm_le (z • v) (z • v - T v)
    rw [sub_sub_cancel, norm_smul, hzρ, hv1, mul_one, norm_sub_rev] at h1
    have : κ ≤ ρ - 1 := min_le_left _ _
    linarith
  have w2 : ‖w‖ ≤ ‖T‖ := by have := T.le_opNorm v; rwa [hv1, mul_one] at this
  have w3 : ‖T w - z • w‖ ≤ ‖T‖ * κ := by
    have : T w - z • w = T (T v - z • v) := by rw [map_sub, map_smul]
    rw [this]; exact (T.le_opNorm _).trans (by gcongr)
  have w4 : ∀ j ≤ n + 1, ‖(T ^ j) w - z ^ j • w‖ ≤ 1 / 6 := fun j hj => by
    refine (hpow j hj w).trans ?_
    calc C * ‖T w - z • w‖ ≤ C * (‖T‖ * (1 / 6 / (C * (‖T‖ + 1)))) := by gcongr; exact w3.trans (by gcongr; exact min_le_right _ _)
      _ = 1 / 6 * (‖T‖ / (‖T‖ + 1)) := by field_simp
      _ ≤ 1 / 6 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := mul_one _
  have hzj : ∀ j : ℕ, ‖z ^ j • w‖ = ρ ^ j * ‖w‖ := fun j => by rw [norm_smul, norm_pow, hzρ]
  have hρj : ∀ j : ℕ, 1 ≤ ρ ^ j := fun j => one_le_pow₀ hρ.le
  have up : ∀ j ≤ n + 1, ‖(T ^ j) w‖ ≤ ρ ^ j * ‖w‖ + 1 / 6 := fun j hj => by
    have := norm_add_le (z ^ j • w) ((T ^ j) w - z ^ j • w)
    rw [add_sub_cancel, hzj] at this; linarith [w4 j hj]
  have lo : ∀ j ≤ n + 1, ρ ^ j * ‖w‖ - 1 / 6 ≤ ‖(T ^ j) w‖ := fun j hj => by
    have := norm_sub_norm_le (z ^ j • w) (z ^ j • w - (T ^ j) w)
    rw [sub_sub_cancel, hzj, norm_sub_rev] at this; linarith [w4 j hj]
  -- lower bound in the weak norm
  have hJ : 1 / (4 * Cq) * ρ ^ n ≤ ‖J ((T ^ n) w)‖ := by
    have h1 := hq ((T ^ n) w)
    have h2 : T ((T ^ n) w) = (T ^ (n + 1)) w := by rw [pow_succ']; rfl
    rw [h2] at h1
    have h3 := lo (n + 1) le_rfl
    have h4 := up n (Nat.le_succ n)
    have h5 : ρ ^ n * ‖w‖ ≤ ρ ^ (n + 1) * ‖w‖ := by gcongr; exacts [hρ.le, Nat.le_succ n]
    have h6 : ρ ^ n * 1 ≤ ρ ^ n * ‖w‖ := by gcongr
    have h7 := hρj n
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- real and imaginary parts
  set wr := (1/2:ℂ) • (w + c w) with hwr
  set wi := (Complex.I / 2) • (c w - w) with hwi
  have hw0 : w = wr + Complex.I • wi := by
    rw [hwr, hwi, smul_smul, show Complex.I * (Complex.I / 2) = -(1/2:ℂ) by rw [mul_div_assoc', Complex.I_mul_I]; norm_num]
    module
  have cr : c wr = wr := by
    rw [hwr, c.map_smulₛₗ, map_add, hcc, add_comm (c w)]; congr 1; rw [map_div₀, map_one, show (starRingEnd ℂ) 2 = 2 from Complex.conj_ofNat 2]
  have ci : c wi = wi := by
    rw [hwi, c.map_smulₛₗ, map_sub, hcc, map_div₀, Complex.conj_I, show (starRingEnd ℂ) 2 = 2 from Complex.conj_ofNat 2, neg_div, neg_smul, ← smul_neg, neg_sub]
  have hcT : ∀ (j : ℕ) (u : H), c ((T ^ j) u) = (T ^ j) (c u) := fun j => by
    induction j with
    | zero => intro u; rfl
    | succ j ih => intro u; rw [pow_succ']; change c (T ((T ^ j) u)) = T ((T ^ j) (c u)); rw [hT, ih]
  have hEw : E0 w = w := hET v
  have Er : E0 wr = wr := by rw [hwr, map_smul, map_add, ← hE0, hEw]
  have Ei : E0 wi = wi := by rw [hwi, map_smul, map_sub, ← hE0, hEw]
  have nr : ∀ j : ℕ, ‖(T ^ j) wr‖ ≤ ‖(T ^ j) w‖ := fun j => by
    rw [hwr, map_smul, map_add, ← hcT, norm_smul]
    have := norm_add_le ((T ^ j) w) (c ((T ^ j) w))
    rw [c.norm_map] at this
    have e : ‖(1/2:ℂ)‖ = 1 / 2 := by norm_num
    rw [e]; linarith
  have ni : ∀ j : ℕ, ‖(T ^ j) wi‖ ≤ ‖(T ^ j) w‖ := fun j => by
    rw [hwi, map_smul, map_sub, ← hcT, norm_smul]
    have := norm_sub_le (c ((T ^ j) w)) ((T ^ j) w)
    rw [c.norm_map] at this
    have e : ‖(Complex.I/2:ℂ)‖ = 1 / 2 := by rw [norm_div, Complex.norm_I]; norm_num
    rw [e]; linarith
  have bd : ∀ j ≤ n, ‖(T ^ j) w‖ ≤ (‖T‖ + 1) * ρ ^ j := fun j hj => by
    have := up j (by omega)
    have h1 : ρ ^ j * ‖w‖ ≤ ρ ^ j * ‖T‖ := by gcongr
    linarith [hρj j]
  have split : ‖J ((T ^ n) w)‖ ≤ ‖J ((T ^ n) wr)‖ + ‖J ((T ^ n) wi)‖ := by
    nth_rw 1 [hw0]
    have e : J ((T ^ n) (wr + Complex.I • wi)) = J ((T ^ n) wr) + Complex.I • J ((T ^ n) wi) := by
      rw [map_add, map_add, map_smul (T ^ n) Complex.I wi, map_smul J Complex.I]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
  have e8 : 1 / (4 * Cq) * ρ ^ n = 2 * (1 / (8 * Cq) * ρ ^ n) := by field_simp; norm_num
  rcases le_total (‖J ((T ^ n) wi)‖) (‖J ((T ^ n) wr)‖) with h | h
  · exact ⟨wr, cr, Er, fun j hj => (nr j).trans (bd j hj), by linarith⟩
  · exact ⟨wi, ci, Ei, fun j hj => (ni j).trans (bd j hj), by linarith⟩

/-- the discrete nonlinear iteration stays close to the linear one -/
theorem discrete (T : H →L[ℂ] H) (Ψ : H → H) {r C2 : ℝ} (hr : 0 < r) (hC2 : 0 < C2) (hΨ : ∀ v, ‖v‖ ≤ r → ‖Ψ v - T v‖ ≤ C2 * ‖v‖ ^ 2)
    {ρ ρ1 C a : ℝ} (hρ : 1 < ρ) (hρ1 : 0 < ρ1) (h12 : ρ1 < ρ ^ 2) (hC : 0 < C) (hpow : ∀ n : ℕ, ‖T ^ n‖ ≤ C * ρ1 ^ n) (ha : 0 < a) :
    ∃ C4 > 0, ∃ δ0 > 0, δ0 ≤ 1 ∧ ∀ (w : H) (n : ℕ) (ε : ℝ), 0 < ε → ε * ρ ^ n ≤ δ0 → (∀ j ≤ n, ‖(T ^ j) w‖ ≤ a * ρ ^ j) →
      ∀ j ≤ n, ‖Ψ^[j] ((ε:ℂ) • w)‖ ≤ r ∧ ‖Ψ^[j] ((ε:ℂ) • w) - (ε:ℂ) • (T ^ j) w‖ ≤ C4 * (ε * ρ ^ j) ^ 2 := by
  have hρ0 : 0 < ρ := by linarith
  set θ := ρ1 / ρ ^ 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by positivity)]; exact h12
  set C4 := C * C2 * (2 * a) ^ 2 / (1 - θ) with hC4
  have h1θ : 0 < 1 - θ := by linarith
  have hC40 : 0 < C4 := by positivity
  set δ0 := min 1 (min (a / C4) (r / (2 * a))) with hδ0
  refine ⟨C4, hC40, δ0, lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, fun w n ε hε hεn hw => ?_⟩
  set u : ℕ → H := fun j => Ψ^[j] ((ε:ℂ) • w) with hu
  have us : ∀ j, u (j + 1) = Ψ (u j) := fun j => Function.iterate_succ_apply' _ _ _
  have εj : ∀ j ≤ n, ε * ρ ^ j ≤ δ0 := fun j hj => le_trans (by gcongr; exact hρ.le) hεn
  have linb : ∀ j ≤ n, ‖(ε:ℂ) • (T ^ j) w‖ ≤ a * (ε * ρ ^ j) := fun j hj => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    calc _ ≤ ε * (a * ρ ^ j) := by gcongr; exact hw j hj
      _ = _ := by ring
  -- the bound on `u j` from the error bound
  have ub : ∀ j ≤ n, ‖u j - (ε:ℂ) • (T ^ j) w‖ ≤ C4 * (ε * ρ ^ j) ^ 2 → ‖u j‖ ≤ 2 * a * (ε * ρ ^ j) ∧ ‖u j‖ ≤ r := fun j hj h => by
    have p : 0 < ε * ρ ^ j := by positivity
    have h1 : C4 * (ε * ρ ^ j) ^ 2 ≤ a * (ε * ρ ^ j) := by
      have : ε * ρ ^ j ≤ a / C4 := (εj j hj).trans ((min_le_right _ _).trans (min_le_left _ _))
      calc _ = C4 * (ε * ρ ^ j) * (ε * ρ ^ j) := by ring
        _ ≤ C4 * (a / C4) * (ε * ρ ^ j) := by gcongr
        _ = _ := by field_simp
    have h2 : ‖u j‖ ≤ 2 * a * (ε * ρ ^ j) := by
      have := norm_add_le ((ε:ℂ) • (T ^ j) w) (u j - (ε:ℂ) • (T ^ j) w)
      rw [add_sub_cancel] at this
      linarith [linb j hj]
    refine ⟨h2, h2.trans ?_⟩
    calc _ ≤ 2 * a * (r / (2 * a)) := by gcongr; exact (εj j hj).trans ((min_le_right _ _).trans (min_le_right _ _))
      _ = r := by field_simp
  -- the sum formula
  have sum : ∀ j, u j - (ε:ℂ) • (T ^ j) w = ∑ i ∈ Finset.range j, (T ^ (j - 1 - i)) (Ψ (u i) - T (u i)) := by
    intro j
    induction j with
    | zero => simp [hu]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have e1 : ∑ i ∈ Finset.range j, (T ^ (j + 1 - 1 - i)) (Ψ (u i) - T (u i)) = T (∑ i ∈ Finset.range j, (T ^ (j - 1 - i)) (Ψ (u i) - T (u i))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [show j + 1 - 1 - i = (j - 1 - i) + 1 by omega, pow_succ']; rfl
      rw [e1, ← ih, us, map_sub, map_smul, show j + 1 - 1 - j = 0 by omega, pow_zero, pow_succ']
      change _ - (ε:ℂ) • T ((T ^ j) w) = _ + (Ψ (u j) - T (u j))
      abel
  have main : ∀ j ≤ n, ‖u j - (ε:ℂ) • (T ^ j) w‖ ≤ C4 * (ε * ρ ^ j) ^ 2 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases j with _ | j
      · have : u 0 - (ε:ℂ) • (T ^ 0) w = 0 := sub_self _
        rw [this, norm_zero]; positivity
      rw [sum]
      have hterm : ∀ i ∈ Finset.range (j + 1), ‖(T ^ (j + 1 - 1 - i)) (Ψ (u i) - T (u i))‖ ≤ C * C2 * (2 * a) ^ 2 * (ε * ρ ^ j) ^ 2 * θ ^ (j - i) := fun i hi => by
        have hi' := Finset.mem_range.1 hi
        obtain ⟨b1, b2⟩ := ub i (by omega) (ih i hi' (by omega))
        have h1 := hΨ (u i) b2
        have e : ρ ^ (2 * j) = ρ ^ (2 * i) * (ρ ^ 2) ^ (j - i) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        calc _ ≤ ‖T ^ (j + 1 - 1 - i)‖ * ‖Ψ (u i) - T (u i)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C * ρ1 ^ (j - i)) * (C2 * (2 * a * (ε * ρ ^ i)) ^ 2) := by gcongr; exacts [hpow _, h1.trans (by gcongr)]
          _ = C * C2 * (2 * a) ^ 2 * ε ^ 2 * (ρ ^ (2 * i) * ρ1 ^ (j - i)) := by rw [pow_mul' ρ 2 i]; ring
          _ = C * C2 * (2 * a) ^ 2 * ε ^ 2 * (ρ ^ (2 * j) * θ ^ (j - i)) := by rw [hθ, div_pow, e]; field_simp
          _ = _ := by rw [pow_mul' ρ 2 j]; ring
      have hgeo : ∑ i ∈ Finset.range (j + 1), θ ^ (j - i) ≤ 1 / (1 - θ) := by
        have e := Finset.sum_range_reflect (fun i => θ ^ i) (j + 1)
        simp only [Nat.add_sub_cancel] at e
        rw [e, one_div, ← tsum_geometric_of_lt_one hθ0.le hθ1]
        exact (summable_geometric_of_lt_one hθ0.le hθ1).sum_le_tsum _ fun i _ => by positivity
      calc _ ≤ ∑ i ∈ Finset.range (j + 1), C * C2 * (2 * a) ^ 2 * (ε * ρ ^ j) ^ 2 * θ ^ (j - i) := norm_sum_le_of_le _ hterm
        _ = C * C2 * (2 * a) ^ 2 * (ε * ρ ^ j) ^ 2 * ∑ i ∈ Finset.range (j + 1), θ ^ (j - i) := by rw [Finset.mul_sum]
        _ ≤ C * C2 * (2 * a) ^ 2 * (ε * ρ ^ j) ^ 2 * (1 / (1 - θ)) := by gcongr
        _ = C4 * (ε * ρ ^ j) ^ 2 := by rw [hC4]; ring
        _ ≤ _ := by gcongr; exacts [hρ.le, Nat.le_succ j]
  exact fun j hj => ⟨(ub j hj (main j hj)).2, main j hj⟩

namespace Par

variable (Q : Par H) {τ : ℝ} (hτ : 0 < τ) [CompleteSpace H]

/-- **Abstract nonlinear instability.** `z0` with `|z0| > 1` is an eigenvalue of the linear time-`τ` map. -/
theorem instab (hs : 11 * Q.CK * ‖Q.L‖ * τ ^ (1/4 : ℝ) ≤ 1 / 2)
    (c : H →ₗᵢ⋆[ℂ] H) (hcc : ∀ v, c (c v) = v) (hE : ∀ t, 0 ≤ t → ∀ v, c (Q.E t v) = Q.E t (c v)) (hK : ∀ t, 0 < t → ∀ v, c (Q.K t v) = Q.K t (c v))
    (hL : ∀ v, c (Q.L v) = Q.L (c v)) (hB : ∀ u v, c (Q.B u v) = Q.B (c u) (c v))
    (hE0 : ∀ t, 0 ≤ t → ∀ v, Q.E 0 (Q.E t v) = Q.E t v) (hK0 : ∀ t, 0 < t → ∀ v, Q.E 0 (Q.K t v) = Q.K t v)
    (J : H →L[ℂ] H) (hP : ∀ δ > 0, ∃ (Pr : H →L[ℂ] H) (C : ℝ), 0 ≤ C ∧ (∀ v, ‖Pr v‖ ≤ C * ‖J v‖) ∧
      ∀ t, 0 < t → t ≤ τ → ∀ v, ‖Q.E t (v - Pr v)‖ ≤ δ * t ^ (-(1/8):ℝ) * ‖v‖)
    {z0 : ℂ} (hz0 : 1 < ‖z0‖) {W : H} (hW : W ≠ 0) (hTW : Q.TT hτ hs W = z0 • W) :
    ∃ c0 > 0, ∃ C0 > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 → ∃ (n : ℕ) (u : ℕ → H) (w : ℕ → Cc τ H), ‖u 0‖ ≤ ε ∧ (∀ j ≤ n, c (u j) = u j ∧ Q.E 0 (u j) = u j) ∧
      (∀ j < n, Q.Sol hτ (u j) (w j) ∧ evE hτ (w j) = u (j + 1) ∧ ∀ t, c (w j t) = w j t) ∧ c0 ≤ ‖J (u n)‖ ∧ (n + 1) * τ ≤ C0 * Real.log (1 / ε) := by
  haveI : Nontrivial H := ⟨W, 0, hW⟩
  set T := Q.TT hτ hs with hT
  have hTc : ∀ v, c (T v) = T (c v) := Q.TT_conj hτ hs c hE hK hL
  -- `E 0` fixes values of the Volterra operator and of solutions
  have E0V : ∀ (g : Cc τ H) t, Q.E 0 (Q.V0 hτ g t) = Q.V0 hτ g t := fun g t => by
    unfold V0
    rw [← ContinuousLinearMap.integral_comp_comm _ (Q.ig_int hτ g t)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [ig]; split_ifs
    · exact hK0 s hs.1 _
    · exact map_zero _
  have hET : ∀ v, Q.E 0 (T v) = T v := fun v => by
    set a := Q.RR hτ hs (Q.EE v) with ha
    have h0 := Q.RR_eq hτ hs (Q.EE v)
    rw [← ha] at h0
    have h1 : T v = Q.E τ v + Q.V0 hτ (Lc Q.L a) τ := congrArg (fun f : Cc τ H => f ⟨τ, hτ.le, le_rfl⟩) h0
    rw [h1, map_add, hE0 τ hτ.le, E0V]
  -- spectral radius
  obtain ⟨ρ, hρs⟩ : ∃ ρ : ℝ, spectralRadius ℂ T = ENNReal.ofReal ρ :=
    ⟨(spectralRadius ℂ T).toReal, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) T))).symm⟩
  have hzs : z0 ∈ spectrum ℂ T := by
    intro hz
    obtain ⟨u, hu⟩ := (hz : IsUnit (algebraMap ℂ (H →L[ℂ] H) z0 - T))
    have h1 : (u : H →L[ℂ] H) W = 0 := by
      rw [hu]; change z0 • W - T W = 0; rw [hTW, sub_self]
    have h2 : (↑u⁻¹ : H →L[ℂ] H) ((u : H →L[ℂ] H) W) = W := congrArg (fun S : H →L[ℂ] H => S W) u.inv_mul
    rw [h1, map_zero] at h2; exact hW h2.symm
  have hρ : 1 < ρ := by
    have h1 : (‖z0‖₊ : ENNReal) ≤ spectralRadius ℂ T := by rw [spectralRadius_eq_of_unital]; exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ T) => ‖k‖ₑ) z0 hzs
    rw [hρs] at h1
    have h2 : ENNReal.ofReal ‖z0‖ ≤ ENNReal.ofReal ρ := by rw [ofReal_norm]; exact h1
    by_contra hcon
    have h3 : ENNReal.ofReal ρ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (not_lt.1 hcon)
    have h4 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 (h2.trans h3)
    linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨Cq, hCq, hq⟩ := Q.TT_hf hτ hs J hP
  obtain ⟨a, ha, κ, hκ, hdir⟩ := real_dir T J (Q.E 0) c hcc hTc (hE 0 le_rfl) hET hCq hq hρ hρs
  set ρ1 := (ρ + ρ ^ 2) / 2 with hρ1
  have h1 : ρ < ρ1 := by rw [hρ1]; nlinarith
  have h2 : ρ1 < ρ ^ 2 := by rw [hρ1]; nlinarith
  obtain ⟨C, hC, hpow⟩ := pow_bound T (ρ := ρ1) (by linarith) (by rw [hρs]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h1)
  obtain ⟨r, hr, C1, hC1, C2, hC2, hsol⟩ := Q.exists_sol hτ hs
  -- the solution operator
  choose! Φ hΦ1 hΦ2 hΦ3 hΦ4 using hsol
  set Ψ : H → H := fun v => evE hτ (Φ v) with hΨ
  obtain ⟨C4, hC4, δ1, hδ1, hδ11, hdisc⟩ := discrete T Ψ hr hC2 hΦ3 hρ (by linarith) h2 hC hpow ha
  set δ0 := min δ1 (κ / (2 * (‖J‖ + 1) * C4)) with hδ0
  have hδ00 : 0 < δ0 := lt_min hδ1 (by positivity)
  have hδ01 : δ0 ≤ 1 := (min_le_left _ _).trans hδ11
  have hlρ : 0 < Real.log ρ := Real.log_pos hρ
  have ha' : 0 < max a 1 := lt_max_of_lt_right one_pos
  refine ⟨κ * (δ0 / ρ) / 2, by positivity, ((1 + Real.log (max a 1)) / Real.log ρ + 1) * τ, by have := Real.log_nonneg (le_max_right a 1); positivity, min δ0 (Real.exp (-1)), lt_min hδ00 (Real.exp_pos _), fun ε hε hε0 => ?_⟩
  -- scale the data
  set ε' := ε / max a 1 with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' ≤ ε := div_le_self hε.le (le_max_right _ _)
  have hε'δ : ε' ≤ δ0 := hε'1.trans (hε0.trans (min_le_left _ _))
  have hlog1 : 1 ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv, le_neg]
    have := Real.log_le_log hε (hε0.trans (min_le_right _ _))
    rwa [Real.log_exp] at this
  set n := ⌊Real.log (δ0 / ε') / Real.log ρ⌋₊ with hn
  have hx0 : 0 ≤ Real.log (δ0 / ε') / Real.log ρ := div_nonneg (Real.log_nonneg ((one_le_div hε'0).2 hε'δ)) hlρ.le
  have n1 : ε' * ρ ^ n ≤ δ0 := by
    have h3 := Nat.floor_le hx0
    rw [← hn, le_div_iff₀ hlρ, ← Real.log_pow] at h3
    have := (Real.log_le_log_iff (by positivity) (by positivity)).1 h3
    rwa [le_div_iff₀' hε'0] at this
  have n2 : δ0 / ρ ≤ ε' * ρ ^ n := by
    have h3 := (Nat.lt_floor_add_one (Real.log (δ0 / ε') / Real.log ρ)).le
    rw [← hn, div_le_iff₀ hlρ, ← Nat.cast_add_one, ← Real.log_pow] at h3
    have := (Real.log_le_log_iff (by positivity) (by positivity)).1 h3
    rw [div_le_iff₀' hε'0, pow_succ] at this
    rw [div_le_iff₀ hρ0]; linarith
  obtain ⟨w, w1, w2, w3, w4⟩ := hdir n
  have hdisc := hdisc w n ε' hε'0 (n1.trans (min_le_left _ _)) w3
  set u : ℕ → H := fun j => Ψ^[j] ((ε':ℂ) • w) with hu
  have us : ∀ j, u (j + 1) = Ψ (u j) := fun j => Function.iterate_succ_apply' _ _ _
  have real : ∀ j ≤ n, c (u j) = u j → ∀ t, c (Φ (u j) t) = Φ (u j) t := fun j hj h3 => by
    obtain ⟨w', a1, a2, a3⟩ := Q.Sol_conj hτ c hE hK hL hB (hΦ1 (u j) (hdisc j hj).1)
    rw [h3] at a3
    have := hΦ4 (u j) (hdisc j hj).1 w' a3 a2
    intro t; rw [← a1, this]
  have cu : ∀ j ≤ n, c (u j) = u j ∧ Q.E 0 (u j) = u j := by
    intro j
    induction j with
    | zero =>
      intro _
      constructor
      · change c ((ε':ℂ) • w) = (ε':ℂ) • w
        rw [c.map_smulₛₗ, Complex.conj_ofReal, w1]
      · change Q.E 0 ((ε':ℂ) • w) = (ε':ℂ) • w
        rw [map_smul, w2]
    | succ j ih =>
      intro hj
      have hj' : j ≤ n := by omega
      rw [us]
      refine ⟨real j hj' (ih hj').1 _, ?_⟩
      have h3 : Ψ (u j) = Q.E τ (u j) + Q.V0 hτ _ τ := congrArg (fun f : Cc τ H => f ⟨τ, hτ.le, le_rfl⟩) (hΦ1 (u j) (hdisc j hj').1)
      rw [h3, map_add, hE0 τ hτ.le, E0V]
  refine ⟨n, u, fun j => Φ (u j), ?_, cu, fun j hj => ⟨hΦ1 (u j) (hdisc j hj.le).1, (us j).symm, real j hj.le (cu j hj.le).1⟩, ?_, ?_⟩
  · change ‖(ε':ℂ) • w‖ ≤ ε
    have h3 := w3 0 (Nat.zero_le _)
    rw [pow_zero, pow_zero, mul_one] at h3
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε'0.le, hε', div_mul_eq_mul_div, div_le_iff₀ ha']
    gcongr; exact h3.trans (le_max_left _ _)
  · have h3 := (hdisc n le_rfl).2
    set x := ε' * ρ ^ n with hx
    have hx0 : 0 < x := by positivity
    have h4 : ‖J ((ε':ℂ) • (T ^ n) w)‖ ≤ ‖J (u n)‖ + ‖J (u n - (ε':ℂ) • (T ^ n) w)‖ := by
      have := norm_sub_le (J (u n)) (J (u n - (ε':ℂ) • (T ^ n) w))
      rwa [← map_sub, sub_sub_cancel] at this
    have h5 : κ * x ≤ ‖J ((ε':ℂ) • (T ^ n) w)‖ := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε'0.le]
      calc κ * x = ε' * (κ * ρ ^ n) := by rw [hx]; ring
        _ ≤ _ := by gcongr
    have h6 : ‖J (u n - (ε':ℂ) • (T ^ n) w)‖ ≤ κ / 2 * x := by
      calc _ ≤ ‖J‖ * (C4 * x ^ 2) := (J.le_opNorm _).trans (by gcongr)
        _ ≤ (‖J‖ + 1) * (C4 * (x * (κ / (2 * (‖J‖ + 1) * C4)))) := by
            rw [sq]; gcongr
            · linarith
            · exact n1.trans (min_le_right _ _)
        _ = _ := by field_simp
    calc κ * (δ0 / ρ) / 2 ≤ κ * x / 2 := by gcongr
      _ ≤ _ := by linarith
  · have h3 := Nat.floor_le hx0
    rw [← hn] at h3
    have h4 : Real.log (δ0 / ε') ≤ (1 + Real.log (max a 1)) * Real.log (1 / ε) := by
      have h5 : δ0 / ε' ≤ max a 1 * (1 / ε) := by
        rw [hε', div_div_eq_mul_div, mul_one_div]; gcongr; exact mul_le_of_le_one_left ha'.le hδ01
      have h6 := Real.log_le_log (by positivity) h5
      rw [Real.log_mul ha'.ne' (by positivity)] at h6
      have h7 := Real.log_nonneg (le_max_right a 1)
      nlinarith
    have h8 : (n:ℝ) ≤ (1 + Real.log (max a 1)) / Real.log ρ * Real.log (1 / ε) := by
      refine h3.trans ?_
      rw [div_mul_eq_mul_div]; gcongr
    calc ((n:ℝ) + 1) * τ ≤ ((1 + Real.log (max a 1)) / Real.log ρ * Real.log (1 / ε) + Real.log (1 / ε)) * τ := by gcongr
      _ = _ := by ring

end Par

end

end Tearing
