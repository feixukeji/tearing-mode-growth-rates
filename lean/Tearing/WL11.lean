import Tearing.WL10

/-! # Whole line, near the fastest wavenumber: the trial pair satisfies the abstract hypotheses -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

set_option maxHeartbeats 2000000 in
theorem US_bounds (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1) : ∃ K, 1 ≤ K ∧
    ∀ (P : Prof c C) (k δ l α : ℝ) (h : TQ P Ko Ki l0 l1 k δ l), Hd l = α / (P.D k * δ) → 0 ≤ α → α ≤ 2 →
      TB k δ (K * √δ) (US h α) ∧ (l * P.b * δ) ^ 2 * nk2 k (xsS h α) ≤ K * δ ∧ ‖wS P (US h α)‖ ^ 2 ≤ K * δ ^ 3 ∧ ‖Vs P (US h α)‖ ^ 2 ≤ K := by
  obtain ⟨K1, hK1, h1⟩ := nO_bounds hc hC Ko hKo
  obtain ⟨K2, hK2, h2⟩ := y1_bounds hc hC Ko hKo
  obtain ⟨K3, hK3, h3⟩ := zA_bounds hc hC Ki hKi
  obtain ⟨K4, hK4, h4⟩ := Dz_norm (l0 := l0) (l1 := l1) hc hC hKo hKi
  obtain ⟨J0, hJ0, w0⟩ := wintδ (p := 0) (n := 1) (by norm_num) (by norm_num)
  obtain ⟨J, hJ, iJ, lJ⟩ := exp_lin (a := 2 * c) (by positivity)
  have hC0 : 0 < C := by linarith
  have hl1 : 0 < l1 := hl0.trans_le hl01
  have hKi0 : 0 < Ki := by linarith
  have hR : 0 < Rk c C := by unfold Rk Kr; positivity
  set A := 2 * K1 + 2 + Ki * (1 + l1 ^ 2) + Ki with hA
  have hA0 : 0 < A := by positivity
  set Z := K3 + 2 * K2 + Rk c C with hZ
  have hZ0 : 0 < Z := by positivity
  set N := 2 * (Ki ^ 2 * J0 / c ^ 2 + K4 ^ 2) + K4 ^ 2 with hN
  have hN0 : 0 < N := by positivity
  refine ⟨1 + A + Z + √N + (l1 * C) ^ 2 * N + Ki ^ 2 * J0 + C ^ 2 * A ^ 2 * J, by
    have : 0 ≤ √N + (l1 * C) ^ 2 * N + Ki ^ 2 * J0 + C ^ 2 * A ^ 2 * J := by positivity
    linarith, fun P k δ l α h hH h0 h2' => ?_⟩
  set K := 1 + A + Z + √N + (l1 * C) ^ 2 * N + Ki ^ 2 * J0 + C ^ 2 * A ^ 2 * J with hK
  have p1 : 0 ≤ √N := Real.sqrt_nonneg _
  have p2 : 0 ≤ (l1 * C) ^ 2 * N := by positivity
  have p3 : 0 ≤ Ki ^ 2 * J0 := by positivity
  have p4 : 0 ≤ C ^ 2 * A ^ 2 * J := by positivity
  have hk := h.hk; have hk1 := h.hk1; have hδ := h.hδ; have hδ1 := h.hδ1; have hl := h.l_pos
  have hb := P.b_pos; have hbc := P.b_ge; have hbC := P.b_le; have hD := h.hO.D_pos
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have hss : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  obtain ⟨n1, n2, -⟩ := h1 P k hk hk1 h.hO
  obtain ⟨y1', -⟩ := h2 P k hk hk1 h.hO
  have z1 := h3 P δ l hδ hδ1 h.hI
  obtain ⟨d1, d2⟩ := h4 P k δ l α h h0 h2'
  have hHd : |Hd l| ≤ Ki * (1 + l1 ^ 2) := by
    have e : Hd l = wi l 0 - l ^ 2 * V1 l 0 := by rw [← gi_zero hl]; ring
    obtain ⟨a1, -, a3, -⟩ := h.hI.crude le_rfl
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg l)]
    have : l ^ 2 ≤ l1 ^ 2 := by have := h.hl1; gcongr
    calc _ ≤ Ki + l1 ^ 2 * Ki := by gcongr
      _ = _ := by ring
  have hflux : ∀ x, 0 ≤ x → |α / P.D k * P.er k x + gA δ l x| ≤ A * (x + δ) := fun x hx => by
    have e : α / P.D k * P.er k x + gA δ l x = α * nO P k x + α * (x * Ec x) + δ * Hd l * Ec x + δ * gi l (x / δ) * Ec x := by
      unfold nO gA; rw [hH]; field_simp; ring
    have b1 : |nO P k x| ≤ K1 * x := by
      rcases le_total x 1 with hx1 | hx1
      · refine (n1 x hx hx1).1.trans ?_; gcongr; nlinarith
      · refine (n2 x hx).trans ?_
        gcongr; exact (Real.exp_le_one_iff.2 (by have := mul_nonneg hk.le hx; linarith)).trans hx1
    have b2 := Ec_nonneg hx; have b3 := Ec_le_one hx
    have b4 := (h.hI.crude (X := x / δ) (by positivity)).2.2.2.2.2
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_three _ _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hx, abs_of_nonneg b2, abs_of_pos hδ]
    calc _ ≤ 2 * (K1 * x) + 2 * (x * 1) + δ * (Ki * (1 + l1 ^ 2)) * 1 + δ * Ki * 1 := by gcongr
      _ ≤ _ := by
          rw [hA]
          have : 0 ≤ (2 * K1 + 2) * δ := by positivity
          have : 0 ≤ (Ki * (1 + l1 ^ 2) + Ki) * x := by positivity
          linarith
  have hnk : nk2 k (xsS h α) ≤ N / δ := by
    obtain ⟨i0, e0⟩ := w0 δ hδ
    rw [zero_add, Real.rpow_one] at e0
    have hQ : ‖H1.toL2 (QB h)‖ ^ 2 ≤ Ki ^ 2 * J0 / c ^ 2 / δ := by
      rw [L2.norm_sq]
      refine (integral_mono_ae ((memLp_two_iff_integrable_sq_norm (L2.memLp _).aestronglyMeasurable).1 (L2.memLp _))
        (i0.const_mul (Ki ^ 2 / (c * δ) ^ 2)) ?_).trans ?_
      · filter_upwards [H1.ae_eq (QB h), ae_μp_pos] with x a hx
        have hx : 0 < x := hx
        rw [a, QB, H1.ofR_f hx.le, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hX : 0 ≤ x / δ := by positivity
        have b1 := h.hI.V1_le _ hX
        have b2 := (h.hI.crude hX).2.2.1
        have q1 : |V1 l (x / δ)| ≤ Ki / (1 + (x / δ) ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
        have b4 : Ec x ^ 2 ≤ 1 := pow_le_one₀ (Ec_nonneg hx.le) (Ec_le_one hx.le)
        unfold qA
        rw [div_pow, mul_pow, Real.rpow_zero, pow_one, ← sq_abs (V1 l (x / δ))]
        calc _ ≤ 1 * (Ki * (Ki / (1 + (x / δ) ^ 2))) / (δ * c) ^ 2 := by
              gcongr
              rw [sq]; gcongr
          _ = _ := by field_simp
      · rw [integral_const_mul]
        calc _ ≤ Ki ^ 2 / (c * δ) ^ 2 * (J0 * δ) := by gcongr
          _ = _ := by field_simp
    have hdx : ‖H1.d (xsS h α)‖ ≤ ‖H1.toL2 (QB h)‖ + K4 := by
      have e : H1.d (xsS h α) = H1.toL2 (QB h) + Dz h α := by
        rw [xsS, map_add, map_add, map_smul, map_smul, Dz]; abel
      rw [e]; exact (norm_add_le _ _).trans (by gcongr)
    unfold nk2
    have a1 : ‖H1.d (xsS h α)‖ ^ 2 ≤ 2 * (Ki ^ 2 * J0 / c ^ 2 / δ + K4 ^ 2) := by
      calc _ ≤ (‖H1.toL2 (QB h)‖ + K4) ^ 2 := by gcongr
        _ ≤ 2 * (‖H1.toL2 (QB h)‖ ^ 2 + K4 ^ 2) := by nlinarith [sq_nonneg (‖H1.toL2 (QB h)‖ - K4)]
        _ ≤ _ := by gcongr
    have a2 : k ^ 2 * ‖H1.toL2 (xsS h α)‖ ^ 2 ≤ K4 ^ 2 := by rw [← mul_pow]; gcongr
    have a3 : K4 ^ 2 ≤ K4 ^ 2 / δ := le_div_self (by positivity) hδ hδ1
    have a4 : N / δ = 2 * (Ki ^ 2 * J0 / c ^ 2 / δ + K4 ^ 2 / δ) + K4 ^ 2 / δ := by rw [hN]; ring
    rw [a4]; linarith
  refine ⟨⟨by positivity, fun x hx => ?_, fun x hx => ?_, ?_⟩, ?_, ?_, ?_⟩
  · have e : HS.p (US h α) = psS h α := rfl
    rw [e, psS_f h hx, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ A * (x + δ) := hflux x hx
      _ ≤ K * (x + δ) := by gcongr; linarith
      _ = K * (√δ * √δ) * (1 + x / δ) := by rw [hss]; field_simp; ring
      _ = _ := by ring
  · have e : HS.x (US h α) = xsS h α := rfl
    rw [e, xsS_f h hx, Complex.norm_real, Real.norm_eq_abs]
    have hz : |zA P δ l x + α * y1 P k x + (α - 1) * rR P x| ≤ Z := by
      rcases hx.eq_or_lt with h0' | hx0
      · rw [← h0', rR_zero]
        have e1 : zA P δ l 0 = 0 := by unfold zA; rw [zero_div, Vi_zero]; simp
        have e2 : y1 P k 0 = 0 := by unfold y1; rw [P.F0, div_zero]
        rw [e1, e2, mul_zero, add_zero, zero_add, abs_mul, abs_of_pos (one_div_pos.2 hb)]
        have : |α - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have h5 : 1 / P.b ≤ Rk c C := by
          calc _ ≤ 1 / c := by gcongr
            _ ≤ _ := by unfold Rk; gcongr; have : 0 < Kr c C := by unfold Kr; positivity
                        linarith
        calc _ ≤ 1 * Rk c C := by gcongr
          _ ≤ _ := by rw [hZ]; linarith
      · have e1 : Real.exp (-(1 / 2 * x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have e2 : Real.exp (-(k / 2 * x)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_pos hk hx0; linarith)
        have c1 : |zA P δ l x| ≤ K3 := (z1 x hx0).1.trans (mul_le_of_le_one_right (by linarith) e1)
        have c2 : |y1 P k x| ≤ K2 := (y1' x hx).2.trans (mul_le_of_le_one_right (by linarith) e2)
        have c3 : |rR P x| ≤ Rk c C := (rR_bd P hx0).1.trans (mul_le_of_le_one_right hR.le e1)
        have : |α - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h0]
        calc _ ≤ K3 + 2 * K2 + 1 * Rk c C := by gcongr
          _ = _ := by rw [hZ]; ring
    calc _ ≤ Z := hz
      _ ≤ K := by linarith
      _ = K * √δ / δ * √δ := by rw [mul_div_right_comm, mul_assoc, hss]; field_simp
      _ ≤ _ := by gcongr; have := Real.sqrt_nonneg x; linarith
  · have e : HS.x (US h α) = xsS h α := rfl
    rw [e]
    have : nk k (xsS h α) ≤ √N / √δ := by rw [nk, ← Real.sqrt_div hN0.le]; exact Real.sqrt_le_sqrt hnk
    calc _ ≤ δ * (√N / √δ) := by gcongr
      _ = √N * √δ := by nth_rewrite 1 [← hss]; field_simp
      _ ≤ _ := by gcongr; linarith
  · calc _ ≤ (l1 * C * δ) ^ 2 * (N / δ) := by
          have := h.hl1; have := nk2_nonneg k (xsS h α); gcongr
      _ = (l1 * C) ^ 2 * N * δ := by field_simp
      _ ≤ _ := by gcongr; linarith
  · obtain ⟨i0, e0⟩ := w0 δ hδ
    rw [zero_add, Real.rpow_one] at e0
    rw [L2.norm_sq]
    refine (integral_mono_ae ((memLp_two_iff_integrable_sq_norm (L2.memLp _).aestronglyMeasurable).1 (L2.memLp _))
      (i0.const_mul (Ki ^ 2 * δ ^ 2)) ?_).trans ?_
    · filter_upwards [wUS h hH, ae_μp_pos] with x a hx
      have hx : 0 < x := hx
      rw [a, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hX : 0 ≤ x / δ := by positivity
      have b1 := h.hI.w_le _ hX
      have b2 := (h.hI.crude hX).1
      have b0 := abs_nonneg (wi l (x / δ))
      have q1 : |wi l (x / δ)| ≤ Ki / (1 + (x / δ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have : 1 + (x / δ) ^ 2 ≤ (1 + (x / δ) ^ 2) ^ 2 := by nlinarith [sq_nonneg (x / δ)]
        nlinarith
      have b4 : Ec x ^ 2 ≤ 1 := pow_le_one₀ (Ec_nonneg hx.le) (Ec_le_one hx.le)
      rw [mul_pow, mul_pow, Real.rpow_zero, pow_one, ← sq_abs (wi l (x / δ))]
      calc _ ≤ δ ^ 2 * 1 * (Ki * (Ki / (1 + (x / δ) ^ 2))) := by
            gcongr
            rw [sq]; gcongr
        _ = _ := by ring
    · rw [integral_const_mul]
      calc _ ≤ Ki ^ 2 * δ ^ 2 * (J0 * δ) := by gcongr
        _ = Ki ^ 2 * J0 * δ ^ 3 := by ring
        _ ≤ _ := by gcongr; linarith
  · rw [L2.norm_sq]
    refine (integral_mono_ae ((memLp_two_iff_integrable_sq_norm (L2.memLp _).aestronglyMeasurable).1 (L2.memLp _))
      (iJ.const_mul (C ^ 2 * A ^ 2)) ?_).trans ?_
    · filter_upwards [mulL_ae P.bddV (H1.toL2 (psS h α)), H1.ae_eq (psS h α), ae_μp_pos] with x a b hx
      have hx : 0 < x := hx
      have e : Vs P (US h α) x = mulL P.V (H1.toL2 (psS h α)) x := rfl
      rw [e, a, b, psS_f h hx.le, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have q := hflux x hx.le
      calc _ ≤ ((C * Real.exp (-(c * x))) * (A * (x + 1))) ^ 2 := by
            gcongr
            · exact P.V_dec x hx.le
            · exact q.trans (by gcongr)
        _ = C ^ 2 * A ^ 2 * ((1 + x) ^ 2 * (Real.exp (-(c * x)) * Real.exp (-(c * x)))) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 4; ring
    · rw [integral_const_mul]
      calc _ ≤ C ^ 2 * A ^ 2 * J := by gcongr
        _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- lower bound of the kinetic energy -/
theorem US_low (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) : ∃ Kl d2, 0 < Kl ∧ 0 < d2 ∧
    ∀ (P : Prof c C) (k δ l α : ℝ) (h : TQ P Ko Ki l0 l1 k δ l), 0 ≤ α → α ≤ 2 → δ ≤ d2 →
      δ / Kl ≤ (l * P.b * δ) ^ 2 * nk2 k (xsS h α) := by
  obtain ⟨K5, hK5, h5⟩ := y1_bounds hc hC Ko hKo
  have hC0 : 0 < C := by linarith
  have hKi0 : 0 < Ki := by linarith
  have hKr : 0 < Kr c C := by unfold Kr; positivity
  set Kl := 512 * C ^ 2 * Ki / (l0 * c) ^ 2 with hKl
  set M := 2 * K5 + (Kr c C + 1) / c with hM
  have hM0 : 0 < M := by positivity
  refine ⟨Kl, min (1 / (8 * Ki * (Kr c C + 1))) (1 / (16 * Ki * M * C)), by positivity, lt_min (by positivity) (by positivity),
    fun P k δ l α h h0 h2' s2 => ?_⟩
  have hδ := h.hδ; have hδ1 := h.hδ1; have hl := h.l_pos; have hb := P.b_pos; have hbc := P.b_ge; have hbC := P.b_le
  have hk := h.hk; have hk1 := h.hk1
  have s3 := s2.trans (min_le_left _ _)
  have s4 := s2.trans (min_le_right _ _)
  set x0 := 2 * Ki * δ with hx0
  have hx00 : 0 < x0 := by positivity
  have hx0K : x0 * (Kr c C + 1) ≤ 1 / 4 := by
    calc _ ≤ 2 * Ki * (1 / (8 * Ki * (Kr c C + 1))) * (Kr c C + 1) := by rw [hx0]; gcongr
      _ = _ := by field_simp; norm_num
  have hx01 : x0 ≤ 1 / 4 := by nlinarith
  have b1 : 1 / 2 ≤ Vi l (x0 / δ) := by
    have e : x0 / δ = 2 * Ki := by rw [hx0]; field_simp
    rw [e]
    have := h.hI.Vs_le (2 * Ki) (by positivity)
    have a1 : |Vi l (2 * Ki) - 1| ≤ 1 / 2 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    linarith [(abs_le.1 a1).1]
  have r0 := P.rho_sub x0 hx00.le
  have b2 : 3 / 4 ≤ P.rho x0 := by
    have := (abs_le.1 r0.2).1
    nlinarith
  have hexp : 1 - x0 ≤ Real.exp (-x0) := by have := Real.add_one_le_exp (-x0); linarith
  have b3 : 3 / 4 ≤ Ec x0 := by unfold Ec; nlinarith
  have b3' : |Ec x0 - 1| ≤ x0 := by
    have h1 := Ec_le_one hx00.le
    have h2 : 1 - x0 ≤ Ec x0 := by unfold Ec; nlinarith
    rw [abs_le]; constructor <;> linarith
  have b4 : 1 / (4 * C) ≤ zA P δ l x0 := by
    unfold zA
    calc 1 / (4 * C) ≤ (3 / 4 * (3 / 4) * (1 / 2)) / C := by
          rw [div_le_div_iff₀ (by positivity) hC0]; nlinarith
      _ ≤ _ := by gcongr
  have b5 : |α * y1 P k x0 + (α - 1) * (rR P x0 - rR P 0)| ≤ 1 / (8 * C) := by
    have c1 := ((h5 P k hk hk1 h.hO).1 x0 hx00.le).1
    have c2 : |rR P x0 - rR P 0| ≤ (Kr c C + 1) / c * x0 := by
      have e : rR P x0 - rR P 0 = ((P.rho x0 - 1) * Ec x0 + (Ec x0 - 1)) / P.b := by rw [rR_zero]; unfold rR; ring
      rw [e, abs_div, abs_of_pos hb]
      have : |(P.rho x0 - 1) * Ec x0 + (Ec x0 - 1)| ≤ (Kr c C + 1) * x0 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (Ec_nonneg hx00.le)]
        calc _ ≤ Kr c C * x0 * 1 + x0 := by gcongr; exacts [r0.2, Ec_le_one hx00.le]
          _ = _ := by ring
      calc _ ≤ (Kr c C + 1) * x0 / c := by gcongr
        _ = _ := by ring
    have hα : |α - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0]
    calc _ ≤ 2 * (K5 * x0) + 1 * ((Kr c C + 1) / c * x0) := by gcongr
      _ = M * (2 * Ki * δ) := by rw [hM, hx0]; ring
      _ ≤ M * (2 * Ki * (1 / (16 * Ki * M * C))) := by gcongr
      _ = _ := by field_simp; norm_num
  have b6 : 1 / (8 * C) ≤ ‖H1.f (xsS h α) x0 - H1.f (xsS h α) 0‖ := by
    have e1 : zA P δ l 0 = 0 := by unfold zA; rw [zero_div, Vi_zero]; simp
    have e2 : y1 P k 0 = 0 := by unfold y1; rw [P.F0, div_zero]
    have e : H1.f (xsS h α) x0 - H1.f (xsS h α) 0 = ((zA P δ l x0 + (α * y1 P k x0 + (α - 1) * (rR P x0 - rR P 0)) : ℝ) : ℂ) := by
      rw [xsS_f h hx00.le, xsS_f h le_rfl, e1, e2, ← Complex.ofReal_sub]; congr 1; ring
    rw [e, Complex.norm_real]
    refine le_trans ?_ (le_abs_self _)
    have := (abs_le.1 b5).1
    have a : 1 / (4 * C) = 1 / (8 * C) + 1 / (8 * C) := by field_simp; norm_num
    linarith
  have b7 := (H1.f_sub_zero_le (xsS h α) hx00.le).trans (mul_le_mul_of_nonneg_left (d_le_nk k (xsS h α)) (Real.sqrt_nonneg _))
  have b8 : (1 / (8 * C)) ^ 2 ≤ x0 * nk2 k (xsS h α) := by
    have := pow_le_pow_left₀ (by positivity) (b6.trans b7) 2
    rw [mul_pow, Real.sq_sqrt hx00.le] at this
    rwa [← nk_sq]
  have b9 : 1 / (128 * C ^ 2 * Ki * δ) ≤ nk2 k (xsS h α) := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 / (8 * C)) ^ 2 = 1 / (64 * C ^ 2) := by field_simp; norm_num
    rw [this, div_le_iff₀ (by positivity)] at b8
    calc (1:ℝ) ≤ x0 * nk2 k (xsS h α) * (64 * C ^ 2) := b8
      _ = _ := by rw [hx0]; ring
  calc δ / Kl = 1 / 4 * ((l0 * c * δ) ^ 2 * (1 / (128 * C ^ 2 * Ki * δ))) := by rw [hKl]; field_simp; norm_num
    _ ≤ 1 * ((l0 * c * δ) ^ 2 * (1 / (128 * C ^ 2 * Ki * δ))) := by gcongr; norm_num
    _ ≤ _ := by rw [one_mul]; have := h.hl; gcongr

end

end Tearing
