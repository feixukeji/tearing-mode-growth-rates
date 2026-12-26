import Tearing.WL15

/-! # Whole line, constant-flux regime: conclusion for the abstract trial data -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem wUa_norm : ∃ K, 0 < K ∧ ∀ {c C : ℝ} (P : Prof c C) (kb k E σ κ a : ℝ) (h : CFP P kb k E σ κ a), ‖wL P (Ua P h)‖ ^ 2 ≤ K * a ^ (-(1/2):ℝ) := by
  obtain ⟨K3, hK3, h3⟩ := qe_six
  have hKL := KL_pos
  refine ⟨K3 * (2 * KL), by positivity, fun P kb k E σ κ a h => ?_⟩
  have ha0 := h.a0
  have hna : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have := h3 a E (sec_real ha0) h.E0.le (by rw [hna]; exact h.Ea) (fun x => ((‖wL P (Ua P h) x‖ ^ 2 : ℝ) : ℂ)) (2 * KL) 0 0 0 0 0
    (by positivity) le_rfl le_rfl le_rfl le_rfl le_rfl (by
      filter_upwards [wUa_le h, ae_μp_pos] with x hx hx0
      have q := qe_le_const ha0 h.E0.le h.Ea hx0
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have h0 := norm_nonneg (wL P (Ua P h) x)
      calc _ = ‖wL P (Ua P h) x‖ * ‖wL P (Ua P h) x‖ := sq _
        _ ≤ (2 * KL) * ((1 + E * x) * ‖qb a x‖) := mul_le_mul (hx.trans q) hx h0 (by positivity)
        _ = _ := by ring)
  rw [hna, integral_complex_ofReal, Complex.norm_real, ← L2.norm_sq, Real.norm_of_nonneg (sq_nonneg _)] at this
  refine this.trans (le_of_eq (by ring))

/-- the trial pair on the line -/
theorem exU2 {P1 P2 : Prof c C} {kb k E σ κ a : ℝ} (h1 : CFP P1 kb k E σ κ a) (h2 : CFP P2 kb k E σ κ a) :
    ∃ U : HR, HR.P U = HS.of (Ua P1 h1) ∧ HR.M U = HS.of (Ua P2 h2) := by
  refine HR.glue _ _ ?_ ?_
  · exact (P1.outer h1.hk).e0.trans (P2.outer h2.hk).e0.symm
  · have e1 : H1.f (HS.x (HS.of (Ua P1 h1))) 0 = 0 := HH.x_mem (Ua P1 h1)
    have e2 : H1.f (HS.x (HS.of (Ua P2 h2))) 0 = 0 := HH.x_mem (Ua P2 h2)
    rw [e1, e2, neg_zero]

set_option maxHeartbeats 1000000 in
theorem trial2 (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {M0 M1 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) : ∃ K, 1 ≤ K ∧ ∀ ε > 0, ∃ ω > 0,
    ∀ (P1 P2 : Prof c C) (k E σ κ a : ℝ) (m1 m2 ρ1 ρ2 : ℝ → ℝ) (h1 : CFP P1 kb k E σ κ a) (h2 : CFP P2 kb k E σ κ a), P1.b = P2.b →
      WW σ m1 ρ1 → WW σ m2 ρ2 →
      (∀ x > 0, |m1 x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) → (∀ x > 0, |m2 x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) →
      (∀ x > 0, m1 x ≤ σ * ρ1 x + M1) → (∀ x > 0, m2 x ≤ σ * ρ2 x + M1) → omR E σ a ≤ ω →
      ∃ U : HR, HR.P U = HS.of (Ua P1 h1) ∧ HR.M U = HS.of (Ua P2 h2) ∧
        |ELv P1 P2 k m1 m2 κ U + (P1.D k + P2.D k) - 2 * C0 * (σ * a ^ (-(1/2):ℝ))| ≤ ε * (σ * a ^ (-(1/2):ℝ)) ∧
        (-(ε * (σ * a ^ (-(1/2):ℝ))) ≤ ELv P1 P2 k m1 m2 κ U → TrD P1 P2 k σ κ m1 m2 ρ1 ρ2 ε K (σ * a ^ (-(1/2):ℝ)) U) := by
  obtain ⟨K1, hK1, r1⟩ := res2_side hc hC kb hkb hM0
  obtain ⟨K2, hK2, r2⟩ := cf_value hc hC kb hkb hM0
  obtain ⟨K5, hK5, r5⟩ := wUa_norm
  have hC00 := C0_pos
  refine ⟨1 + 1 / C0, by have : 0 < 1 / C0 := by positivity
                         linarith, fun ε hε => ?_⟩
  set Q := K2 + M1 * K5 with hQ
  have hQ0 : 0 < Q := by positivity
  set ω := min (min (1 / 8 / (M0 + 1)) (min (ε / (2 * K2)) (C0 / (2 * Q)))) (min 1 (min ((ε / (4 * K1)) ^ 2) (1 / (4 * (M0 + 1))))) with hω
  have hω0 : 0 < ω := lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity))) (lt_min one_pos (lt_min (by positivity) (by positivity)))
  refine ⟨ω, hω0, fun P1 P2 k E σ κ a m1 m2 ρ1 ρ2 h1 h2 hb w1 w2 hs1 hs2 hr1 hr2 hom => ?_⟩
  have o1 : ω ≤ 1 / 8 / (M0 + 1) := (min_le_left _ _).trans (min_le_left _ _)
  have o2 : ω ≤ ε / (2 * K2) := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have o3 : ω ≤ C0 / (2 * Q) := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have o4 : ω ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have o5 : ω ≤ (ε / (4 * K1)) ^ 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have o6 : ω ≤ 1 / (4 * (M0 + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hk := h1.hk; have ha0 := h1.a0; have ha1 := h1.a1; have hσ0 : 0 < σ := one_pos.trans_le h1.hσ
  have hE0 := h1.E0; have hκ0 := h1.hκ
  set G := σ * a ^ (-(1/2):ℝ) with hG
  have hG0 : 0 < G := by positivity
  set om := omR E σ a with homd
  have m0 : 0 ≤ om := by rw [homd]; unfold omR; positivity
  have p1 : 0 ≤ E * a ^ (-(1/2):ℝ) := by positivity
  have p2 : 0 ≤ σ * a⁻¹ := by positivity
  have p3 : 0 ≤ a ^ (-(1/4):ℝ) := by positivity
  have p4 : 0 ≤ σ⁻¹ := by positivity
  have homE : om = E * a ^ (-(1/2):ℝ) + σ * a⁻¹ + a ^ (-(1/4):ℝ) + σ⁻¹ := rfl
  have c1 : 4 * M0 ≤ σ := by
    have : σ⁻¹ ≤ 1 / (4 * (M0 + 1)) := by linarith
    rw [inv_eq_one_div, div_le_div_iff₀ hσ0 (by positivity)] at this; linarith
  have c2 : M0 * a ^ (-(1/4):ℝ) ≤ 1 / 8 := by
    calc _ ≤ (M0 + 1) * (1 / 8 / (M0 + 1)) := by gcongr <;> linarith
      _ = _ := by field_simp
  have c3 : σ ≤ a := by
    have : σ * a⁻¹ ≤ 1 := by linarith
    rwa [← div_eq_mul_inv, div_le_one ha0] at this
  obtain ⟨U, e1, e2⟩ := exU2 h1 h2
  have v1 := r2 P1 k E σ κ a h1 m1 w1.bm hs1
  have v2 := r2 P2 k E σ κ a h2 m2 w2.bm hs2
  have hx1 : ∀ P : Prof c C, ∀ h : CFP P kb k E σ κ a, HS.x (HS.of (Ua P h)) = HH.x (Ua P h) := fun P h => rfl
  have hp1 : ∀ P : Prof c C, ∀ h : CFP P kb k E σ κ a, HS.p (HS.of (Ua P h)) = P.e k := fun P h => rfl
  have hEv : ELv P1 P2 k m1 m2 κ U = (-P1.D k + (wq m1 (wL P1 (Ua P1 h1)) + κ * nk2 k (HH.x (Ua P1 h1)))) +
      (-P2.D k + (wq m2 (wL P2 (Ua P2 h2)) + κ * nk2 k (HH.x (Ua P2 h2)))) := by
    unfold ELv ESv; rw [e1, e2, hx1, hx1, hp1, hp1, Qr_e P1 hk, Qr_e P2 hk, wS_of, wS_of]; ring
  have hval : |ELv P1 P2 k m1 m2 κ U + (P1.D k + P2.D k) - 2 * C0 * G| ≤ ε * G := by
    have : K2 * G * om ≤ ε / 2 * G := by
      calc _ ≤ K2 * G * (ε / (2 * K2)) := by gcongr; exact hom.trans o2
        _ = _ := by field_simp
    rw [hEv, abs_le]
    have := abs_le.1 v1; have := abs_le.1 v2
    constructor <;> linarith
  refine ⟨U, e1, e2, hval, fun hlow => ⟨hk, hσ0, hκ0, hG0, by have : 0 < 1 / C0 := by positivity
                                                              linarith, hε.le, w1, w2, ?_, hlow, ?_, fun Y hY => ?_⟩⟩
  · rw [HR.p0_P, e1]
    change H1.f (P1.e k) 0 ≠ 0
    rw [(P1.outer hk).e0]; exact one_ne_zero
  · -- lower bound of the dissipation
    have key : ∀ (P : Prof c C) (h : CFP P kb k E σ κ a) (m ρ : ℝ → ℝ), WW σ m ρ → (∀ x > 0, m x ≤ σ * ρ x + M1) →
        |wq m (wL P (Ua P h)) + κ * nk2 k (HH.x (Ua P h)) - G * C0| ≤ K2 * G * om →
        G * C0 / 2 ≤ σ * wq ρ (wL P (Ua P h)) + κ * nk2 k (HH.x (Ua P h)) := fun P h m ρ w hr hv => by
      have g1 : wq m (wL P (Ua P h)) ≤ σ * wq ρ (wL P (Ua P h)) + M1 * ‖wL P (Ua P h)‖ ^ 2 := by
        rw [L2.norm_sq]; unfold wq
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((wq_int w.bρ _).const_mul _)
          (((memLp_two_iff_integrable_sq_norm (L2.memLp _).aestronglyMeasurable).1 (L2.memLp (wL P (Ua P h)))).const_mul _)]
        refine integral_mono_ae (wq_int w.bm _) (((wq_int w.bρ _).const_mul _).add
          (((memLp_two_iff_integrable_sq_norm (L2.memLp _).aestronglyMeasurable).1 (L2.memLp (wL P (Ua P h)))).const_mul _)) ?_
        filter_upwards [ae_μp_pos] with x hx
        have := mul_le_mul_of_nonneg_right (hr x hx) (sq_nonneg ‖wL P (Ua P h) x‖)
        change m x * ‖wL P (Ua P h) x‖ ^ 2 ≤ σ * (ρ x * ‖wL P (Ua P h) x‖ ^ 2) + M1 * ‖wL P (Ua P h) x‖ ^ 2
        linarith
      have g2 := r5 P kb k E σ κ a h
      have g3 : a ^ (-(1/2):ℝ) = G * σ⁻¹ := by rw [hG]; field_simp
      have g4 : M1 * ‖wL P (Ua P h)‖ ^ 2 ≤ M1 * K5 * G * om := by
        calc _ ≤ M1 * (K5 * a ^ (-(1/2):ℝ)) := by gcongr
          _ = M1 * K5 * G * σ⁻¹ := by rw [g3]; ring
          _ ≤ _ := by gcongr; linarith
      have g5 : Q * G * om ≤ G * C0 / 2 := by
        calc _ ≤ Q * G * (C0 / (2 * Q)) := by gcongr; exact hom.trans o3
          _ = _ := by field_simp
      have g6 : Q * G * om = K2 * G * om + M1 * K5 * G * om := by rw [hQ]; ring
      have := (abs_le.1 hv).1
      linarith
    have k1 := key P1 h1 m1 ρ1 w1 hr1 v1
    have k2 := key P2 h2 m2 ρ2 w2 hr2 v2
    unfold SL NtL
    rw [e1, e2, wS_of, wS_of, hx1, hx1]
    have : G / (1 + 1 / C0) ≤ G * C0 := by
      rw [div_le_iff₀ (by positivity)]
      have : G * C0 * (1 + 1 / C0) = G * C0 + G := by field_simp
      rw [this]; linarith [mul_pos hG0 hC00]
    linarith
  · obtain ⟨y0, y1, y2⟩ := side_le (P1 := P1) (P2 := P2) (k := k) hκ0.le (w1.m0 hσ0.le) (w2.m0 hσ0.le) hY
    set N := √(ELv P1 P2 k m1 m2 κ Y) with hN
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hY2 : H1.f (HS.p (HR.M Y)) 0 = 0 := by rw [← HR.p0_M]; exact hY
    have t1 := r1 P1 k E σ κ a N h1 m1 w1.bm (w1.m0 hσ0.le) hs1 c1 c2 c3 (HR.P Y) hY hN0 y1
    have t2 := r1 P2 k E σ κ a N h2 m2 w2.bm (w2.m0 hσ0.le) hs2 c1 c2 c3 (HR.M Y) hY2 hN0 y2
    have e : ⟪Y, EmL P1 P2 k m1 m2 κ U⟫ = (⟪HR.P Y, EmS P1 k m1 κ (HS.of (Ua P1 h1))⟫ - conj (H1.f (HS.x (HR.P Y)) 0) * Rcm P1.b σ κ a) +
        (⟪HR.M Y, EmS P2 k m2 κ (HS.of (Ua P2 h2))⟫ - conj (H1.f (HS.x (HR.M Y)) 0) * Rcm P2.b σ κ a) := by
      rw [inner_EmL, e1, e2, HR.tr_x Y, hb, map_neg]; ring
    rw [e]
    have hr : rhoR E σ a ≤ ε / (2 * K1) * √G := by
      apply le_of_sq_le_sq _ (by positivity)
      refine (rhoR_sq hE0 h1.hσ ha1 h1.Ea).trans ?_
      rw [mul_pow, Real.sq_sqrt hG0.le]
      calc _ ≤ 4 * G * (ε / (4 * K1)) ^ 2 := by gcongr; exact hom.trans o5
        _ = _ := by ring
    calc _ ≤ K1 * rhoR E σ a * N + K1 * rhoR E σ a * N := (norm_add_le _ _).trans (add_le_add t1 t2)
      _ = 2 * K1 * N * rhoR E σ a := by ring
      _ ≤ 2 * K1 * N * (ε / (2 * K1) * √G) := by gcongr
      _ = _ := by field_simp

set_option maxHeartbeats 1000000 in
theorem trial2C (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {g g0 : ℝ} (hg : 0 < g) (hg0 : 0 < g0) : ∃ K, 1 ≤ K ∧ ∀ ε > 0, ε ≤ 1 → ∃ ω > 0,
    ∀ (P1 P2 : Prof c C) (k E σ κ a : ℝ) (_ : CFP P1 kb k E σ κ a) (_ : CFP P2 kb k E σ κ a), P1.b = P2.b →
      omR E σ a ≤ ω → 1 / (σ * k) ≤ ω → E ≤ g * (σ * a ^ (-(1/2):ℝ)) → g0 ≤ σ * a ^ (-(1/2):ℝ) →
      ∃ U : HR, |E1 P1 P2 k σ κ U + (P1.D k + P2.D k) - 2 * C0 * (σ * a ^ (-(1/2):ℝ))| ≤ ε * (σ * a ^ (-(1/2):ℝ)) ∧
        S1 P1 P2 k σ κ U ≤ K * (σ * a ^ (-(1/2):ℝ)) ∧
        (-(ε * (σ * a ^ (-(1/2):ℝ))) ≤ E1 P1 P2 k σ κ U → TrC P1 P2 k σ κ ε K (σ * a ^ (-(1/2):ℝ)) U) := by
  obtain ⟨K, hK, h⟩ := trial2 hc hC kb hkb (le_refl (0:ℝ)) (le_refl (0:ℝ))
  obtain ⟨Kv, hKv, hv⟩ := V_bounds hc hC kb hkb
  have hC00 := C0_pos
  refine ⟨K + (2 * C0 + 1), by linarith, fun ε hε hε1 => ?_⟩
  obtain ⟨ω1, hω1, h⟩ := h ε hε
  refine ⟨min ω1 (min (ε ^ 2 * g0 / (2 * Kv ^ 2 * g)) (ε ^ 2 / (2 * Kv ^ 2))), lt_min hω1 (lt_min (by positivity) (by positivity)),
    fun P1 P2 k E σ κ a h1 h2 hb hom hks hEG hG0' => ?_⟩
  have hk := h1.hk; have ha0 := h1.a0; have ha1 := h1.a1; have hσ0 : 0 < σ := one_pos.trans_le h1.hσ
  have hE0 := h1.E0; have hκ0 := h1.hκ
  set G := σ * a ^ (-(1/2):ℝ) with hG
  have hG0 : 0 < G := by positivity
  have w := WW_one hσ0.le
  have hms : ∀ x > (0:ℝ), |σ - σ| ≤ 0 * (1 + σ * x ^ (3/4:ℝ)) := fun x _ => by simp
  have hr : ∀ x > (0:ℝ), σ ≤ σ * 1 + 0 := fun x _ => by simp
  obtain ⟨U, e1, e2, hval, hT⟩ := h P1 P2 k E σ κ a _ _ _ _ h1 h2 hb w w hms hms hr hr (hom.trans (min_le_left _ _))
  have hval2 : |E1 P1 P2 k σ κ U + (P1.D k + P2.D k) - 2 * C0 * G| ≤ ε * G := hval
  have hω2 : omR E σ a ≤ ε ^ 2 * g0 / (2 * Kv ^ 2 * g) := hom.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hω3 : 1 / (σ * k) ≤ ε ^ 2 / (2 * Kv ^ 2) := hks.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨U, hval2, ?_, fun hlow => ?_⟩
  · have hS : E1 P1 P2 k σ κ U = QtL P1 P2 k U + S1 P1 P2 k σ κ U := by rw [E1, ELv_const, S1, SL_one]; ring
    have hQ : QtL P1 P2 k U = -P1.D k - P2.D k := by
      unfold QtL; rw [e1, e2]
      change Qr P1 k (P1.e k) + Qr P2 k (P2.e k) = _
      rw [Qr_e P1 hk, Qr_e P2 hk]; ring
    have h3 := (abs_le.1 hval).2
    have h4 : ε * G ≤ 1 * G := by gcongr
    change E1 P1 P2 k σ κ U + (P1.D k + P2.D k) - 2 * C0 * G ≤ _ at h3
    rw [hS, hQ] at h3
    have : 0 ≤ K * G := by positivity
    linarith
  · have t := hT hlow
    have T : TrD P1 P2 k σ κ (fun _ => σ) (fun _ => σ) (fun _ => 1) (fun _ => 1) ε (K + (2 * C0 + 1)) G U :=
      ⟨t.hk, t.hσ, t.hκ, t.hE0, by linarith, t.hε, t.w1, t.w2, t.p, t.low, le_trans (by gcongr; linarith) t.S, t.res⟩
    refine ⟨T, ?_, fun Y hY => ?_⟩
    · have key : ∀ (P : Prof c C), CFP P kb k E σ κ a → ‖mulL P.V (H1.toL2 (P.e k))‖ ^ 2 ≤ ε ^ 2 / 2 * (σ * G) := fun P h => by
        have a1 := (hv P k hk h.hkb).1 E h.hE
        have a2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
        have a3 : E * a ^ (-(1/2):ℝ) ≤ ε ^ 2 * g0 / (2 * Kv ^ 2 * g) := by
          refine le_trans ?_ hω2; unfold omR
          have : 0 ≤ σ * a⁻¹ + a ^ (-(1/4):ℝ) + σ⁻¹ := by positivity
          linarith
        have a4 : E * G ≤ ε ^ 2 * g0 / (2 * Kv ^ 2 * g) * σ := by
          calc _ = (E * a ^ (-(1/2):ℝ)) * σ := by rw [hG]; ring
            _ ≤ _ := by gcongr
        have a5 : E * g0 ≤ ε ^ 2 * g0 / (2 * Kv ^ 2 * g) * σ := le_trans (by gcongr) a4
        have a6 : E ≤ ε ^ 2 / (2 * Kv ^ 2 * g) * σ := by
          have : ε ^ 2 * g0 / (2 * Kv ^ 2 * g) * σ = ε ^ 2 / (2 * Kv ^ 2 * g) * σ * g0 := by ring
          rw [this] at a5; exact le_of_mul_le_mul_right a5 hg0
        calc _ ≤ (Kv * E) ^ 2 := a2
          _ = Kv ^ 2 * (E * E) := by ring
          _ ≤ Kv ^ 2 * ((ε ^ 2 / (2 * Kv ^ 2 * g) * σ) * (g * G)) := by gcongr
          _ = _ := by field_simp
      unfold VtL; rw [e1, e2]
      have k1 := key P1 h1; have k2 := key P2 h2
      change ‖mulL P1.V (H1.toL2 (P1.e k))‖ ^ 2 + ‖mulL P2.V (H1.toL2 (P2.e k))‖ ^ 2 ≤ _
      linarith
    · obtain ⟨y0, y1, y2⟩ := side_le (P1 := P1) (P2 := P2) (k := k) hκ0.le (w.m0 hσ0.le) (w.m0 hσ0.le) hY
      rw [Real.sq_sqrt y0] at y1 y2
      set EY := ELv P1 P2 k (fun _ => σ) (fun _ => σ) κ Y with hEY
      have hY2 : H1.f (HS.p (HR.M Y)) 0 = 0 := by rw [← HR.p0_M]; exact hY
      have key : ∀ (P : Prof c C) (W : HS), H1.f (HS.p W) 0 = 0 → Qr P k (HS.p W) + wq (fun _ => σ) (wS P W) + κ * nk2 k (HS.x W) ≤ EY →
          ‖Vs P W‖ ^ 2 ≤ ε ^ 2 / 2 * (σ * EY) := fun P W hW hQ => by
        have a1 := (hv P k hk h1.hkb).2 ⟨HS.p W, hW⟩
        have q0 := Qr_nonneg0 P k (HS.p W) hW
        have a3 := wq_nonneg (w.m0 hσ0.le) (wS P W)
        have a5 := mul_nonneg hκ0.le (nk2_nonneg k (HS.x W))
        have a6 := pow_le_pow_left₀ (norm_nonneg _) a1 2
        rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hk.le, Real.sq_sqrt q0] at a6
        calc _ ≤ Kv ^ 2 * k⁻¹ * Qr P k (HS.p W) := a6
          _ ≤ Kv ^ 2 * k⁻¹ * EY := by gcongr; linarith
          _ = Kv ^ 2 * (1 / (σ * k)) * (σ * EY) := by field_simp
          _ ≤ Kv ^ 2 * (ε ^ 2 / (2 * Kv ^ 2)) * (σ * EY) := by gcongr
          _ = _ := by field_simp
      have c1' := key P1 _ hY y1
      have c2' := key P2 _ hY2 y2
      unfold VtL
      refine (add_le_add c1' c2').trans (le_of_eq ?_)
      change _ = ε ^ 2 * (σ * EY)
      ring

end

end Tearing
