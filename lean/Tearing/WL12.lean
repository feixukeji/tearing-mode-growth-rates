import Tearing.WL11

/-! # Whole line, near the fastest wavenumber: conclusion for the abstract trial data -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem wi0_pos {l Ki : ℝ} (hl : 0 < l) (hI : IB Ki l) (hH : 0 < Hd l) : 0 < wi l 0 := by
  have h := (inner_self hl hI).2
  have : 0 ≤ ∫ X in Ioi (0:ℝ), (hi' l X ^ 2 + l * wi l X ^ 2 + l ^ 2 * V1 l X ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => by positivity
  linarith

/-- the energy of `Y` on `{ψ(0)=0}` controls each side -/
theorem side_le {P1 P2 : Prof c C} {k κ : ℝ} {m1 m2 : ℝ → ℝ} (hκ : 0 ≤ κ) (h1 : ∀ x > 0, 0 ≤ m1 x) (h2 : ∀ x > 0, 0 ≤ m2 x) {Y : HR} (hY : HR.p0 Y = 0) :
    0 ≤ ELv P1 P2 k m1 m2 κ Y ∧
    Qr P1 k (HS.p (HR.P Y)) + wq m1 (wS P1 (HR.P Y)) + κ * nk2 k (HS.x (HR.P Y)) ≤ √(ELv P1 P2 k m1 m2 κ Y) ^ 2 ∧
    Qr P2 k (HS.p (HR.M Y)) + wq m2 (wS P2 (HR.M Y)) + κ * nk2 k (HS.x (HR.M Y)) ≤ √(ELv P1 P2 k m1 m2 κ Y) ^ 2 := by
  have a1 := Qr_nonneg0 P1 k (HS.p (HR.P Y)) hY
  have a2 := Qr_nonneg0 P2 k (HS.p (HR.M Y)) (by rw [← HR.p0_M]; exact hY)
  have a3 := wq_nonneg h1 (wS P1 (HR.P Y))
  have a4 := wq_nonneg h2 (wS P2 (HR.M Y))
  have a5 := mul_nonneg hκ (nk2_nonneg k (HS.x (HR.P Y)))
  have a6 := mul_nonneg hκ (nk2_nonneg k (HS.x (HR.M Y)))
  have e : ELv P1 P2 k m1 m2 κ Y = (Qr P1 k (HS.p (HR.P Y)) + wq m1 (wS P1 (HR.P Y)) + κ * nk2 k (HS.x (HR.P Y))) +
    (Qr P2 k (HS.p (HR.M Y)) + wq m2 (wS P2 (HR.M Y)) + κ * nk2 k (HS.x (HR.M Y))) := rfl
  have h0 : 0 ≤ ELv P1 P2 k m1 m2 κ Y := by rw [e]; linarith
  rw [Real.sq_sqrt h0, e]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem trial1 (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 M0 c1 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hM0 : 0 ≤ M0) (hc1 : 0 < c1) : ∃ K, 1 ≤ K ∧ ∀ ε > 0, ∃ d1 > 0,
    ∀ (P1 P2 : Prof c C) (k δ l σ κ α1 α2 : ℝ) (m1 m2 ρ1 ρ2 : ℝ → ℝ), TQ P1 Ko Ki l0 l1 k δ l → TQ P2 Ko Ki l0 l1 k δ l →
      P1.b = P2.b → α1 + α2 = 2 → 0 < α1 → 0 < α2 → Hd l = α1 / (P1.D k * δ) → Hd l = α2 / (P2.D k * δ) →
      σ = l / δ ^ 2 → κ = (l * P1.b * δ) ^ 2 → WW σ m1 ρ1 → WW σ m2 ρ2 →
      (∀ x > 0, |m1 x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) → (∀ x > 0, |m2 x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) →
      c1 * δ ≤ k → δ ≤ d1 → ∃ U0 : HR, TrD P1 P2 k σ κ m1 m2 ρ1 ρ2 ε K δ U0 ∧ |ELv P1 P2 k m1 m2 κ U0| ≤ ε * δ ∧
        WtL P1 P2 U0 ≤ K * δ ^ 3 ∧ κ * NtL k U0 ≤ K * δ ∧ VtL P1 P2 U0 ≤ K := by
  obtain ⟨KR, hKR, hR⟩ := Rz_bound hc hC hKo hKi hl0 hl01 hM0
  obtain ⟨KU, hKU, hU⟩ := US_bounds hc hC hKo hKi hl0 hl01
  obtain ⟨Kl, d2, hKl, hd2, hL⟩ := US_low (l1 := l1) hc hC hKo hKi hl0
  obtain ⟨Kt, d3, hKt, hd3, hd31, hT⟩ := test_side hc hC hl0 hM0 hc1
  refine ⟨2 * KU + Kl, by linarith, fun ε hε => ?_⟩
  set A := 2 * KR * (Kt + KU) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨min (min d2 d3) ((ε / A) ^ 4), lt_min (lt_min hd2 hd3) (by positivity), fun P1 P2 k δ l σ κ α1 α2 m1 m2 ρ1 ρ2 h1 h2 hb hα hα1 hα2 hH1 hH2 hσ hκ w1 w2 hs1 hs2 hck hδ1 => ?_⟩
  have hδ := h1.hδ; have hl := h1.l_pos; have hb1 := P1.b_pos
  have hD1 := h1.hO.D_pos; have hD2 := h2.hO.D_pos
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have s2 : δ ≤ d2 := hδ1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s3 : δ ≤ d3 := hδ1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hA1 : A * δ ^ (1/4:ℝ) ≤ ε := by
    have : δ ^ (1/4:ℝ) ≤ ε / A := by
      calc _ ≤ ((ε / A) ^ 4) ^ (1/4:ℝ) := Real.rpow_le_rpow hδ.le (hδ1.trans (min_le_right _ _)) (by norm_num)
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    calc _ ≤ A * (ε / A) := by gcongr
      _ = _ := by field_simp
  have hD : α1 / P1.D k = α2 / P2.D k := by
    have := hH1.symm.trans hH2
    field_simp at this ⊢; linarith
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have hss : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  have hd14 : 0 < δ ^ (1/4:ℝ) := by positivity
  obtain ⟨U, e1, e2⟩ := exUL h1 h2 hb hα hD
  have a12 : α1 ≤ 2 := by linarith
  have a22 : α2 ≤ 2 := by linarith
  have hκ2 : κ = (l * P2.b * δ) ^ 2 := by rw [← hb]; exact hκ
  obtain ⟨u1, u2, u3, u4⟩ := hU P1 k δ l α1 h1 hH1 hα1.le a12
  obtain ⟨v1, v2, v3, v4⟩ := hU P2 k δ l α2 h2 hH2 hα2.le a22
  have hres := res_line h1 h2 hb hα hH1 hH2 hσ hκ w1.bm w2.bm e1 e2
  have hE : |ELv P1 P2 k m1 m2 κ U| ≤ ε * δ := by
    have h3 := EmL_self P1 P2 k w1.bm w2.bm κ U
    rw [hres U, e1, e2] at h3
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h3]
    calc _ ≤ KR * (√δ * δ ^ (1/4:ℝ)) * (KU * √δ) + KR * (√δ * δ ^ (1/4:ℝ)) * (KU * √δ) :=
          (norm_add_le _ _).trans (add_le_add (hR P1 k δ l σ κ α1 m1 h1 hα1.le a12 hσ hκ hs1 _ _ u1) (hR P2 k δ l σ κ α2 m2 h2 hα2.le a22 hσ hκ2 hs2 _ _ v1))
      _ = 2 * KR * KU * δ ^ (1/4:ℝ) * (√δ * √δ) := by ring
      _ ≤ A * δ ^ (1/4:ℝ) * δ := by rw [hss, hA]; gcongr; linarith
      _ ≤ _ := by gcongr
  have hNt : NtL k U = nk2 k (xsS h1 α1) + nk2 k (xsS h2 α2) := by unfold NtL; rw [e1, e2]; rfl
  refine ⟨U, ⟨h1.hk, hσ0, hκ0, hδ, by linarith, hε.le, w1, w2, ?_, (abs_le.1 hE).1, ?_, fun Y hY => ?_⟩, hE, ?_, ?_, ?_⟩
  · have hH0 : 0 < Hd l := by rw [hH1]; positivity
    rw [HR.p0_P, e1]
    change H1.f (psS h1 α1) 0 ≠ 0
    have e : α1 / P1.D k + δ * gi l 0 = δ * wi l 0 := by unfold gi; rw [hH1]; field_simp; ring
    rw [psS_zero, e]
    have := mul_pos hδ (wi0_pos hl h1.hI hH0)
    exact_mod_cast this.ne'
  · have b1 := hL P1 k δ l α1 h1 hα1.le a12 s2
    rw [← hκ] at b1
    have b2 : 0 ≤ σ * (wq ρ1 (wS P1 (HR.P U)) + wq ρ2 (wS P2 (HR.M U))) :=
      mul_nonneg hσ0.le (add_nonneg (wq_nonneg w1.ρ0 _) (wq_nonneg w2.ρ0 _))
    have b3 := mul_nonneg hκ0.le (nk2_nonneg k (xsS h2 α2))
    unfold SL; rw [hNt]
    calc _ ≤ δ / Kl := by gcongr; linarith
      _ ≤ _ := by linarith
  · obtain ⟨y0, y1, y2⟩ := side_le (P1 := P1) (P2 := P2) (k := k) hκ0.le (w1.m0 hσ0.le) (w2.m0 hσ0.le) hY
    set N := √(ELv P1 P2 k m1 m2 κ Y) with hN
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have t1 := hT P1 k δ l σ κ N m1 (HR.P Y) hδ s3 hck h1.hk1 h1.hl hσ hκ w1.bm (w1.m0 hσ0.le) hs1 hY hN0 y1
    have t2 := hT P2 k δ l σ κ N m2 (HR.M Y) hδ s3 hck h1.hk1 h1.hl hσ hκ2 w2.bm (w2.m0 hσ0.le) hs2 (by rw [← HR.p0_M]; exact hY) hN0 y2
    rw [hres Y]
    calc _ ≤ KR * (√δ * δ ^ (1/4:ℝ)) * (Kt * N) + KR * (√δ * δ ^ (1/4:ℝ)) * (Kt * N) :=
          (norm_add_le _ _).trans (add_le_add (hR P1 k δ l σ κ α1 m1 h1 hα1.le a12 hσ hκ hs1 _ _ t1) (hR P2 k δ l σ κ α2 m2 h2 hα2.le a22 hσ hκ2 hs2 _ _ t2))
      _ = 2 * KR * Kt * δ ^ (1/4:ℝ) * √δ * N := by ring
      _ ≤ A * δ ^ (1/4:ℝ) * √δ * N := by rw [hA]; gcongr; linarith
      _ ≤ _ := by gcongr
  · unfold WtL; rw [e1, e2]
    have : 0 ≤ Kl * δ ^ 3 := by positivity
    linarith
  · rw [hNt, mul_add]
    rw [← hκ] at u2; rw [← hκ2] at v2
    have : 0 ≤ Kl * δ := by positivity
    linarith
  · unfold VtL; rw [e1, e2]; linarith

/-- the same for constant resistivity, with the coupling `V` -/
theorem trial1C (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 c1 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hc1 : 0 < c1) : ∃ K, 1 ≤ K ∧ ∀ ε > 0, ∃ d1 > 0,
    ∀ (P1 P2 : Prof c C) (k δ l σ κ α1 α2 : ℝ), TQ P1 Ko Ki l0 l1 k δ l → TQ P2 Ko Ki l0 l1 k δ l →
      P1.b = P2.b → α1 + α2 = 2 → 0 < α1 → 0 < α2 → Hd l = α1 / (P1.D k * δ) → Hd l = α2 / (P2.D k * δ) →
      σ = l / δ ^ 2 → κ = (l * P1.b * δ) ^ 2 → c1 * δ ≤ k → δ ≤ d1 →
      ∃ U0 : HR, TrC P1 P2 k σ κ ε K δ U0 ∧ E1 P1 P2 k σ κ U0 ≤ ε * δ ∧ S1 P1 P2 k σ κ U0 ≤ K * δ := by
  obtain ⟨K, hK, h⟩ := trial1 hc hC hKo hKi hl0 hl01 (le_refl (0:ℝ)) hc1
  obtain ⟨Kv, hKv, hv⟩ := V_bounds hc hC 1 one_pos
  have hl1 : 0 < l1 := hl0.trans_le hl01
  refine ⟨l1 * K + K, by nlinarith, fun ε hε => ?_⟩
  obtain ⟨d1, hd1, h⟩ := h ε hε
  refine ⟨min d1 (min (ε ^ 2 * l0 / K) (ε ^ 2 * l0 * c1 / (2 * Kv ^ 2))), lt_min hd1 (lt_min (by positivity) (by positivity)),
    fun P1 P2 k δ l σ κ α1 α2 h1 h2 hb hα hα1 hα2 hH1 hH2 hσ hκ hck hδ1 => ?_⟩
  have hδ := h1.hδ; have hl := h1.l_pos; have hb1 := P1.b_pos; have hk := h1.hk
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have w := WW_one hσ0.le
  have hms : ∀ x > (0:ℝ), |σ - σ| ≤ 0 * (1 + σ * x ^ (3/4:ℝ)) := fun x _ => by simp
  obtain ⟨U, t, g1, g2, g3, g4⟩ := h P1 P2 k δ l σ κ α1 α2 _ _ _ _ h1 h2 hb hα hα1 hα2 hH1 hH2 hσ hκ w w hms hms hck (hδ1.trans (min_le_left _ _))
  have s2 : δ ≤ ε ^ 2 * l0 / K := hδ1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s3 : δ ≤ ε ^ 2 * l0 * c1 / (2 * Kv ^ 2) := hδ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlK : 0 ≤ l1 * K := by positivity
  refine ⟨U, ⟨⟨t.hk, t.hσ, t.hκ, t.hE0, by linarith [t.hK], t.hε, t.w1, t.w2, t.p, t.low, le_trans ?_ t.S, t.res⟩, ?_, fun Y hY => ?_⟩, (abs_le.1 g1).2, ?_⟩
  · gcongr; linarith
  · refine g4.trans ?_
    rw [le_div_iff₀ (by linarith)] at s2
    calc K = K * δ / δ := by field_simp
      _ ≤ ε ^ 2 * l / δ := by
          apply div_le_div_of_nonneg_right _ hδ.le
          linarith [mul_le_mul_of_nonneg_left h1.hl (sq_nonneg ε)]
      _ = _ := by rw [hσ]; field_simp
  · obtain ⟨y0, y1, y2⟩ := side_le (P1 := P1) (P2 := P2) (k := k) hκ0.le (w.m0 hσ0.le) (w.m0 hσ0.le) hY
    rw [Real.sq_sqrt y0] at y1 y2
    set E := ELv P1 P2 k (fun _ => σ) (fun _ => σ) κ Y with hE
    have hY2 : H1.f (HS.p (HR.M Y)) 0 = 0 := by rw [← HR.p0_M]; exact hY
    have key : ∀ (P : Prof c C) (W : HS), H1.f (HS.p W) 0 = 0 → Qr P k (HS.p W) + wq (fun _ => σ) (wS P W) + κ * nk2 k (HS.x W) ≤ E →
        ‖Vs P W‖ ^ 2 ≤ Kv ^ 2 / (c1 * δ) * E := fun P W hW hQ => by
      have a1 := (hv P k hk h1.hk1).2 ⟨HS.p W, hW⟩
      have q0 := Qr_nonneg0 P k (HS.p W) hW
      have a3 := wq_nonneg (w.m0 hσ0.le) (wS P W)
      have a5 := mul_nonneg hκ0.le (nk2_nonneg k (HS.x W))
      have a6 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hk.le, Real.sq_sqrt q0] at a6
      calc _ ≤ Kv ^ 2 * k⁻¹ * Qr P k (HS.p W) := a6
        _ ≤ Kv ^ 2 * (c1 * δ)⁻¹ * E := by gcongr; linarith
        _ = _ := by ring
    have c1' := key P1 _ hY y1
    have c2' := key P2 _ hY2 y2
    unfold VtL
    refine (add_le_add c1' c2').trans ?_
    change _ ≤ ε ^ 2 * (σ * E)
    have : 2 * (Kv ^ 2 / (c1 * δ)) ≤ ε ^ 2 * σ := by
      rw [le_div_iff₀ (by positivity)] at s3
      calc _ = 2 * Kv ^ 2 * δ / (c1 * δ ^ 2) := by field_simp
        _ ≤ ε ^ 2 * l0 * c1 / (c1 * δ ^ 2) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith
        _ = ε ^ 2 * (l0 / δ ^ 2) := by field_simp
        _ ≤ _ := by rw [hσ]; have := h1.hl; gcongr
    have h3 := mul_le_mul_of_nonneg_right this y0
    linarith
  · rw [S1, SL_one]
    have : σ * WtL P1 P2 U ≤ l1 * K * δ := by
      calc _ ≤ σ * (K * δ ^ 3) := by gcongr
        _ = l * K * δ := by rw [hσ]; field_simp
        _ ≤ _ := by have := h1.hl1; gcongr
    linarith

end

end Tearing
