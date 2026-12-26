import Tearing.WL18

/-! # Whole line, small wavenumbers: the layer estimate -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- a good point in the window `(X, 2X)` -/
theorem pickx (v1 v2 : L2) {m1 m2 : ℝ → ℝ} (h1 : BddM m1) (h2 : BddM m2) (p1 : ∀ x > 0, 0 ≤ m1 x) (p2 : ∀ x > 0, 0 ≤ m2 x)
    {σ X E : ℝ} (hσ : 0 < σ) (hX : 0 < X) (l1 : ∀ x ∈ Ioo X (2 * X), σ / 2 ≤ m1 x) (l2 : ∀ x ∈ Ioo X (2 * X), σ / 2 ≤ m2 x)
    (hE : wq m1 v1 + wq m2 v2 ≤ E) {p : ℝ → Prop} (hp : ∀ᵐ x ∂μp, p x) :
    ∃ x ∈ Ioo X (2 * X), p x ∧ ‖v1 x‖ ^ 2 + ‖v2 x‖ ^ 2 ≤ 2 * E / (σ * X) := by
  have hs : Ioo X (2 * X) ⊆ Ioi (0:ℝ) := fun x hx => hX.trans hx.1
  set μ := volume.restrict (Ioo X (2 * X)) with hμ
  have hμle : μ ≤ μp := Measure.restrict_mono hs le_rfl
  have hv : μ univ = ENNReal.ofReal X := by
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Ioo]; congr 1; ring
  have hμ0 : μ ≠ 0 := fun h => by
    rw [h] at hv; simp at hv; linarith
  have i1 : Integrable (fun x => m1 x * ‖v1 x‖ ^ 2) μp := wq_int h1 v1
  have i2 : Integrable (fun x => m2 x * ‖v2 x‖ ^ 2) μp := wq_int h2 v2
  have j1 : Integrable (fun x => ‖v1 x‖ ^ 2 + ‖v2 x‖ ^ 2) μ := ((L2.memLp v1).norm.integrable_sq.add (L2.memLp v2).norm.integrable_sq).mono_measure hμle
  have hae : ∀ᵐ x ∂μ, p x ∧ x ∈ Ioo X (2 * X) := (hp.filter_mono (ae_mono hμle)).and (ae_restrict_mem measurableSet_Ioo)
  obtain ⟨x, hx, hx2⟩ := exists_notMem_null_le_average hμ0 j1 (ae_iff.1 hae)
  simp only [mem_setOf_eq, not_not] at hx
  refine ⟨x, hx.2, hx.1, hx2.trans ?_⟩
  rw [average_eq, measureReal_def, hv, ENNReal.toReal_ofReal hX.le, smul_eq_mul]
  have k1 : ∫ x, (‖v1 x‖ ^ 2 + ‖v2 x‖ ^ 2) ∂μ ≤ ∫ x, 2 / σ * (m1 x * ‖v1 x‖ ^ 2 + m2 x * ‖v2 x‖ ^ 2) ∂μ := by
    refine integral_mono_ae j1 (((i1.add i2).const_mul _).mono_measure hμle) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have a1 := mul_le_mul_of_nonneg_right (l1 x hx) (sq_nonneg ‖v1 x‖)
    have a2 := mul_le_mul_of_nonneg_right (l2 x hx) (sq_nonneg ‖v2 x‖)

    calc _ = 2 / σ * (σ / 2 * ‖v1 x‖ ^ 2 + σ / 2 * ‖v2 x‖ ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have k2 : ∫ x, 2 / σ * (m1 x * ‖v1 x‖ ^ 2 + m2 x * ‖v2 x‖ ^ 2) ∂μ ≤ ∫ x, 2 / σ * (m1 x * ‖v1 x‖ ^ 2 + m2 x * ‖v2 x‖ ^ 2) ∂μp := by
    refine integral_mono_measure hμle ?_ ((i1.add i2).const_mul _)
    filter_upwards [ae_μp_pos] with x hx
    have := p1 x hx; have := p2 x hx
    simp only [Pi.zero_apply]; positivity
  have k3 : ∫ x, 2 / σ * (m1 x * ‖v1 x‖ ^ 2 + m2 x * ‖v2 x‖ ^ 2) ∂μp = 2 / σ * (wq m1 v1 + wq m2 v2) := by
    rw [integral_const_mul, integral_add i1 i2]; rfl
  calc _ ≤ X⁻¹ * (2 / σ * E) := by gcongr; rw [k3] at k2; exact (k1.trans k2).trans (by gcongr)
    _ = _ := by field_simp

/-- the data of the small-wavenumber estimate: `v` is the (corrected) slip, `En` bounds each part of the energy -/
structure SmD (P1 P2 : Prof c C) (k σ κ G En : ℝ) (m1 m2 : ℝ → ℝ) (v1 v2 : L2) (U : HR) : Prop where
  hk : 0 < k
  hk1 : k ≤ 1
  hσ : 0 < σ
  hκ : 0 < κ
  hG : 0 ≤ G
  hE : 0 ≤ En
  b1 : BddM m1
  b2 : BddM m2
  n1 : ∀ x > 0, 0 ≤ m1 x
  n2 : ∀ x > 0, 0 ≤ m2 x
  w1 : ∀ᵐ x ∂μp, ‖wS P1 (HR.P U) x‖ ≤ ‖v1 x‖ + G * √x
  w2 : ∀ᵐ x ∂μp, ‖wS P2 (HR.M U) x‖ ≤ ‖v2 x‖ + G * √x
  E1 : Qr P1 k (chS P1 (HR.P U)) ≤ En
  E2 : Qr P2 k (chS P2 (HR.M U)) ≤ En
  Ew : wq m1 v1 + wq m2 v2 ≤ En
  X1 : κ * nk2 k (HS.x (HR.P U)) ≤ En
  X2 : κ * nk2 k (HS.x (HR.M U)) ≤ En

theorem sq2_le {a b B : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B) (h : a ^ 2 + b ^ 2 ≤ B ^ 2) (ha : 0 ≤ a) : a ≤ B ∧ b ≤ B :=
  ⟨by nlinarith, by nlinarith⟩

set_option maxHeartbeats 1000000 in
/-- comparison of the two sides in the window `(X, 2X)` -/
theorem win (hc : 0 < c) (hC : 1 ≤ C) : ∃ K x1, 1 ≤ K ∧ 0 < x1 ∧ x1 ≤ 1 ∧ ∀ (P1 P2 : Prof c C) (k σ κ G En : ℝ) (m1 m2 : ℝ → ℝ) (v1 v2 : L2) (U : HR),
    SmD P1 P2 k σ κ G En m1 m2 v1 v2 U → ∀ X : ℝ, 0 < X → 2 * X ≤ x1 → (∀ x ∈ Ioo X (2 * X), σ / 2 ≤ m1 x) → (∀ x ∈ Ioo X (2 * X), σ / 2 ≤ m2 x) →
      ∃ J : ℝ, 1 / (K * X) ≤ J ∧ J ≤ K / X ∧
        ‖faS P1 (HR.P U) + faS P2 (HR.M U) + HR.p0 U * J‖ ≤ K * (√En / (√σ * (X * √X)) + G / √X + √X * (√En / √κ) + √En / √X) := by
  obtain ⟨K1, hK1, h1⟩ := e1_facts hc hC
  have hC0 : 0 < C := by linarith
  refine ⟨2 * K1 / c + 2 * C + 8 / c + 4, min 1 (1 / (2 * K1)), by have : 0 < 2 * K1 / c + 8 / c := by positivity
                                                                   linarith, lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  set K := 2 * K1 / c + 2 * C + 8 / c + 4 with hK
  have hK0 : 0 < K := by positivity
  intro P1 P2 k σ κ G En m1 m2 v1 v2 U h X hX hX1 l1 l2
  have hσ := h.hσ; have hκ := h.hκ; have hG := h.hG; have hE := h.hE
  have hsX : 0 < √X := Real.sqrt_pos.2 hX
  have hsσ : 0 < √σ := Real.sqrt_pos.2 hσ
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  have hsE : 0 ≤ √En := Real.sqrt_nonneg _
  obtain ⟨x, hx, ⟨⟨r1, r2⟩, w1, w2⟩, hv⟩ := pickx v1 v2 h.b1 h.b2 h.n1 h.n2 hσ hX l1 l2 h.Ew
    (((wS_rel P1 (HR.P U)).and (wS_rel P2 (HR.M U))).and (h.w1.and h.w2))
  have hx0 : 0 < x := hX.trans hx.1
  have hxx : x ≤ min 1 (1 / (2 * K1)) := hx.2.le.trans hX1
  have hx1 : x ≤ 1 := hxx.trans (min_le_left _ _)
  have hsx : √X ≤ √x := Real.sqrt_le_sqrt hx.1.le
  have hsx2 : √x ≤ 2 * √X := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hX.le]; linarith [hx.2]
  -- bounds of `F` and `e₁`
  have hFl : ∀ P : Prof c C, c * X ≤ P.F x := fun P => by
    have := P.F_ge x hx0.le
    rw [min_eq_left hx1] at this
    exact le_trans (by gcongr; exact hx.1.le) this
  have hFl' : ∀ P : Prof c C, c * x ≤ P.F x := fun P => by
    have := P.F_ge x hx0.le
    rwa [min_eq_left hx1] at this
  have hFu : ∀ P : Prof c C, P.F x ≤ 2 * C * X := fun P => (P.F_le_mul hx0.le).trans (by nlinarith [hx.2])
  have hF0 : ∀ P : Prof c C, 0 < P.F x := fun P => P.F_pos hx0
  have he : ∀ P : Prof c C, 1 / 2 ≤ P.er 1 x ∧ P.er 1 x ≤ K1 := fun P => by
    obtain ⟨-, -, -, aE⟩ := h1 P
    have b1 := aE.e_sub one_pos hx0.le
    have b2 : K1 * x ≤ 1 / 2 := by
      calc _ ≤ K1 * (1 / (2 * K1)) := by gcongr; exact hxx.trans (min_le_right _ _)
        _ = _ := by field_simp
    exact ⟨by linarith [(abs_le.1 b1).1], (le_abs_self _).trans (aE.e_le x hx0.le)⟩
  have hJl : ∀ P : Prof c C, 1 / (4 * C * X) ≤ P.er 1 x / P.F x := fun P => by
    rw [div_le_div_iff₀ (by positivity) (hF0 P)]
    have := hFu P; have := (he P).1
    nlinarith [mul_pos hC0 hX]
  have hJu : ∀ P : Prof c C, P.er 1 x / P.F x ≤ K1 / (c * X) := fun P => by
    have := (he P).1
    exact div_le_div₀ (by positivity) (he P).2 (by positivity) (hFl P)
  -- slip
  have hvv : 2 * En / (σ * X) ≤ (2 * √En / (√σ * √X)) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hσ.le, Real.sq_sqrt hX.le]
    gcongr; norm_num
  obtain ⟨V1, V2⟩ := sq2_le (norm_nonneg _) (by positivity) (hv.trans hvv) (norm_nonneg _)
  have hws : ∀ (P : Prof c C) (w v : ℂ), ‖w‖ ≤ ‖v‖ + G * √x → ‖v‖ ≤ 2 * √En / (√σ * √X) → ‖w / P.F x‖ ≤ 2 / c * (√En / (√σ * (X * √X))) + 1 / c * (G / √X) := fun P w v a1 a2 => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hF0 P).le]
    have hF0' := hF0 P
    calc _ ≤ (2 * √En / (√σ * √X) + G * √x) / P.F x := by gcongr; linarith
      _ = 2 * √En / (√σ * √X) / P.F x + G * √x / P.F x := by ring
      _ ≤ 2 * √En / (√σ * √X) / (c * X) + G * √x / (c * x) := by
          have := hFl P; have := hFl' P
          gcongr
      _ = 2 / c * (√En / (√σ * (X * √X))) + 1 / c * (G * (√x / x)) := by field_simp
      _ ≤ _ := by
          have : √x / x ≤ 1 / √X := by rw [Real.sqrt_div_self']; gcongr
          calc _ ≤ 2 / c * (√En / (√σ * (X * √X))) + 1 / c * (G * (1 / √X)) := by gcongr
            _ = _ := by ring
  have s1 := hws P1 _ _ w1 V1
  have s2 := hws P2 _ _ w2 V2
  -- displacement
  have hξ : ∀ W : HS, κ * nk2 k (HS.x W) ≤ En → ‖H1.f (HS.x W) x - H1.f (HS.x W) 0‖ ≤ 2 * (√X * (√En / √κ)) := fun W hW => by
    have a1 := (H1.f_sub_zero_le (HS.x W) hx0.le).trans (mul_le_mul_of_nonneg_left (d_le_nk k (HS.x W)) (Real.sqrt_nonneg _))
    have a2 : nk k (HS.x W) ≤ √En / √κ := by
      rw [← Real.sqrt_div hE]
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ hκ]; linarith
    calc _ ≤ √x * nk k (HS.x W) := a1
      _ ≤ 2 * √X * (√En / √κ) := mul_le_mul hsx2 a2 (nk_nonneg _ _) (by positivity)
      _ = _ := by ring
  have t1 := hξ _ h.X1
  have t2 := hξ _ h.X2
  -- outer part
  have hq : ∀ (P : Prof c C) (W : HS), Qr P k (chS P W) ≤ En → ‖H1.f (chS P W : H1) x / P.F x - faS P W‖ ≤ 1 / c * (√En / √X) := fun P W hW => by
    refine (chS_q1 P k W hx0 hx1).trans ?_
    calc _ ≤ 1 / (c * √X) * √En := by gcongr
      _ = _ := by field_simp
  have q1 := hq _ _ h.E1
  have q2 := hq _ _ h.E2
  refine ⟨P1.er 1 x / P1.F x + P2.er 1 x / P2.F x, ?_, ?_, ?_⟩
  · have a1 := hJl P1; have a2 := hJl P2
    calc _ ≤ 1 / (2 * C * X) := by
          gcongr
          have : 0 < 2 * K1 / c + 8 / c := by positivity
          linarith
      _ = 1 / (4 * C * X) + 1 / (4 * C * X) := by field_simp; norm_num
      _ ≤ _ := by linarith
  · have a1 := hJu P1; have a2 := hJu P2
    calc _ ≤ K1 / (c * X) + K1 / (c * X) := by linarith
      _ = 2 * K1 / c / X := by field_simp; norm_num
      _ ≤ _ := by
        gcongr
        have : 0 < 2 * C + 8 / c := by positivity
        linarith
  · have e : faS P1 (HR.P U) + faS P2 (HR.M U) + HR.p0 U * ((P1.er 1 x / P1.F x + P2.er 1 x / P2.F x : ℝ) : ℂ) =
        (wS P1 (HR.P U) x / P1.F x + wS P2 (HR.M U) x / P2.F x) +
        ((H1.f (HS.x (HR.P U)) x - H1.f (HS.x (HR.P U)) 0) + (H1.f (HS.x (HR.M U)) x - H1.f (HS.x (HR.M U)) 0)) -
        ((H1.f (chS P1 (HR.P U) : H1) x / P1.F x - faS P1 (HR.P U)) + (H1.f (chS P2 (HR.M U) : H1) x / P2.F x - faS P2 (HR.M U))) := by
      rw [← HR.p0_P] at r1
      rw [← HR.p0_M] at r2
      have tr := HR.tr_x U
      push_cast at r1 r2 ⊢
      linear_combination r1 + r2 + tr
    rw [e]
    set A := √En / (√σ * (X * √X)) with hA
    set B := G / √X with hB
    set D := √X * (√En / √κ) with hD
    set Z := √En / √X with hZ
    have A0 : 0 ≤ A := by positivity
    have B0 : 0 ≤ B := by positivity
    have D0 : 0 ≤ D := by positivity
    have Z0 : 0 ≤ Z := by positivity
    have n1 := norm_sub_le ((wS P1 (HR.P U) x / P1.F x + wS P2 (HR.M U) x / P2.F x) +
        ((H1.f (HS.x (HR.P U)) x - H1.f (HS.x (HR.P U)) 0) + (H1.f (HS.x (HR.M U)) x - H1.f (HS.x (HR.M U)) 0)))
        ((H1.f (chS P1 (HR.P U) : H1) x / P1.F x - faS P1 (HR.P U)) + (H1.f (chS P2 (HR.M U) : H1) x / P2.F x - faS P2 (HR.M U)))
    have n2 := norm_add_le (wS P1 (HR.P U) x / P1.F x + wS P2 (HR.M U) x / P2.F x)
        ((H1.f (HS.x (HR.P U)) x - H1.f (HS.x (HR.P U)) 0) + (H1.f (HS.x (HR.M U)) x - H1.f (HS.x (HR.M U)) 0))
    have n3 := norm_add_le (wS P1 (HR.P U) x / P1.F x) (wS P2 (HR.M U) x / P2.F x)
    have n4 := norm_add_le (H1.f (HS.x (HR.P U)) x - H1.f (HS.x (HR.P U)) 0) (H1.f (HS.x (HR.M U)) x - H1.f (HS.x (HR.M U)) 0)
    have n5 := norm_add_le (H1.f (chS P1 (HR.P U) : H1) x / P1.F x - faS P1 (HR.P U)) (H1.f (chS P2 (HR.M U) : H1) x / P2.F x - faS P2 (HR.M U))
    have hkc : 0 < 1 / c := by positivity
    have g1 : 0 ≤ (K - 4 / c) * A := mul_nonneg (by rw [hK]; have : 0 < 2 * K1 / c := by positivity
                                                    have : 8 / c = 4 / c + 4 / c := by ring
                                                    have : 0 < 4 / c := by positivity
                                                    linarith) A0
    have g2 : 0 ≤ (K - 2 / c) * B := mul_nonneg (by rw [hK]; have : 0 < 2 * K1 / c := by positivity
                                                    have : 8 / c = 2 / c + 6 / c := by ring
                                                    have : 0 < 6 / c := by positivity
                                                    linarith) B0
    have g3 : 0 ≤ (K - 4) * D := mul_nonneg (by rw [hK]; have : 0 < 2 * K1 / c + 8 / c := by positivity
                                                linarith) D0
    have g4 : 0 ≤ (K - 2 / c) * Z := mul_nonneg (by rw [hK]; have : 0 < 2 * K1 / c := by positivity
                                                    have : 8 / c = 2 / c + 6 / c := by ring
                                                    have : 0 < 6 / c := by positivity
                                                    linarith) Z0
    have g5 : 2 * (2 / c * A + 1 / c * B) + 2 * (2 * D) + 2 * (1 / c * Z) ≤ K * (A + B + D + Z) := by
      have : 2 * (2 / c * A + 1 / c * B) + 2 * (2 * D) + 2 * (1 / c * Z) = 4 / c * A + 2 / c * B + 4 * D + 2 / c * Z := by ring
      rw [this]; linarith
    linarith

end

end Tearing
