import Tearing.Vtr

/-! # The minimum of the viscous energy: `-D + R (C_v + o(1))` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- admissible weights: the dissipation weight is `σ ρ₁ + V₁` -/
structure Wt (ρ1 V1 : ℝ → ℝ) (A : ℝ) : Prop where
  b1 : BddM ρ1
  b2 : BddM V1
  n1 : ∀ x > 0, 0 ≤ ρ1 x
  n2 : ∀ x > 0, 0 ≤ V1 x
  l2 : ∀ x > 0, V1 x ≤ A
  s1 : ∀ x > 0, |ρ1 x - 1| ≤ A * x ^ 2
  s2 : ∀ x > 0, 1 ≤ √(2 * ρ1 x) + A * x

theorem Wt.bm {ρ1 V1 : ℝ → ℝ} {A : ℝ} (h : Wt ρ1 V1 A) (σ : ℝ) : BddM (fun x => σ * ρ1 x + V1 x) :=
  ⟨(h.b1.meas.const_mul _).add h.b2.meas, by
    obtain ⟨M1, h1⟩ := h.b1.bdd
    obtain ⟨M2, h2⟩ := h.b2.bdd
    refine ⟨|σ| * M1 + M2, fun x hx => (abs_add_le _ _).trans ?_⟩
    rw [abs_mul]
    have := h1 x hx; have := h2 x hx; gcongr⟩

theorem Wt.wq_eq {ρ1 V1 : ℝ → ℝ} {A : ℝ} (h : Wt ρ1 V1 A) (σ : ℝ) (w : L2) : wq (fun x => σ * ρ1 x + V1 x) w = σ * wq ρ1 w + wq V1 w := by
  unfold wq
  rw [← integral_const_mul]
  refine Eq.trans ?_ (integral_add ((wq_int h.b1 _).const_mul _) (wq_int h.b2 _))
  apply integral_congr_ae; filter_upwards with x; ring

/-- the viscous energy operator with weight `m` -/
def EmV (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ μ : ℝ) : HV →L[ℂ] HV := pull (Em P k m κ) + (μ : ℂ) • NuOp k
theorem EmV_def (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ μ : ℝ) : EmV P k m κ μ = pull (Em P k m κ) + (μ : ℂ) • NuOp k := rfl
theorem inner_EmV (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ μ : ℝ) (U W : HV) : ⟪W, EmV P k m κ μ U⟫ = ⟪HV.j W, Em P k m κ (HV.j U)⟫ + μ * ⟪HV.Lx k W, HV.Lx k U⟫ := by
  rw [EmV_def, add_apply, smul_apply, inner_add_right, inner_smul_right, inner_pull, inner_NuOp]
theorem EmV_self (P : Prof c C) (k : ℝ) {m : ℝ → ℝ} (hm : BddM m) (κ μ : ℝ) (U : HV) : ⟪U, EmV P k m κ μ U⟫ =
    ((Qr P k (HH.p1 (HV.j U)) + wq m (wL P (HV.j U)) + κ * nk2 k (HH.x (HV.j U)) + μ * ‖HV.Lx k U‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_EmV, Em_self P k hm, inner_self_eq_norm_sq_to_K, Complex.ofReal_add (_ + _) (μ * _)]; push_cast; rfl
theorem EmV_symm (P : Prof c C) (k : ℝ) {m : ℝ → ℝ} (hm : BddM m) (κ μ : ℝ) (U W : HV) : ⟪U, EmV P k m κ μ W⟫ = conj ⟪W, EmV P k m κ μ U⟫ := by
  rw [inner_EmV, inner_EmV, map_add, map_mul, Complex.conj_ofReal, Em_symm P k hm κ (HV.j U) (HV.j W), inner_conj_symm (HV.Lx k U)]

/-- `(Q(ψ - ψ(0)e) + ∫m|w|² + κ‖ξ‖_k² + μ‖Lξ‖²)^{1/2}` -/
def NVv (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ μ : ℝ) (U : HV) : ℝ :=
  √(Qr P k (HH.p1 (HV.j U) - HH.p0 (HV.j U) • P.e k) + wq m (wL P (HV.j U)) + κ * nk2 k (HH.x (HV.j U)) + μ * ‖HV.Lx k U‖ ^ 2)

theorem wq_smul (m : ℝ → ℝ) (a : ℂ) (w : L2) : wq m (a • w) = ‖a‖ ^ 2 * wq m w := by
  unfold wq
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a w] with x h
  rw [h, Pi.smul_apply, smul_eq_mul, norm_mul]; ring

theorem NVv_parts (P : Prof c C) {k : ℝ} (hk : 0 < k) {m : ℝ → ℝ} (hm0 : ∀ x > 0, 0 ≤ m x) {κ μ : ℝ} (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) (U : HV) :
    0 ≤ Qr P k (HH.p1 (HV.j U) - HH.p0 (HV.j U) • P.e k) ∧ 0 ≤ wq m (wL P (HV.j U)) ∧ 0 ≤ κ * nk2 k (HH.x (HV.j U)) ∧ 0 ≤ μ * ‖HV.Lx k U‖ ^ 2 ∧
      NVv P k m κ μ U ^ 2 = Qr P k (HH.p1 (HV.j U) - HH.p0 (HV.j U) • P.e k) + wq m (wL P (HV.j U)) + κ * nk2 k (HH.x (HV.j U)) + μ * ‖HV.Lx k U‖ ^ 2 := by
  have h1 := (N0_rad (P := P) hk hκ (HV.j U)).1
  have h2 := wq_nonneg hm0 (wL P (HV.j U))
  have h3 := mul_nonneg hκ (nk2_nonneg k (HH.x (HV.j U)))
  have h4 : 0 ≤ μ * ‖HV.Lx k U‖ ^ 2 := by positivity
  exact ⟨h1, h2, h3, h4, Real.sq_sqrt (by linarith)⟩

theorem NV_smul (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ μ : ℝ) (a : ℂ) (U : HV) : NVv P k m κ μ (a • U) = ‖a‖ * NVv P k m κ μ U := by
  have h1 : HH.p1 (HV.j (a • U)) - HH.p0 (HV.j (a • U)) • P.e k = a • (HH.p1 (HV.j U) - HH.p0 (HV.j U) • P.e k) := by
    rw [map_smul, map_smul, map_smul, smul_sub, smul_smul]; rfl
  unfold NVv
  rw [h1, map_smul, map_smul, map_smul, map_smul, Qs_smul_smul, nk2_smul, wq_smul, norm_smul]
  rw [show ‖a‖ ^ 2 * Qr P k (HH.p1 (HV.j U) - HH.p0 (HV.j U) • P.e k) + ‖a‖ ^ 2 * wq m (wL P (HV.j U)) + κ * (‖a‖ ^ 2 * nk2 k (HH.x (HV.j U))) + μ * (‖a‖ * ‖HV.Lx k U‖) ^ 2 =
    ‖a‖ ^ 2 * (Qr P k (HH.p1 (HV.j U) - HH.p0 (HV.j U) • P.e k) + wq m (wL P (HV.j U)) + κ * nk2 k (HH.x (HV.j U)) + μ * ‖HV.Lx k U‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

variable (P : Prof c C) {k : ℝ} (hk : 0 < k)

set_option maxHeartbeats 2000000 in
/-- value of the energy at the trial pair -/
theorem vis_val {A R1 : ℝ} (hA : 0 ≤ A) (hR1 : 0 < R1) : ∃ K, 0 < K ∧ ∀ (ρ1 V1 : ℝ → ℝ), Wt ρ1 V1 A → ∀ (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (τ R : ℝ), 0 ≤ τ → 0 < R → R ≤ R1 →
      |Qr P k (HH.p1 (HV.j (UV P hk hδ hδ1))) + wq (fun x => R / δ * ρ1 x + V1 x) (wL P (HV.j (UV P hk hδ hδ1))) +
        (R / δ) ^ 2 * P.b ^ 2 * δ ^ 5 * τ * nk2 k (HH.x (HV.j (UV P hk hδ hδ1))) + R / δ * (P.b ^ 2 * δ ^ 6) * ‖HV.Lx k (UV P hk hδ hδ1)‖ ^ 2 -
        (-P.D k + R * Cv)| ≤ K * (δ + τ) := by
  obtain ⟨K1, hK1, h1⟩ := UV_val P hk
  obtain ⟨KL', hKL', hL⟩ := UV_L P hk
  obtain ⟨K, hK, h⟩ := nVr_bounds P hk
  obtain ⟨Kq, hKq, dq⟩ := vq_decay
  have hb := P.b_pos
  have hCv := Cv_pos
  refine ⟨R1 * K1 + R1 * (A * K ^ 2 * Kq ^ 2 * 2) + A * (Cv + K1) + R1 ^ 2 * P.b ^ 2 * KL' ^ 2, by positivity, fun ρ1 V1 hW δ hδ hδ1 τ R hτ hR hR1' => ?_⟩
  set U := UV P hk hδ hδ1 with hU
  set w := wL P (HV.j U) with hw
  have e1 := h1 δ hδ hδ1
  rw [← hU, ← hw] at e1
  have hQ : Qr P k (HH.p1 (HV.j U)) = -P.D k := Qr_e P hk
  have hwn : ‖w‖ ^ 2 ≤ (Cv + K1) * δ := by
    have h2 : 0 ≤ P.b ^ 2 * δ ^ 6 * ‖HV.Lx k U‖ ^ 2 := by positivity
    have h3 : K1 * δ ^ 2 ≤ K1 * δ := by gcongr; nlinarith
    linarith [(abs_le.1 e1).2]
  have hV : 0 ≤ wq V1 w ∧ wq V1 w ≤ A * ((Cv + K1) * δ) := by
    refine ⟨wq_nonneg hW.n2 w, ?_⟩
    have h2 : wq V1 w ≤ A * ‖w‖ ^ 2 := by
      rw [← wq_const]
      apply integral_mono_ae (wq_int hW.b2 _) (wq_int (bdd_const A) _)
      filter_upwards [ae_μp_pos] with x hx
      exact mul_le_mul_of_nonneg_right (hW.l2 x hx) (sq_nonneg _)
    exact h2.trans (by gcongr)
  have hr : |wq ρ1 w - ‖w‖ ^ 2| ≤ 2 * (A * K ^ 2 * Kq ^ 2 * δ) * δ := by
    have e : wq ρ1 w - ‖w‖ ^ 2 = ∫ x in Ioi (0:ℝ), (ρ1 x - 1) * ‖w x‖ ^ 2 := by
      have h2 := wq_const 1 w
      rw [one_mul] at h2
      rw [← h2]; unfold wq
      rw [← integral_sub (wq_int hW.b1 w) (wq_int (bdd_const 1) w)]
      apply integral_congr_ae; filter_upwards with x; ring
    rw [e, ← Real.norm_eq_abs, ← Complex.norm_real, ← integral_complex_ofReal]
    refine (lay_int hδ (p := 0) (a := A * K ^ 2 * Kq ^ 2 * δ) (b := 0) le_rfl ?_).trans (by simp)
    filter_upwards [UV_w P hk hδ hδ1, ae_μp_pos] with x a2 hx
    rw [hw, a2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_mul, abs_of_nonneg (sq_nonneg (vq (x / δ) * P.er k x)), zero_mul, add_zero]
    have q5 := lay_dec dq hδ hx.le
    have q6 := (h δ hδ hδ1 x hx).2.2.2.2.2.1
    have hg := gd_pos hδ hx.le
    have hg1 := gd_le hδ hx.le
    have q7 := lay_pow' hδ hx.le (n := 2) (by norm_num)
    have q8 : (vq (x / δ) * P.er k x) ^ 2 ≤ (Kq * gd δ x ^ 6 * K) ^ 2 := by
      rw [← sq_abs, abs_mul]; gcongr
    have hgq := gq_nonneg hδ hx.le
    calc _ ≤ A * x ^ 2 * (Kq * gd δ x ^ 6 * K) ^ 2 := by gcongr; exact hW.s1 x hx
      _ = A * K ^ 2 * Kq ^ 2 * (x ^ 2 * gd δ x ^ 6) * gd δ x ^ 6 := by ring
      _ ≤ A * K ^ 2 * Kq ^ 2 * (δ ^ 2 * gq δ x) * 1 := by gcongr; exact pow_le_one₀ hg.le hg1
      _ ≤ A * K ^ 2 * Kq ^ 2 * (δ * gq δ x) * 1 := by gcongr; nlinarith
      _ = _ := by ring
  have hn : nk2 k (HH.x (HV.j U)) ≤ KL' ^ 2 * (1 / δ ^ 3) := by
    have h2 := (hL δ hδ hδ1).2
    have h3 : nk2 k (HH.x (HV.j U)) = nk k (xiV P hδ hδ1 k : H1) ^ 2 := (nk_sq _ _).symm
    rw [h3]
    calc _ ≤ (KL' * (√δ / δ ^ 2)) ^ 2 := by have := nk_nonneg k (xiV P hδ hδ1 k : H1); gcongr
      _ = _ := by rw [mul_pow, div_pow, Real.sq_sqrt hδ.le]; field_simp
  have hn0 := nk2_nonneg k (HH.x (HV.j U))
  rw [hQ, hW.wq_eq]
  have e2 : -P.D k + (R / δ * wq ρ1 w + wq V1 w) + (R / δ) ^ 2 * P.b ^ 2 * δ ^ 5 * τ * nk2 k (HH.x (HV.j U)) + R / δ * (P.b ^ 2 * δ ^ 6) * ‖HV.Lx k U‖ ^ 2 - (-P.D k + R * Cv) =
      R / δ * (P.b ^ 2 * δ ^ 6 * ‖HV.Lx k U‖ ^ 2 + ‖w‖ ^ 2 - δ * Cv) + R / δ * (wq ρ1 w - ‖w‖ ^ 2) + wq V1 w +
        R ^ 2 * P.b ^ 2 * τ * (δ ^ 3 * nk2 k (HH.x (HV.j U))) := by
    field_simp; ring
  rw [e2]
  have s1 : |R / δ * (P.b ^ 2 * δ ^ 6 * ‖HV.Lx k U‖ ^ 2 + ‖w‖ ^ 2 - δ * Cv)| ≤ R1 * K1 * δ := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ R / δ * (K1 * δ ^ 2) := by gcongr
      _ = R * K1 * δ := by field_simp
      _ ≤ _ := by gcongr
  have s2 : |R / δ * (wq ρ1 w - ‖w‖ ^ 2)| ≤ R1 * (A * K ^ 2 * Kq ^ 2 * 2) * δ := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ R / δ * (2 * (A * K ^ 2 * Kq ^ 2 * δ) * δ) := by gcongr
      _ = R * (A * K ^ 2 * Kq ^ 2 * 2) * δ := by field_simp
      _ ≤ _ := by gcongr
  have s3 : |wq V1 w| ≤ A * (Cv + K1) * δ := by rw [abs_of_nonneg hV.1]; linarith [hV.2]
  have s4 : |R ^ 2 * P.b ^ 2 * τ * (δ ^ 3 * nk2 k (HH.x (HV.j U)))| ≤ R1 ^ 2 * P.b ^ 2 * KL' ^ 2 * τ := by
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ R1 ^ 2 * P.b ^ 2 * τ * (δ ^ 3 * (KL' ^ 2 * (1 / δ ^ 3))) := by gcongr
      _ = _ := by field_simp
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add s1 s2)) s3)) s4).trans ?_)
  have t1 : 0 ≤ (R1 * K1 + R1 * (A * K ^ 2 * Kq ^ 2 * 2) + A * (Cv + K1)) * τ := by positivity
  have t2 : 0 ≤ R1 ^ 2 * P.b ^ 2 * KL' ^ 2 * δ := by positivity
  linarith

end

end Tearing
