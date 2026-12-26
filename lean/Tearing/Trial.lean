import Tearing.Weights

/-! # The constant-flux trial displacement `ξ_a = e ρ V_β / b` and its residual -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C)

/-- `‖v‖_k` -/
def nk (k : ℝ) (v : H1) : ℝ := √(nk2 k v)
theorem nk_nonneg (k : ℝ) (v : H1) : 0 ≤ nk k v := Real.sqrt_nonneg _
theorem nk_sq (k : ℝ) (v : H1) : nk k v ^ 2 = nk2 k v := Real.sq_sqrt (nk2_nonneg k v)
theorem d_le_nk (k : ℝ) (v : H1) : ‖H1.d v‖ ≤ nk k v := by
  apply Real.le_sqrt_of_sq_le; unfold nk2; nlinarith [sq_nonneg (k * ‖H1.toL2 v‖)]
theorem L2_le_nk {k : ℝ} (hk : 0 < k) (v : H1) : k * ‖H1.toL2 v‖ ≤ nk k v := by
  apply Real.le_sqrt_of_sq_le; unfold nk2; nlinarith [sq_nonneg ‖H1.d v‖]

theorem H10_le_sqrt (k : ℝ) (ζ : H10) {x : ℝ} (hx : 0 ≤ x) : ‖H1.f (ζ:H1) x‖ ≤ √x * nk k ζ := by
  have h := H1.f_sub_zero_le (ζ:H1) hx
  rw [show H1.f (ζ:H1) 0 = 0 from ζ.2, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (d_le_nk k ζ) (Real.sqrt_nonneg _))

theorem f_le_nk {k : ℝ} (hk : 0 < k) (v : H1) {x : ℝ} (hx : 0 ≤ x) : ‖H1.f v x‖ ≤ (√k)⁻¹ * nk k v := by
  apply le_of_sq_le_sq _ (by have := nk_nonneg k v; positivity)
  rw [mul_pow, nk_sq, inv_pow, Real.sq_sqrt hk.le, ← div_eq_inv_mul, le_div_iff₀ hk]
  have h := H1.f_norm_sq_le v hx
  unfold nk2
  nlinarith [sq_nonneg (‖H1.d v‖ - k * ‖H1.toL2 v‖)]

theorem int_bound {f : ℝ → ℂ} {g : ℝ → ℝ} {B : ℝ} (h : ∀ x > 0, ‖f x‖ ≤ g x)
    (hg : IntegrableOn g (Ioi 0)) (hB : ∫ x in Ioi (0:ℝ), g x ≤ B) : ‖∫ x in Ioi (0:ℝ), f x‖ ≤ B :=
  (norm_integral_le_of_norm_le hg (ae_μp h)).trans hB

/-- bounds for the amplitude `e_k` -/
structure EB (k E : ℝ) : Prop where
  E1 : 1 ≤ E
  e_le : ∀ x, 0 ≤ x → |P.er k x| ≤ E
  e1_le : ∀ x, 0 ≤ x → |P.er1 k x| ≤ E
  d_le : ‖H1.d (P.e k)‖ ≤ E
  L2_le : √k * ‖H1.toL2 (P.e k)‖ ≤ E

theorem EB.e_sub {P : Prof c C} {k E : ℝ} (hk : 0 < k) (h : EB P k E) {x : ℝ} (hx : 0 ≤ x) :
    |P.er k x - 1| ≤ E * x := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx (P.er_cont k).continuousOn
    (fun t ht => P.er_deriv hk ht.1) ((P.er1_cont k).intervalIntegrable _ _)
  rw [P.er_zero hk] at h1
  rw [← h1]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := P.er1 k) (C := E)
    (fun t ht => by rw [uIoc_of_le hx] at ht; exact h.e1_le t ht.1.le)
  rwa [sub_zero, abs_of_nonneg hx] at this

/-- the multiplier `ρ V_β / b` -/
def nA (β : ℂ) (x : ℝ) : ℂ := P.rho x * Vb β x / P.b
/-- its derivative -/
def nA' (β : ℂ) (x : ℝ) : ℂ := (P.rho' x * Vb β x + P.rho x * Vb' β x) / P.b
/-- the multiplier `ρ V_β' / b` -/
def yA (β : ℂ) (x : ℝ) : ℂ := P.rho x * Vb' β x / P.b
/-- its derivative -/
def yA' (β : ℂ) (x : ℝ) : ℂ := (P.rho' x * Vb' β x - P.rho x * (β ^ 2 * x * qb β x)) / P.b

theorem Prof.norm_b : ‖(P.b : ℂ)‖ = P.b := by
  rw [Complex.norm_real, Real.norm_of_nonneg P.b_pos.le]

theorem rho_abs {x : ℝ} (hx : 0 ≤ x) : ‖(P.rho x : ℂ)‖ ≤ 1 + Kr c C * x := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have := (P.rho_sub x hx).2
  have h2 := abs_add_le (P.rho x - 1) 1
  rw [sub_add_cancel, abs_one] at h2; linarith

theorem div_b_le {z : ℂ} {M : ℝ} (hM : 0 ≤ M) (h : ‖z‖ ≤ M) : ‖z / P.b‖ ≤ M / c := by
  rw [norm_div, P.norm_b]; exact div_le_div₀ hM h P.c_pos P.b_ge

theorem Vb'_x_le {β : ℂ} (h : Sec β) {x : ℝ} (hx : 0 < x) : x ^ 2 * ‖Vb' β x‖ ≤ KL := by
  have h1 := (layer_bounds h x).2.1
  have hb := h.norm_pos
  have h2 : ‖β‖ * x ^ 2 * ‖Vb' β x‖ ≤ (1 + ‖β‖ * x ^ 2) * ‖Vb' β x‖ := by
    have := norm_nonneg (Vb' β x); nlinarith
  have h3 : ‖β‖ * (x ^ 2 * ‖Vb' β x‖) ≤ ‖β‖ * KL := by linarith
  exact le_of_mul_le_mul_left h3 hb

theorem Vb'_le {β : ℂ} (h : Sec β) (x : ℝ) : ‖Vb' β x‖ ≤ KL * ‖β‖ * (1 / (1 + ‖β‖ * x ^ 2) ^ 1) := by
  have h1 := (layer_bounds h x).2.1
  rw [pow_one, mul_one_div, le_div_iff₀ (by positivity)]; linarith
theorem qb_le {β : ℂ} (h : Sec β) (x : ℝ) : ‖qb β x‖ ≤ KL * (1 / (1 + ‖β‖ * x ^ 2) ^ 2) := by
  have h1 := (layer_bounds h x).1
  rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith

theorem nA_C1 {β : ℂ} (h : Sec β) : C1c (nA P β) (nA' P β) := by
  have hK := Kr_pos P
  have hKL := KL_pos
  have hbn := h.norm_pos
  have cV := Vb_continuous β
  have cV' := Vb'_continuous β
  have cr := P.rho_cont
  have cr' := P.rho'_cont
  have hc := P.c_pos
  have hV1 : ∀ x > 0, ‖Vb β x‖ ≤ KL * ‖β‖ + KL := by
    intro x hx
    obtain ⟨-, -, h3, h4⟩ := layer_bounds h x
    rw [abs_of_pos hx] at h3 h4
    rcases le_total x 1 with h1 | h1
    · have : KL * ‖β‖ * x ≤ KL * ‖β‖ := mul_le_of_le_one_right (by positivity) h1
      linarith
    · have : ‖Vb β x‖ ≤ x * ‖Vb β x‖ := le_mul_of_one_le_left (norm_nonneg _) h1
      have : 0 < KL * ‖β‖ := by positivity
      linarith
  have hV2 : ∀ x > 0, (1 + Kr c C * x) * ‖Vb' β x‖ ≤ KL * ‖β‖ + Kr c C * (KL * ‖β‖ + KL) := by
    intro x hx
    have h1 := (layer_bounds h x).2.1
    have h2 := Vb'_x_le h hx
    have h3 : ‖Vb' β x‖ ≤ KL * ‖β‖ := by
      refine le_trans ?_ h1
      exact le_mul_of_one_le_left (norm_nonneg _) (by have : 0 ≤ ‖β‖ * x ^ 2 := by positivity
                                                      linarith)
    have h4 : x * ‖Vb' β x‖ ≤ KL * ‖β‖ + KL := by
      rcases le_total x 1 with h5 | h5
      · have : x * ‖Vb' β x‖ ≤ ‖Vb' β x‖ := mul_le_of_le_one_left (norm_nonneg _) h5
        linarith
      · have : x * ‖Vb' β x‖ ≤ x ^ 2 * ‖Vb' β x‖ := by gcongr; nlinarith
        have : 0 < KL * ‖β‖ := by positivity
        linarith
    nlinarith
  refine ⟨?_, ?_, ⟨(KL * ‖β‖ + KL + Kr c C * KL) / c, fun x hx => ?_⟩,
    ⟨(Kr c C * KL + (KL * ‖β‖ + Kr c C * (KL * ‖β‖ + KL))) / c, fun x hx => ?_⟩, fun x hx => ?_⟩
  · unfold nA; fun_prop
  · unfold nA'; fun_prop
  · apply div_b_le P (by positivity)
    rw [norm_mul]
    have h4 := (layer_bounds h x).2.2.2
    rw [abs_of_pos hx] at h4
    calc _ ≤ (1 + Kr c C * x) * ‖Vb β x‖ := by gcongr; exact rho_abs P hx.le
      _ = ‖Vb β x‖ + Kr c C * (x * ‖Vb β x‖) := by ring
      _ ≤ _ := by gcongr; exact hV1 x hx
  · apply div_b_le P (by positivity)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h4 := (layer_bounds h x).2.2.2
      rw [abs_of_pos hx] at h4
      calc _ ≤ Kr c C * x * ‖Vb β x‖ := by gcongr; exact (P.rho'_le x hx.le).1
        _ = Kr c C * (x * ‖Vb β x‖) := by ring
        _ ≤ _ := by gcongr
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (rho_abs P hx.le) (norm_nonneg _)).trans (hV2 x hx)
  · exact ((P.rho_deriv hx).ofReal_comp.mul (Vb_hasDerivAt β x)).div_const _

theorem yA_C1 {β : ℂ} (h : Sec β) : C1c (yA P β) (yA' P β) := by
  have hK := Kr_pos P
  have hKL := KL_pos
  have hbn := h.norm_pos
  have cV' := Vb'_continuous β
  have cq := qb_continuous β
  have cr := P.rho_cont
  have cr' := P.rho'_cont
  have hc := P.c_pos
  have hV2 : ∀ x > 0, (1 + Kr c C * x) * ‖Vb' β x‖ ≤ KL * ‖β‖ + Kr c C * (KL * ‖β‖ + KL) := by
    intro x hx
    have h1 := (layer_bounds h x).2.1
    have h2 := Vb'_x_le h hx
    have h3 : ‖Vb' β x‖ ≤ KL * ‖β‖ := by
      refine le_trans ?_ h1
      exact le_mul_of_one_le_left (norm_nonneg _) (by have : 0 ≤ ‖β‖ * x ^ 2 := by positivity
                                                      linarith)
    have h4 : x * ‖Vb' β x‖ ≤ KL * ‖β‖ + KL := by
      rcases le_total x 1 with h5 | h5
      · have : x * ‖Vb' β x‖ ≤ ‖Vb' β x‖ := mul_le_of_le_one_left (norm_nonneg _) h5
        linarith
      · have : x * ‖Vb' β x‖ ≤ x ^ 2 * ‖Vb' β x‖ := by gcongr; nlinarith
        have : 0 < KL * ‖β‖ := by positivity
        linarith
    nlinarith
  refine ⟨?_, ?_, ⟨(KL * ‖β‖ + Kr c C * (KL * ‖β‖ + KL)) / c, fun x hx => ?_⟩,
    ⟨(Kr c C * (KL * ‖β‖) + (KL * ‖β‖ ^ 2 + ‖β‖ * KL + Kr c C * (‖β‖ * KL))) / c, fun x hx => ?_⟩,
    fun x hx => ?_⟩
  · unfold yA; fun_prop
  · unfold yA'; fun_prop
  · apply div_b_le P (by positivity)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (rho_abs P hx.le) (norm_nonneg _)).trans (hV2 x hx)
  · apply div_b_le P (by positivity)
    have h1 := (layer_bounds h x).2.1
    have hq := (layer_bounds h x).1
    set t := ‖β‖ * x ^ 2 with ht
    have ht0 : 0 ≤ t := by positivity
    have h3 : ‖Vb' β x‖ ≤ KL * ‖β‖ := by
      refine le_trans ?_ h1
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (P.rho'_le x hx.le).2 h3 (norm_nonneg _) hK.le
    · rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real x, Real.norm_of_nonneg hx.le]
      have hqn := norm_nonneg (qb β x)
      have q1 : ‖qb β x‖ ≤ KL := le_trans (le_mul_of_one_le_left hqn (one_le_pow₀ (by linarith))) hq
      have q2 : t * ‖qb β x‖ ≤ KL := le_trans (by gcongr; nlinarith) hq
      have q3 : ‖β‖ ^ 2 * x * ‖qb β x‖ ≤ KL * ‖β‖ ^ 2 + ‖β‖ * KL := by
        have : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
        calc _ ≤ ‖β‖ ^ 2 * (1 + x ^ 2) * ‖qb β x‖ := by gcongr
          _ = ‖β‖ ^ 2 * ‖qb β x‖ + ‖β‖ * (t * ‖qb β x‖) := by rw [ht]; ring
          _ ≤ ‖β‖ ^ 2 * KL + ‖β‖ * KL := by gcongr
          _ = _ := by ring
      calc _ ≤ (1 + Kr c C * x) * (‖β‖ ^ 2 * x * ‖qb β x‖) := by gcongr; exact rho_abs P hx.le
        _ = ‖β‖ ^ 2 * x * ‖qb β x‖ + Kr c C * (‖β‖ * (t * ‖qb β x‖)) := by rw [ht]; ring
        _ ≤ _ := by gcongr
  · refine (((P.rho_deriv hx).ofReal_comp.mul (Vb'_hasDerivAt β x)).div_const _).congr_deriv ?_
    unfold yA'; ring

/-- the trial displacement `ξ_a = e_k ρ V_β / b ∈ H¹₀` -/
def xiA {β : ℂ} (h : Sec β) (k : ℝ) : H10 :=
  ⟨mulHC (nA_C1 P h) (P.e k), by rw [mem_H10, mulHC_f _ _ le_rfl]; simp [nA, Vb_zero]⟩

theorem xiA_f {β : ℂ} (h : Sec β) (k : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    H1.f (xiA P h k : H1) x = nA P β x * H1.f (P.e k) x := mulHC_f (nA_C1 P h) _ hx

theorem F_nA (β : ℂ) {x : ℝ} (hx : 0 ≤ x) : (P.F x : ℂ) * nA P β x = 1 - qb β x := by
  have h1 : (P.F x : ℂ) * P.rho x = P.b * x := by exact_mod_cast P.F_rho hx
  have hb : (P.b : ℂ) ≠ 0 := by exact_mod_cast P.b_pos.ne'
  unfold nA qb
  rw [mul_div_assoc', ← mul_assoc, h1]; field_simp; ring

/-- the slip of the trial pair is `e q` -/
theorem wv_xiA {β : ℂ} (h : Sec β) {k : ℝ} (hk : 0 < k) :
    (wv P (P.e k) (xiA P h k) : ℝ → ℂ) =ᵐ[μp] fun x => qb β x * P.er k x := by
  unfold wv
  filter_upwards [Lp.coeFn_sub (H1.toL2 (P.e k)) (mulL P.F (H1.toL2 (xiA P h k : H1))),
    mulL_ae P.bddF (H1.toL2 (xiA P h k : H1)), H1.ae_eq (P.e k), H1.ae_eq (xiA P h k : H1), ae_μp_pos]
    with x a1 a2 a3 a4 hx
  rw [a1, Pi.sub_apply, a2, a3, a4, xiA_f P h k hx.le, ← mul_assoc, F_nA P β hx.le, P.f_e hk hx.le]
  ring

/-- `‖V_β‖_{L²} ≤ K ‖β‖^{1/4}` in integrated form -/
theorem Vb_sq {β : ℂ} (h : Sec β) (x : ℝ) (hx : 0 < x) :
    ‖Vb β x‖ ^ 2 ≤ 4 * KL ^ 2 * ‖β‖ ^ 2 * (x ^ (2:ℝ) / (1 + ‖β‖ * x ^ 2) ^ 2) := by
  obtain ⟨-, -, h3, h4⟩ := layer_bounds h x
  rw [abs_of_pos hx] at h3 h4
  have hbn := h.norm_pos
  have hKL := KL_pos
  have hv := norm_nonneg (Vb β x)
  have h5 : (1 + ‖β‖ * x ^ 2) * ‖Vb β x‖ ≤ 2 * KL * ‖β‖ * x := by
    have : ‖β‖ * x ^ 2 * ‖Vb β x‖ = ‖β‖ * x * (x * ‖Vb β x‖) := by ring
    have h6 : ‖β‖ * x * (x * ‖Vb β x‖) ≤ ‖β‖ * x * KL := by gcongr
    nlinarith
  rw [Real.rpow_two, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc ‖Vb β x‖ ^ 2 * (1 + ‖β‖ * x ^ 2) ^ 2 = ((1 + ‖β‖ * x ^ 2) * ‖Vb β x‖) ^ 2 := by ring
    _ ≤ (2 * KL * ‖β‖ * x) ^ 2 := by gcongr
    _ = _ := by ring

theorem L2_norm_le_of {g : L2} {G : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ᵐ x ∂μp, ‖g x‖ ^ 2 ≤ G x)
    (hG : IntegrableOn G (Ioi 0)) (hle : ∫ x in Ioi (0:ℝ), G x ≤ B ^ 2) : ‖g‖ ≤ B := by
  apply le_of_sq_le_sq _ hB
  rw [L2.norm_sq]
  refine le_trans ?_ hle
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hG h

theorem L2.norm_le3 {f p1 p2 p3 : L2} {a1 a2 a3 : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (H : ∀ᵐ x ∂μp, ‖f x‖ ≤ a1 * ‖p1 x‖ + a2 * ‖p2 x‖ + a3 * ‖p3 x‖) :
    ‖f‖ ≤ a1 * ‖p1‖ + a2 * ‖p2‖ + a3 * ‖p3‖ := by
  let A : L2 → L2 := fun p => ((L2.memLp p).norm.ofReal (K := ℂ)).toLp _
  have hA : ∀ p : L2, (A p : ℝ → ℂ) =ᵐ[μp] fun x => ((‖p x‖ : ℝ) : ℂ) := fun p =>
    ((L2.memLp p).norm.ofReal (K := ℂ)).coeFn_toLp
  have hAn : ∀ p : L2, ‖A p‖ ≤ 1 * ‖p‖ := fun p => by
    apply L2.norm_le_of_ae zero_le_one
    filter_upwards [hA p] with x hx
    rw [hx, one_mul, Complex.norm_real, norm_norm]
  have h4 : ‖f‖ ≤ 1 * ‖(a1 : ℂ) • A p1 + (a2 : ℂ) • A p2 + (a3 : ℂ) • A p3‖ := by
    apply L2.norm_le_of_ae zero_le_one
    filter_upwards [H, hA p1, hA p2, hA p3, Lp.coeFn_add ((a1 : ℂ) • A p1 + (a2 : ℂ) • A p2) ((a3 : ℂ) • A p3),
      Lp.coeFn_add ((a1 : ℂ) • A p1) ((a2 : ℂ) • A p2), Lp.coeFn_smul (a1 : ℂ) (A p1),
      Lp.coeFn_smul (a2 : ℂ) (A p2), Lp.coeFn_smul (a3 : ℂ) (A p3)] with x b b1 b2 b3 b4 b5 b6 b7 b8
    rw [b4, Pi.add_apply, b5, Pi.add_apply, b6, b7, b8]
    simp only [Pi.smul_apply, b1, b2, b3, smul_eq_mul]
    rw [one_mul]
    have : (a1 : ℂ) * ((‖p1 x‖ : ℝ) : ℂ) + a2 * ((‖p2 x‖ : ℝ) : ℂ) + a3 * ((‖p3 x‖ : ℝ) : ℂ) =
      ((a1 * ‖p1 x‖ + a2 * ‖p2 x‖ + a3 * ‖p3 x‖ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real]
    exact b.trans (le_abs_self _)
  refine h4.trans ?_
  rw [one_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by assumption)]
    gcongr; simpa using hAn _

/-- `x^{p+1/2}`-type bounds -/
theorem sqrt_mul_pow (x : ℝ) (hx : 0 < x) (n : ℕ) : √x * x ^ n = x ^ ((1/2 : ℝ) + n) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_add hx, Real.rpow_natCast]

set_option maxHeartbeats 4000000 in
/-- **Residual of the kinetic equation** for the constant-flux trial pair. -/
theorem kin_res (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) : ∃ K, 0 < K ∧
    ∀ (P : Prof c C) (k E : ℝ) (β σ κ : ℂ) (h : Sec β), 0 < k → k ≤ kb → 1 ≤ ‖β‖ → EB P k E →
      κ * β ^ 2 = σ * P.b ^ 2 → ∀ ζ : H10,
      ‖κ * ipk k (xiA P h k : H1) ζ - σ * ⟪H1.toL2 (ζ:H1), mulL P.F (wv P (P.e k) (xiA P h k))⟫‖ ≤
        K * E * nk k ζ * (‖σ‖ * ‖β‖ ^ (-(7/4) : ℝ) + ‖κ‖ * (‖β‖ ^ ((1/4) : ℝ) + (√k)⁻¹)) := by
  have hC0 : 0 < C := by linarith
  have hKL := KL_pos
  have hKr : 0 < Kr c C := by unfold Kr; positivity
  obtain ⟨J1, hJ1, hw1⟩ := wint (p := 1/2) (n := 1) (by norm_num) (by norm_num)
  obtain ⟨J2, hJ2, hw2⟩ := wint (p := 5/2) (n := 2) (by norm_num) (by norm_num)
  obtain ⟨J3, hJ3, hw3⟩ := wint (p := 2) (n := 2) (by norm_num) (by norm_num)
  -- constants
  set A1 := (Kr c C + (1 + Kr c C)) * KL / c with hA1
  set A2 := Kr c C * KL / c with hA2
  set A3 := 2 * C * (C + Kr c C) * KL with hA3
  set A4 := 2 * KL * √(J3 + 1) with hA4
  have hA1p : 0 < A1 := by positivity
  have hA2p : 0 < A2 := by positivity
  have hA3p : 0 < A3 := by positivity
  have hA4p : 0 < A4 := by positivity
  set S := √kb with hS
  have hSp : 0 < S := Real.sqrt_pos.2 hkb
  refine ⟨A1 * J1 + A2 * (1 + Real.pi) + A3 * J2 + (2 * A2 + A4 / c + A2 * S) +
    kb * (A4 / c + A2), by positivity, fun P k E β σ κ h hk hkb' hβ hE hrel ζ => ?_⟩
  set a := ‖β‖ with ha
  have ha0 : 0 < a := by linarith
  set N := nk k ζ with hN
  have hN0 : 0 ≤ N := nk_nonneg _ _
  have hE1 := hE.E1
  have hE0 : 0 < E := by linarith
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hskS : √k ≤ S := Real.sqrt_le_sqrt hkb'
  have hb0 : (P.b : ℂ) ≠ 0 := by exact_mod_cast P.b_pos.ne'
  have a14 : 1 ≤ a ^ ((1/4) : ℝ) := Real.one_le_rpow hβ (by norm_num)
  -- the element `y e`
  set Ye : H1 := mulHC (yA_C1 P h) (P.e k) with hYe
  set ξ : H1 := (xiA P h k : H1) with hξ
  set g1 : L2 := H1.d ξ - H1.toL2 Ye with hg1
  have hζ0 : H1.f (ζ:H1) 0 = 0 := ζ.2
  have hibp := H1.ibp_inner Ye (ζ:H1)
  rw [hζ0, map_zero, zero_mul, neg_zero] at hibp
  have e1 : ⟪H1.d (ζ:H1), H1.d ξ⟫ = ⟪H1.d (ζ:H1), g1⟫ - ⟪H1.toL2 (ζ:H1), H1.d Ye⟫ := by
    rw [hg1, inner_sub_right]; linear_combination hibp
  have e2 : κ * ipk k ξ ζ - σ * ⟪H1.toL2 (ζ:H1), mulL P.F (wv P (P.e k) ξ)⟫ =
      κ * ⟪H1.d (ζ:H1), g1⟫ + κ * ((k:ℂ) ^ 2 * ⟪H1.toL2 (ζ:H1), H1.toL2 ξ⟫) -
      ⟪H1.toL2 (ζ:H1), κ • H1.d Ye + σ • mulL P.F (wv P (P.e k) ξ)⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, ipk, e1]; ring
  rw [e2]
  -- pointwise description of `ξ`-derivative remainder
  have hg1ae : ∀ᵐ x ∂μp, g1 x = (P.rho' x * Vb β x / P.b) * P.er k x + nA P β x * P.er1 k x := by
    have : (H1.d ξ : ℝ → ℂ) =ᵐ[μp] fun x => nA' P β x * H1.f (P.e k) x + nA P β x * H1.d (P.e k) x :=
      mulHC_d (nA_C1 P h) (P.e k)
    filter_upwards [Lp.coeFn_sub (H1.d ξ) (H1.toL2 Ye), this, H1.ae_eq Ye, P.d_e hk, ae_μp_pos]
      with x b1 b2 b3 b4 hx
    rw [hg1, b1, Pi.sub_apply, b2, b3, hYe, mulHC_f (yA_C1 P h) _ hx.le, b4, P.f_e hk hx.le]
    unfold nA' yA; field_simp; ring
  have hVbn : ∀ x > 0, x * ‖Vb β x‖ ≤ KL := fun x hx => by
    have := (layer_bounds h x).2.2.2; rwa [abs_of_pos hx] at this
  -- L² bound of `V_β`
  have cV := Vb_continuous β
  have hVi : IntegrableOn (fun x => 4 * KL ^ 2 * a ^ 2 * (x ^ (2:ℝ) / (1 + a * x ^ 2) ^ 2)) (Ioi 0) :=
    (hw3 a ha0).1.const_mul _
  have hVint : ∫ x in Ioi (0:ℝ), 4 * KL ^ 2 * a ^ 2 * (x ^ (2:ℝ) / (1 + a * x ^ 2) ^ 2) ≤
      (A4 * a ^ ((1/4) : ℝ)) ^ 2 := by
    rw [integral_const_mul]
    have h1 := (hw3 a ha0).2
    have h2 : a ^ 2 * a ^ (-((2:ℝ) + 1) / 2) = (a ^ ((1/4) : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha0, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
      norm_num
    calc _ ≤ 4 * KL ^ 2 * a ^ 2 * (J3 * a ^ (-((2:ℝ) + 1) / 2)) := by gcongr
      _ = 4 * KL ^ 2 * J3 * (a ^ 2 * a ^ (-((2:ℝ) + 1) / 2)) := by ring
      _ = 4 * KL ^ 2 * J3 * (a ^ ((1/4) : ℝ)) ^ 2 := by rw [h2]
      _ ≤ 4 * KL ^ 2 * (J3 + 1) * (a ^ ((1/4) : ℝ)) ^ 2 := by gcongr; linarith
      _ = _ := by rw [hA4, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hVL : MemLp (Vb β) 2 μp := by
    rw [memLp_two_iff_integrable_sq_norm cV.aestronglyMeasurable]
    exact Integrable.mono' hVi (cV.norm.pow 2).aestronglyMeasurable (ae_μp fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact Vb_sq h x hx)
  set vL : L2 := hVL.toLp _ with hvL
  have hvLn : ‖vL‖ ≤ A4 * a ^ ((1/4) : ℝ) := by
    refine L2_norm_le_of (by positivity) ?_ hVi hVint
    filter_upwards [hVL.coeFn_toLp, ae_μp_pos] with x b1 hx
    rw [hvL, b1]; exact Vb_sq h x hx
  have hnAx : ∀ x > 0, ‖nA P β x‖ ≤ ‖Vb β x‖ / c + A2 := by
    intro x hx
    have : ‖nA P β x‖ ≤ ((1 + Kr c C * x) * ‖Vb β x‖) / c := by
      apply div_b_le P (by positivity)
      rw [norm_mul]; gcongr; exact rho_abs P hx.le
    refine this.trans ?_
    rw [hA2, ← add_div]
    gcongr
    have := hVbn x hx
    nlinarith
  have hVer : ∀ x > 0, ‖(P.rho' x * Vb β x / P.b : ℂ)‖ ≤ A2 := by
    intro x hx
    rw [hA2]; apply div_b_le P (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ Kr c C * x * ‖Vb β x‖ := by gcongr; exact (P.rho'_le x hx.le).1
      _ = Kr c C * (x * ‖Vb β x‖) := by ring
      _ ≤ _ := by gcongr; exact hVbn x hx
  have heL : ‖H1.toL2 (P.e k)‖ ≤ E * (√k)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hsk]; linarith [hE.L2_le]
  -- term 1
  have hKi : ‖g1‖ ≤ E * ((2 * A2 + A4 / c + A2 * S) * (a ^ ((1/4) : ℝ) + (√k)⁻¹)) := by
    have h1 : ‖g1‖ ≤ A2 * ‖H1.toL2 (P.e k)‖ + E / c * ‖vL‖ + A2 * ‖H1.d (P.e k)‖ := by
      apply L2.norm_le3 hA2p.le (by positivity) hA2p.le
      filter_upwards [hg1ae, H1.ae_eq (P.e k), hVL.coeFn_toLp, P.d_e hk, ae_μp_pos] with x b1 b2 b3 b4 hx
      rw [b1, b2, hvL, b3, b4, P.f_e hk hx.le]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have q1 := hVer x hx
      have q2 := hnAx x hx
      have q3 : ‖(P.er1 k x : ℂ)‖ ≤ E := by
        rw [Complex.norm_real]; exact hE.e1_le x hx.le
      calc _ ≤ A2 * ‖(P.er k x : ℂ)‖ + (‖Vb β x‖ / c + A2) * ‖(P.er1 k x : ℂ)‖ := by gcongr
        _ = A2 * ‖(P.er k x : ℂ)‖ + ‖(P.er1 k x : ℂ)‖ / c * ‖Vb β x‖ + A2 * ‖(P.er1 k x : ℂ)‖ := by ring
        _ ≤ _ := by gcongr
    refine h1.trans ?_
    have h2 : A2 * ‖H1.d (P.e k)‖ ≤ A2 * E * a ^ ((1/4) : ℝ) := by
      calc _ ≤ A2 * E * 1 := by rw [mul_one]; gcongr; exact hE.d_le
        _ ≤ _ := by gcongr
    have h3 : 0 ≤ (√k)⁻¹ := by positivity
    have h4 : 0 ≤ A2 * S * (a ^ ((1/4) : ℝ) + (√k)⁻¹) := by positivity
    calc _ ≤ A2 * (E * (√k)⁻¹) + E / c * (A4 * a ^ ((1/4) : ℝ)) + A2 * E * a ^ ((1/4) : ℝ) := by gcongr
      _ = E * (A2 * (√k)⁻¹ + (A4 / c + A2) * a ^ ((1/4) : ℝ)) := by ring
      _ ≤ E * ((2 * A2 + A4 / c) * (a ^ ((1/4) : ℝ) + (√k)⁻¹) + A2 * S * (a ^ ((1/4) : ℝ) + (√k)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ hE0.le
          have q1 : 0 ≤ A2 * a ^ ((1/4) : ℝ) := by positivity
          have q2 : 0 ≤ (A2 + A4 / c) * (√k)⁻¹ := by positivity
          linear_combination q1 + q2 + h4
      _ = _ := by ring
  have hT2 : ‖H1.toL2 ξ‖ ≤ E * ((A4 / c + A2) * (a ^ ((1/4) : ℝ) + (√k)⁻¹)) := by
    have h1 : ‖H1.toL2 ξ‖ ≤ A2 * ‖H1.toL2 (P.e k)‖ + E / c * ‖vL‖ + 0 * ‖vL‖ := by
      apply L2.norm_le3 hA2p.le (by positivity) le_rfl
      filter_upwards [H1.ae_eq ξ, H1.ae_eq (P.e k), hVL.coeFn_toLp, ae_μp_pos] with x b1 b2 b3 hx
      rw [b1, b2, hvL, b3, hξ, xiA_f P h k hx.le, P.f_e hk hx.le, norm_mul]
      have q2 := hnAx x hx
      have q3 : ‖(P.er k x : ℂ)‖ ≤ E := by
        rw [Complex.norm_real]; exact hE.e_le x hx.le
      calc _ ≤ (‖Vb β x‖ / c + A2) * ‖(P.er k x : ℂ)‖ := by gcongr
        _ = A2 * ‖(P.er k x : ℂ)‖ + ‖(P.er k x : ℂ)‖ / c * ‖Vb β x‖ := by ring
        _ ≤ A2 * ‖(P.er k x : ℂ)‖ + E / c * ‖Vb β x‖ := by gcongr
        _ = _ := by ring
    refine h1.trans ?_
    calc _ ≤ A2 * (E * (√k)⁻¹) + E / c * (A4 * a ^ ((1/4) : ℝ)) := by rw [zero_mul, add_zero]; gcongr
      _ = E * (A2 * (√k)⁻¹ + A4 / c * a ^ ((1/4) : ℝ)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hE0.le
          have q1 : 0 ≤ A2 * a ^ ((1/4) : ℝ) := by positivity
          have q2 : 0 ≤ A4 / c * (√k)⁻¹ := by positivity
          linear_combination q1 + q2
  -- term 3
  have hd2 : Integrable (fun x => P.er1 k x ^ 2) μp ∧ ∫ x in Ioi (0:ℝ), P.er1 k x ^ 2 ≤ E ^ 2 := by
    have h1 : (fun x => ‖H1.d (P.e k) x‖ ^ 2) =ᵐ[μp] fun x => P.er1 k x ^ 2 := by
      filter_upwards [P.d_e hk] with x b1
      rw [b1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine ⟨((L2.memLp (H1.d (P.e k))).norm.integrable_sq).congr h1, ?_⟩
    rw [← integral_congr_ae h1, ← L2.norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hE.d_le 2
  obtain ⟨i1, l1⟩ := hw1 a ha0
  obtain ⟨i2, l2⟩ := hw2 a ha0
  have i3 : IntegrableOn (fun x : ℝ => (1 + x ^ 2)⁻¹) (Ioi 0) := integrable_inv_one_add_sq.integrableOn
  have l3 : ∫ x in Ioi (0:ℝ), (1 + x ^ 2)⁻¹ = Real.pi / 2 := by
    simpa using integral_Ioi_inv_one_add_sq (i := 0)
  let G : ℝ → ℝ := fun x => (‖κ‖ * N * E * A1 * a) * (x ^ ((1/2) : ℝ) / (1 + a * x ^ 2) ^ 1) +
    (‖σ‖ * N * E * A3) * (x ^ ((5/2) : ℝ) / (1 + a * x ^ 2) ^ 2) +
    ((‖κ‖ * N * A2 * (√k)⁻¹ / (2 * E)) * P.er1 k x ^ 2 +
      (‖κ‖ * N * A2 * (√k)⁻¹ * E) * (1 + x ^ 2)⁻¹)
  have iG : IntegrableOn G (Ioi 0) :=
    ((i1.const_mul _).add (i2.const_mul _)).add ((hd2.1.const_mul _).add (i3.const_mul _))
  have hT3 : ‖⟪H1.toL2 (ζ:H1), κ • H1.d Ye + σ • mulL P.F (wv P (P.e k) ξ)⟫‖ ≤
      N * E * (‖κ‖ * (A1 * J1 * a ^ ((1/4) : ℝ)) + ‖σ‖ * (A3 * J2 * a ^ (-(7/4) : ℝ)) +
        ‖κ‖ * (A2 * (1 + Real.pi) * (√k)⁻¹)) := by
    rw [L2.inner_eq]
    refine (norm_integral_le_of_norm_le iG ?_).trans ?_
    · have hYd : (H1.d Ye : ℝ → ℂ) =ᵐ[μp] fun x => yA' P β x * H1.f (P.e k) x + yA P β x * H1.d (P.e k) x :=
        mulHC_d (yA_C1 P h) (P.e k)
      filter_upwards [Lp.coeFn_add (κ • H1.d Ye) (σ • mulL P.F (wv P (P.e k) ξ)),
        Lp.coeFn_smul κ (H1.d Ye), Lp.coeFn_smul σ (mulL P.F (wv P (P.e k) ξ)), hYd,
        mulL_ae P.bddF (wv P (P.e k) ξ), wv_xiA P h hk, H1.ae_eq (ζ:H1), P.d_e hk, ae_μp_pos]
        with x b1 b2 b3 b4 b5 b6 b7 b8 hx
      rw [b1, Pi.add_apply, b2, b3, Pi.smul_apply, Pi.smul_apply, b4, b5, b6, b7, b8, P.f_e hk hx.le,
        norm_mul, RCLike.norm_conj, smul_eq_mul, smul_eq_mul]
      have key : κ * (yA' P β x * P.er k x + yA P β x * P.er1 k x) +
          σ * (P.F x * (qb β x * P.er k x)) =
          κ * (P.rho' x * Vb' β x / P.b) * P.er k x + κ * yA P β x * P.er1 k x -
            σ * ((P.b * x * P.rho x - P.F x : ℝ) : ℂ) * qb β x * P.er k x := by
        have h1 : κ * β ^ 2 / P.b = σ * P.b := by rw [hrel]; field_simp
        have h2 : κ * yA' P β x = κ * (P.rho' x * Vb' β x / P.b) -
            (κ * β ^ 2 / P.b) * (P.rho x * x * qb β x) := by unfold yA'; ring
        have h3 : κ * (yA' P β x * P.er k x + yA P β x * P.er1 k x) =
          κ * yA' P β x * P.er k x + κ * yA P β x * P.er1 k x := by ring
        rw [h3, h2, h1]; push_cast; ring
      rw [key]
      have z1 := H10_le_sqrt k ζ hx.le
      have z2 := f_le_nk hk (ζ:H1) hx.le
      rw [← hN] at z1 z2
      have s1 : √x = x ^ ((1/2) : ℝ) := Real.sqrt_eq_rpow x
      have s2 : √x * x ^ 2 = x ^ ((5/2) : ℝ) := by rw [sqrt_mul_pow x hx]; norm_num
      have q1 : ‖(P.er k x : ℂ)‖ ≤ E := by rw [Complex.norm_real]; exact hE.e_le x hx.le
      have q2 : ‖(P.er1 k x : ℂ)‖ ≤ E := by rw [Complex.norm_real]; exact hE.e1_le x hx.le
      have q3 := Vb'_le h x
      have q4 := qb_le h x
      rw [← ha] at q3 q4
      set R1 := 1 / (1 + a * x ^ 2) ^ 1 with hR1
      set R2 := 1 / (1 + a * x ^ 2) ^ 2 with hR2
      have hR1p : 0 ≤ R1 := by positivity
      have hR2p : 0 ≤ R2 := by positivity
      -- first piece
      have p1 : ‖κ * (P.rho' x * Vb' β x / P.b) * P.er k x‖ ≤ ‖κ‖ * (Kr c C * KL / c * a * R1) * E := by
        rw [norm_mul, norm_mul]
        gcongr
        have : ‖(P.rho' x * Vb' β x / P.b : ℂ)‖ ≤ Kr c C * (KL * a * R1) / c := by
          apply div_b_le P (by positivity)
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul (P.rho'_le x hx.le).2 q3 (norm_nonneg _) hKr.le
        refine this.trans (le_of_eq (by ring))
      have p3 : ‖σ * ((P.b * x * P.rho x - P.F x : ℝ) : ℂ) * qb β x * P.er k x‖ ≤
          ‖σ‖ * (A3 * x ^ 2 * R2) * E := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real]
        calc _ ≤ ‖σ‖ * (2 * C * (C + Kr c C) * x ^ 2) * (KL * R2) * E := by
              gcongr; exact P.bxrho_sub hx.le
          _ = _ := by rw [hA3]; ring
      -- the `y e'` piece, times `ζ`
      have p2 : ‖κ * yA P β x * P.er1 k x‖ * ‖H1.f (ζ:H1) x‖ ≤
          ‖κ‖ * ((1 + Kr c C) * KL / c * a * R1) * E * (√x * N) +
          ‖κ‖ * A2 * ((√k)⁻¹ * N) * (P.er1 k x ^ 2 / (2 * E) + E * (1 + x ^ 2)⁻¹) := by
        have hyn : ‖yA P β x‖ ≤ ((1 + Kr c C * x) * ‖Vb' β x‖) / c := by
          apply div_b_le P (by positivity)
          rw [norm_mul]; gcongr; exact rho_abs P hx.le
        rcases le_total x 1 with h1 | h1
        · have : ‖yA P β x‖ ≤ (1 + Kr c C) * KL / c * a * R1 := by
            refine hyn.trans ?_
            calc _ ≤ (1 + Kr c C * 1) * (KL * a * R1) / c := by gcongr
              _ = _ := by ring
          have h2 : 0 ≤ ‖κ‖ * A2 * ((√k)⁻¹ * N) * (P.er1 k x ^ 2 / (2 * E) + E * (1 + x ^ 2)⁻¹) := by
            positivity
          rw [norm_mul, norm_mul]
          refine le_trans ?_ (le_add_of_nonneg_right h2)
          gcongr
        · have h2 : x * ‖Vb' β x‖ ≤ KL / x := by
            rw [le_div_iff₀ hx]; have := Vb'_x_le h hx; nlinarith
          have h3 : ‖yA P β x‖ ≤ (1 + Kr c C) * KL / c * a * R1 + A2 / x := by
            refine hyn.trans ?_
            have : (1 + Kr c C * x) * ‖Vb' β x‖ ≤ (1 + Kr c C) * (KL * a * R1) + Kr c C * (KL / x) := by
              have t1 : ‖Vb' β x‖ ≤ (1 + Kr c C) * (KL * a * R1) := by
                refine q3.trans ?_
                have : 0 ≤ KL * a * R1 := by positivity
                nlinarith
              have t2 : Kr c C * (x * ‖Vb' β x‖) ≤ Kr c C * (KL / x) := by gcongr
              nlinarith
            calc _ ≤ ((1 + Kr c C) * (KL * a * R1) + Kr c C * (KL / x)) / c := by gcongr
              _ = _ := by rw [hA2]; ring
          have h4 : ‖(P.er1 k x : ℂ)‖ / x ≤ P.er1 k x ^ 2 / (2 * E) + E * (1 + x ^ 2)⁻¹ := by
            rw [Complex.norm_real, Real.norm_eq_abs, ← sq_abs (P.er1 k x)]
            set y := |P.er1 k x|
            have t1 : 1 / x ^ 2 ≤ 2 * (1 + x ^ 2)⁻¹ := by
              rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
            have t2 : y / x ≤ y ^ 2 / (2 * E) + E / 2 * (1 / x ^ 2) := by
              have : 0 ≤ (y - E / x) ^ 2 / (2 * E) := by positivity
              have e3 : (y - E / x) ^ 2 / (2 * E) = y ^ 2 / (2 * E) - y / x + E / 2 * (1 / x ^ 2) := by
                field_simp; ring
              linarith
            have t3 : E / 2 * (1 / x ^ 2) ≤ E / 2 * (2 * (1 + x ^ 2)⁻¹) := by gcongr
            linarith
          rw [norm_mul, norm_mul]
          calc _ ≤ ‖κ‖ * ((1 + Kr c C) * KL / c * a * R1 + A2 / x) * ‖(P.er1 k x : ℂ)‖ * ‖H1.f (ζ:H1) x‖ := by
                gcongr
            _ = ‖κ‖ * ((1 + Kr c C) * KL / c * a * R1) * ‖(P.er1 k x : ℂ)‖ * ‖H1.f (ζ:H1) x‖ +
                ‖κ‖ * A2 * ‖H1.f (ζ:H1) x‖ * (‖(P.er1 k x : ℂ)‖ / x) := by ring
            _ ≤ _ := by gcongr
      calc _ ≤ (‖κ * (P.rho' x * Vb' β x / P.b) * P.er k x‖ + ‖κ * yA P β x * P.er1 k x‖ +
            ‖σ * ((P.b * x * P.rho x - P.F x : ℝ) : ℂ) * qb β x * P.er k x‖) * ‖H1.f (ζ:H1) x‖ := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ = ‖κ * (P.rho' x * Vb' β x / P.b) * P.er k x‖ * ‖H1.f (ζ:H1) x‖ +
            ‖κ * yA P β x * P.er1 k x‖ * ‖H1.f (ζ:H1) x‖ +
            ‖σ * ((P.b * x * P.rho x - P.F x : ℝ) : ℂ) * qb β x * P.er k x‖ * ‖H1.f (ζ:H1) x‖ := by ring
        _ ≤ ‖κ‖ * (Kr c C * KL / c * a * R1) * E * (√x * N) +
            (‖κ‖ * ((1 + Kr c C) * KL / c * a * R1) * E * (√x * N) +
          ‖κ‖ * A2 * ((√k)⁻¹ * N) * (P.er1 k x ^ 2 / (2 * E) + E * (1 + x ^ 2)⁻¹)) +
            ‖σ‖ * (A3 * x ^ 2 * R2) * E * (√x * N) := by gcongr
        _ = G x := by
            simp only [G]
            rw [← s1, ← s2, hA1, hR1, hR2]; ring
    · simp only [G]
      have g1' : IntegrableOn (fun x : ℝ => (‖κ‖ * N * E * A1 * a) * (x ^ ((1/2) : ℝ) / (1 + a * x ^ 2) ^ 1) +
        (‖σ‖ * N * E * A3) * (x ^ ((5/2) : ℝ) / (1 + a * x ^ 2) ^ 2)) (Ioi 0) :=
        (i1.const_mul _).add (i2.const_mul _)
      have g2' : IntegrableOn (fun x : ℝ => (‖κ‖ * N * A2 * (√k)⁻¹ / (2 * E)) * P.er1 k x ^ 2 +
        (‖κ‖ * N * A2 * (√k)⁻¹ * E) * (1 + x ^ 2)⁻¹) (Ioi 0) := (hd2.1.const_mul _).add (i3.const_mul _)
      rw [integral_add g1' g2',
        integral_add (i1.const_mul _) (i2.const_mul _),
        integral_add (hd2.1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul, l3]
      have r1 : a * a ^ (-((1/2 : ℝ) + 1) / 2) = a ^ ((1/4) : ℝ) := by
        nth_rewrite 1 [← Real.rpow_one a]
        rw [← Real.rpow_add ha0]; norm_num
      have r2 : a ^ (-((5/2 : ℝ) + 1) / 2) = a ^ (-(7/4) : ℝ) := by norm_num
      rw [r2] at l2
      calc _ ≤ ‖κ‖ * N * E * A1 * a * (J1 * a ^ (-((1/2 : ℝ) + 1) / 2)) +
            ‖σ‖ * N * E * A3 * (J2 * a ^ (-(7/4) : ℝ)) +
            (‖κ‖ * N * A2 * (√k)⁻¹ / (2 * E) * E ^ 2 + ‖κ‖ * N * A2 * (√k)⁻¹ * E * (Real.pi / 2)) := by
            gcongr; exact hd2.2
        _ = N * E * (‖κ‖ * (A1 * J1 * (a * a ^ (-((1/2 : ℝ) + 1) / 2))) + ‖σ‖ * (A3 * J2 * a ^ (-(7/4) : ℝ)) +
            ‖κ‖ * (A2 * ((1 + Real.pi) / 2) * (√k)⁻¹)) := by field_simp
        _ ≤ _ := by
            rw [r1]
            have := Real.pi_pos
            gcongr; linarith
  -- assemble
  have f1 : ‖κ * ⟪H1.d (ζ:H1), g1⟫‖ ≤ ‖κ‖ * (N * ‖g1‖) := by
    rw [norm_mul]; gcongr
    exact (norm_inner_le_norm _ _).trans (by gcongr; exact d_le_nk k ζ)
  have f2 : ‖κ * ((k:ℂ) ^ 2 * ⟪H1.toL2 (ζ:H1), H1.toL2 ξ⟫)‖ ≤ ‖κ‖ * (kb * (N * ‖H1.toL2 ξ‖)) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc k ^ 2 * ‖⟪H1.toL2 (ζ:H1), H1.toL2 ξ⟫‖ ≤ k ^ 2 * (‖H1.toL2 (ζ:H1)‖ * ‖H1.toL2 ξ‖) := by
          gcongr; exact norm_inner_le_norm _ _
      _ = k * ((k * ‖H1.toL2 (ζ:H1)‖) * ‖H1.toL2 ξ‖) := by ring
      _ ≤ kb * (N * ‖H1.toL2 ξ‖) := by gcongr; exact L2_le_nk hk _
  have hsn := norm_nonneg σ
  have hkn := norm_nonneg κ
  have hsi : 0 ≤ (√k)⁻¹ := by positivity
  have h74 : 0 ≤ a ^ (-(7/4) : ℝ) := by positivity
  have h14 : 0 ≤ a ^ ((1/4) : ℝ) := by positivity
  have hpi := Real.pi_pos
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  set U := a ^ ((1/4) : ℝ) + (√k)⁻¹ with hU
  have hU0 : 0 ≤ U := by positivity
  calc _ ≤ ‖κ‖ * (N * (E * ((2 * A2 + A4 / c + A2 * S) * U))) +
        ‖κ‖ * (kb * (N * (E * ((A4 / c + A2) * U)))) +
        N * E * (‖κ‖ * (A1 * J1 * U) + ‖σ‖ * (A3 * J2 * a ^ (-(7/4) : ℝ)) +
          ‖κ‖ * (A2 * (1 + Real.pi) * U)) := by
        gcongr
        · exact f1.trans (by gcongr)
        · exact f2.trans (by gcongr)
        · refine hT3.trans ?_
          gcongr
          · rw [hU]; linarith
          · rw [hU]; linarith
    _ = N * E * (‖κ‖ * U * (A1 * J1 + A2 * (1 + Real.pi) + (2 * A2 + A4 / c + A2 * S) +
          kb * (A4 / c + A2)) + ‖σ‖ * a ^ (-(7/4) : ℝ) * (A3 * J2)) := by ring
    _ ≤ N * E * (‖κ‖ * U * (A1 * J1 + A2 * (1 + Real.pi) + A3 * J2 + (2 * A2 + A4 / c + A2 * S) +
          kb * (A4 / c + A2)) + ‖σ‖ * a ^ (-(7/4) : ℝ) * (A1 * J1 + A2 * (1 + Real.pi) + A3 * J2 +
          (2 * A2 + A4 / c + A2 * S) + kb * (A4 / c + A2))) := by
        have w1 : 0 ≤ A1 * J1 + A2 * (1 + Real.pi) + (2 * A2 + A4 / c + A2 * S) +
          kb * (A4 / c + A2) := by positivity
        have w2 : 0 ≤ A3 * J2 := by positivity
        have w3 := mul_nonneg hkn hU0
        have w4 := mul_nonneg hsn h74
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (by linarith) w3)
          (mul_le_mul_of_nonneg_left (by linarith) w4)) (by positivity)
    _ = _ := by ring

end

end Tearing
