import Tearing.WL13
import Tearing.CFV

/-! # Whole line, constant-flux regime: residual of the trial pair -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- half-line pairs as sides of line pairs -/
def HS.of (U : HH) : HS := HS.mk (HH.p1 U) (HH.x U)

theorem wS_of (P : Prof c C) (U : HH) : wS P (HS.of U) = wL P U := rfl

theorem EmS_of (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ : ℝ) (U W : HH) :
    ⟪HS.of W, EmS P k m κ (HS.of U)⟫ = ⟪W, Em P k m κ U⟫ := by
  rw [inner_EmS, inner_Em, wS_of, wS_of]; rfl

/-! ### The part of the residual seen by `ζ(0)` -/

variable {P : Prof c C} {kb k E σ κ a : ℝ}

def phiE (ha : 0 < a) : H1 := H1.expE (Real.sqrt_pos.2 ha)

theorem phiE_d (ha : 0 < a) : (H1.d (phiE ha) : ℝ → ℂ) =ᵐ[μp] fun x => ((-√a * Real.exp (-(√a * x)) : ℝ) : ℂ) := by
  unfold phiE H1.expE; exact H1.mk_d

theorem phiE_zero (ha : 0 < a) : H1.f (phiE ha) 0 = 1 := by rw [phiE, H1.expE_f _ le_rfl]; simp

theorem phiE_nk (ha : 1 ≤ a) {k : ℝ} (hkb : k ^ 2 ≤ kb) : nk2 k (phiE (one_pos.trans_le ha)) ≤ (1 + kb) * √a := by
  have ha0 : 0 < a := one_pos.trans_le ha
  have hs : 0 < √a := Real.sqrt_pos.2 ha0
  have hs1 : 1 ≤ √a := Real.one_le_sqrt.2 ha
  obtain ⟨i1, e1⟩ := exp_sq_int (μ := 2 * √a) (by positivity)
  have hd : ‖H1.d (phiE ha0)‖ ^ 2 ≤ a * (1 / (2 * √a)) := by
    rw [L2.norm_sq, ← e1, ← integral_const_mul]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [phiE_d ha0] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq, Real.sq_sqrt ha0.le, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have ht : ‖H1.toL2 (phiE ha0)‖ ^ 2 ≤ 1 / (2 * √a) := by
    rw [L2.norm_sq, ← e1]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [H1.ae_eq (phiE ha0), ae_μp_pos] with x hx hx0
    rw [hx, phiE, H1.expE_f _ (le_of_lt hx0), Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hkb0 : 0 ≤ kb := (sq_nonneg k).trans hkb
  have e2 : a * (1 / (2 * √a)) = √a / 2 := by nth_rewrite 1 [← Real.mul_self_sqrt ha0.le]; field_simp
  have e3 : 1 / (2 * √a) ≤ √a := by rw [div_le_iff₀ (by positivity)]; nlinarith
  unfold nk2
  calc _ ≤ √a / 2 + kb * √a := by
        rw [← e2]; gcongr; exact ht.trans e3
    _ ≤ _ := by nlinarith

/-- the residual on the test pair `(0, φ)` -/
def Rph (P : Prof c C) (h : CFP P kb k E σ κ a) (m : ℝ → ℝ) : ℂ :=
  κ * ipk k (HH.x (Ua P h)) (phiE h.a0) - ⟪mulL P.F (H1.toL2 (phiE h.a0)), mulL m (wL P (Ua P h))⟫

theorem sub_mem_phi (h : 0 < a) (ζ : H1) : ζ - H1.f ζ 0 • phiE h ∈ H10 := by
  rw [mem_H10, H1.f_sub, H1.f_smul, phiE_zero]; ring

/-- the test pair with the value `ζ(0)` removed -/
def Wt0 (h : 0 < a) (W : HS) (hW : H1.f (HS.p W) 0 = 0) : HH := HH.mk (HS.p W) ⟨_, sub_mem_phi h (HS.x W)⟩

theorem res_split (P : Prof c C) (h : CFP P kb k E σ κ a) (m : ℝ → ℝ) (W : HS) (hW : H1.f (HS.p W) 0 = 0) :
    ⟪W, EmS P k m κ (HS.of (Ua P h))⟫ = ⟪Wt0 h.a0 W hW, Em P k m κ (Ua P h)⟫ + conj (H1.f (HS.x W) 0) * Rph P h m := by
  rw [inner_EmS, inner_Em, wS_of]
  have e1 : HS.x W = HH.x (Wt0 h.a0 W hW) + H1.f (HS.x W) 0 • phiE h.a0 := by
    change _ = (HS.x W - H1.f (HS.x W) 0 • phiE h.a0) + _; rw [sub_add_cancel]
  have e2 : wS P W = wL P (Wt0 h.a0 W hW) - H1.f (HS.x W) 0 • mulL P.F (H1.toL2 (phiE h.a0)) := by
    have : wS P W = H1.toL2 (HS.p W) - mulL P.F (H1.toL2 (HS.x W)) := rfl
    rw [this]; nth_rewrite 1 [e1]
    rw [map_add, map_smul, map_add, map_smul]
    have : wL P (Wt0 h.a0 W hW) = H1.toL2 (HS.p W) - mulL P.F (H1.toL2 (HH.x (Wt0 h.a0 W hW))) := rfl
    rw [this]; abel
  have e3 : HS.p W = HH.p1 (Wt0 h.a0 W hW) := rfl
  have e4 : HS.x (HS.of (Ua P h)) = HH.x (Ua P h) := rfl
  have e5 : HS.p (HS.of (Ua P h)) = HH.p1 (Ua P h) := rfl
  rw [e2, inner_sub_left, inner_smul_left, e4, e5]
  nth_rewrite 2 [e1]
  rw [ipk_add_right, ipk_smul_right, Rph, e3]
  ring

/-- common leading part of `Rph` -/
def Rcm (b σ κ a : ℝ) : ℂ :=
  (κ * ∫ x in Ioi (0:ℝ), ((-√a * Real.exp (-(√a * x)) : ℝ) : ℂ) * (Vb' a x / b)) - σ * b * ∫ x in Ioi (0:ℝ), ((x * Real.exp (-(√a * x)) : ℝ) : ℂ) * qb a x

/-- pointwise bounds for the trial displacement -/
theorem xiA_pt (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 0 < K ∧ ∀ (P : Prof c C) (kb k E σ κ a : ℝ) (h : CFP P kb k E σ κ a),
    (∀ᵐ x ∂μp, ‖H1.d (HH.x (Ua P h)) x - Vb' a x / P.b‖ ≤ K * (E * √a)) ∧
    ∀ᵐ x ∂μp, ‖H1.toL2 (HH.x (Ua P h)) x‖ ≤ K * (E * √a) := by
  have hKL := KL_pos
  have hC0 : 0 < C := by linarith
  have hKr : 0 < Kr c C := by unfold Kr; positivity
  set R := KL + Kr c C * KL with hR
  have hR0 : 0 < R := by positivity
  refine ⟨(3 * Kr c C * KL + KL + 3 * R) / c, by positivity, fun P kb k E σ κ a h => ?_⟩
  have ha0 := h.a0; have ha1 := h.a1; have hE1 := h.hE.E1; have hE0 := h.E0; have hk := h.hk
  have hSec := sec_real ha0
  have hna : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hs : 0 < √a := Real.sqrt_pos.2 ha0
  have hs1 : 1 ≤ √a := Real.one_le_sqrt.2 ha1
  have hs2 : √a * √a = a := Real.mul_self_sqrt ha0.le
  have hb := P.b_pos
  have hbc : (P.b)⁻¹ ≤ c⁻¹ := inv_anti₀ hc P.b_ge
  -- layer functions
  have L1 : ∀ x > 0, ‖Vb a x‖ ≤ KL * √a := fun x hx => by
    obtain ⟨-, -, h3, h4⟩ := layer_bounds hSec x
    rw [abs_of_pos hx] at h3 h4; rw [hna] at h3
    rcases le_total (√a * x) 1 with h1 | h1
    · calc _ ≤ KL * a * x := h3
        _ = KL * √a * (√a * x) := by nth_rewrite 1 [← hs2]; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) h1
    · calc _ ≤ (√a * x) * ‖Vb a x‖ := le_mul_of_one_le_left (norm_nonneg _) h1
        _ = √a * (x * ‖Vb a x‖) := by ring
        _ ≤ √a * KL := by gcongr
        _ = _ := by ring
  have L2' : ∀ x > 0, x * ‖Vb' a x‖ ≤ KL * √a := fun x hx => by
    have h2 := (layer_bounds hSec x).2.1
    rw [hna] at h2
    have h3 : 2 * (√a * x) ≤ 1 + a * x ^ 2 := by
      have : a * x ^ 2 = (√a * x) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha0.le]
      rw [this]; nlinarith [sq_nonneg (√a * x - 1)]
    have h4 : √a * (x * ‖Vb' a x‖) ≤ √a * (KL * √a) := by
      have := norm_nonneg (Vb' a x)
      calc _ = (√a * x) * ‖Vb' a x‖ := by ring
        _ ≤ (1 + a * x ^ 2) * ‖Vb' a x‖ := by gcongr; have : 0 ≤ √a * x := by positivity
                                              linarith
        _ ≤ KL * a := h2
        _ = _ := by nth_rewrite 1 [← hs2]; ring
    exact le_of_mul_le_mul_left h4 hs
  have L3 : ∀ x > 0, x * ‖Vb a x‖ ≤ KL := fun x hx => by
    have := (layer_bounds hSec x).2.2.2; rwa [abs_of_pos hx] at this
  have hnA : ∀ x > 0, ‖nA P a x‖ ≤ R * √a / c := fun x hx => by
    apply div_b_le P (by positivity)
    rw [norm_mul]
    calc _ ≤ (1 + Kr c C * x) * ‖Vb a x‖ := by gcongr; exact rho_abs P hx.le
      _ = ‖Vb a x‖ + Kr c C * (x * ‖Vb a x‖) := by ring
      _ ≤ KL * √a + Kr c C * KL := by gcongr; exacts [L1 x hx, L3 x hx]
      _ ≤ _ := by rw [hR]; nlinarith [mul_pos hKr hKL]
  have hE' : 1 ≤ E * √a := by nlinarith
  constructor
  · have r : (H1.d (HH.x (Ua P h)) : ℝ → ℂ) =ᵐ[μp] fun x => nA' P a x * H1.f (P.e k) x + nA P a x * H1.d (P.e k) x := mulHC_d (nA_C1 P hSec) (P.e k)
    filter_upwards [r, P.d_e hk, ae_μp_pos] with x a1 a2 hx
    have hx : 0 < x := hx
    rw [a1, a2, P.f_e hk hx.le]
    have he := h.hE.e_le x hx.le
    have he1 := h.hE.e1_le x hx.le
    have hes := h.hE.e_sub hk hx.le
    have e : nA' P a x * (P.er k x : ℂ) + nA P a x * (P.er1 k x : ℂ) - Vb' a x / P.b =
        ((P.rho' x : ℂ) * Vb a x * P.er k x + ((P.rho x - 1 : ℝ) : ℂ) * Vb' a x * P.er k x + Vb' a x * ((P.er k x - 1 : ℝ) : ℂ)) / P.b + nA P a x * (P.er1 k x : ℂ) := by
      unfold nA'; push_cast; ring
    rw [e]
    have t1 : ‖(P.rho' x : ℂ) * Vb a x * P.er k x + ((P.rho x - 1 : ℝ) : ℂ) * Vb' a x * P.er k x + Vb' a x * ((P.er k x - 1 : ℝ) : ℂ)‖ ≤
        (2 * Kr c C * KL + KL) * (E * √a) := by
      refine norm_add₃_le.trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have v0 := norm_nonneg (Vb a x); have v1 := norm_nonneg (Vb' a x)
      calc _ ≤ (Kr c C * x) * ‖Vb a x‖ * E + (Kr c C * x) * ‖Vb' a x‖ * E + ‖Vb' a x‖ * (E * x) := by
            gcongr
            · exact (P.rho'_le x hx.le).1
            · exact (P.rho_sub x hx.le).2
        _ = Kr c C * (x * ‖Vb a x‖) * E + Kr c C * (x * ‖Vb' a x‖) * E + (x * ‖Vb' a x‖) * E := by ring
        _ ≤ Kr c C * KL * E + Kr c C * (KL * √a) * E + (KL * √a) * E := by
            have w1 := L3 x hx; have w2 := L2' x hx
            exact add_le_add (add_le_add (by gcongr) (by gcongr)) (by gcongr)
        _ ≤ Kr c C * KL * (E * √a) + Kr c C * (KL * √a) * E + (KL * √a) * E := by gcongr; nlinarith
        _ = _ := by ring
    refine (norm_add_le _ _).trans ((add_le_add (div_b_le P (by positivity) t1) (le_refl _)).trans ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ (2 * Kr c C * KL + KL) * (E * √a) / c + R * √a / c * E := by gcongr; exact hnA x hx
      _ = (2 * Kr c C * KL + KL + R) / c * (E * √a) := by ring
      _ ≤ _ := by gcongr <;> linarith [mul_pos hKr hKL]
  · filter_upwards [H1.ae_eq (HH.x (Ua P h)), ae_μp_pos] with x a1 hx
    have hx : 0 < x := hx
    have e : H1.f (HH.x (Ua P h)) x = nA P a x * H1.f (P.e k) x := xiA_f P hSec k hx.le
    rw [a1, e, P.f_e hk hx.le, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ R * √a / c * E := by gcongr; exacts [hnA x hx, h.hE.e_le x hx.le]
      _ = R / c * (E * √a) := by ring
      _ ≤ _ := by gcongr; linarith [mul_pos hKr hKL]

theorem exp_L1 {μ : ℝ} (hμ : 0 < μ) {f : ℝ → ℂ} {B : ℝ} (hf : ∀ᵐ x ∂μp, ‖f x‖ ≤ B * Real.exp (-(μ * x))) : ‖∫ x in Ioi (0:ℝ), f x‖ ≤ B / μ := by
  obtain ⟨i1, e1⟩ := exp_sq_int hμ
  refine (norm_integral_le_of_norm_le (i1.const_mul B) hf).trans (le_of_eq ?_)
  rw [integral_const_mul, e1]; ring

theorem int_exp_L2 {μ : ℝ} (hμ : 0 < μ) (g : L2) : IntegrableOn (fun x => ((Real.exp (-(μ * x)) : ℝ) : ℂ) * g x) (Ioi 0) := by
  have h := L2.integrable_inner (𝕜 := ℂ) (H1.toL2 (H1.expE hμ)) g
  refine h.congr ?_
  filter_upwards [H1.ae_eq (H1.expE hμ), ae_μp_pos] with x a hx
  rw [a, H1.expE_f _ (le_of_lt hx), RCLike.inner_apply, Complex.conj_ofReal]; ring

set_option maxHeartbeats 1000000 in
/-- `Rph` depends on the side only through small terms -/
theorem Rph_val (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {M0 : ℝ} (hM0 : 0 ≤ M0) : ∃ K, 0 < K ∧
    ∀ (P : Prof c C) (k E σ κ a : ℝ) (h : CFP P kb k E σ κ a) (m : ℝ → ℝ), BddM m →
      (∀ x > 0, |m x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) →
      ‖Rph P h m - Rcm P.b σ κ a‖ ≤ K * (σ * E * a ^ (-(3/2):ℝ) + a ^ (-1:ℝ) + σ * a ^ (-(11/8):ℝ)) := by
  obtain ⟨K1, hK1, h1⟩ := xiA_pt hc hC
  obtain ⟨K3, hK3, h3⟩ := qe_six
  have hC0 : 0 < C := by linarith
  set A := C ^ 2 + 2 * C with hA
  have hA0 : 0 < A := by positivity
  refine ⟨C ^ 2 * K1 * (1 + kb ^ 2) + K3 * (A + C) + K3 * (C * M0) + 1, by positivity, fun P k E σ κ a h m hm hms => ?_⟩
  obtain ⟨b1, b2⟩ := h1 P kb k E σ κ a h
  have hk := h.hk; have ha0 := h.a0; have ha1 := h.a1; have hσ0 : 0 < σ := one_pos.trans_le h.hσ
  have hE0 := h.E0; have hE1 := h.hE.E1; have hb := P.b_pos; have hbC := P.b_le
  have hSec := sec_real ha0
  have hna : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hs : 0 < √a := Real.sqrt_pos.2 ha0
  have hs1 : 1 ≤ √a := Real.one_le_sqrt.2 ha1
  set wa := wL P (Ua P h) with hwa
  set φ : ℝ → ℝ := fun x => Real.exp (-(√a * x)) with hφ
  have hφ1 : ∀ x > 0, φ x ≤ 1 := fun x hx => Real.exp_le_one_iff.2 (by have := mul_pos hs hx; linarith)
  have hφ0 : ∀ x, 0 < φ x := fun x => Real.exp_pos _
  have rd : (H1.d (phiE ha0) : ℝ → ℂ) =ᵐ[μp] fun x => ((-√a * φ x : ℝ) : ℂ) := phiE_d ha0
  have rt : (H1.toL2 (phiE ha0) : ℝ → ℂ) =ᵐ[μp] fun x => (φ x : ℂ) := by
    filter_upwards [H1.ae_eq (phiE ha0), ae_μp_pos] with x hx hx0
    rw [hx, phiE, H1.expE_f _ (le_of_lt hx0)]
  -- kinetic part
  have i1 : IntegrableOn (fun x => ((-√a * φ x : ℝ) : ℂ) * H1.d (HH.x (Ua P h)) x) (Ioi 0) := by
    have := (int_exp_L2 hs (H1.d (HH.x (Ua P h)))).const_mul (-√a : ℂ)
    refine this.congr (Eventually.of_forall fun x => ?_); simp only [hφ]; push_cast; ring
  have i1' : IntegrableOn (fun x => ((-√a * φ x : ℝ) : ℂ) * (Vb' a x / P.b)) (Ioi 0) := by
    obtain ⟨j1, -⟩ := exp_sq_int hs
    have hKL := KL_pos
    refine Integrable.mono' (j1.const_mul (√a * (KL * a / P.b))) ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have := Vb'_continuous (a:ℂ)
      simp only [hφ]; fun_prop
    · refine Eventually.of_forall fun x => ?_
      have h2 := (layer_bounds hSec x).2.1
      rw [hna] at h2
      have h3 : ‖Vb' a x‖ ≤ KL * a := le_trans (le_mul_of_one_le_left (norm_nonneg _) (by have : 0 ≤ a * x ^ 2 := by positivity
                                                                                          linarith)) h2
      rw [norm_mul, norm_div, P.norm_b, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hs, abs_of_pos (hφ0 x)]
      calc _ ≤ √a * φ x * (KL * a / P.b) := by gcongr
        _ = _ := by simp only [hφ]; ring
  have k1 : ‖⟪H1.d (phiE ha0), H1.d (HH.x (Ua P h))⟫ - ∫ x in Ioi (0:ℝ), ((-√a * φ x : ℝ) : ℂ) * (Vb' a x / P.b)‖ ≤ K1 * (E * √a) := by
    have e : ⟪H1.d (phiE ha0), H1.d (HH.x (Ua P h))⟫ = ∫ x in Ioi (0:ℝ), ((-√a * φ x : ℝ) : ℂ) * H1.d (HH.x (Ua P h)) x := by
      rw [L2.inner_eq]; apply integral_congr_ae; filter_upwards [rd] with x hx; rw [hx, Complex.conj_ofReal]; ring
    rw [e, ← integral_sub i1 i1']
    refine (exp_L1 hs (B := √a * (K1 * (E * √a))) ?_).trans (le_of_eq (by field_simp))
    filter_upwards [b1] with x hx
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hs, abs_of_pos (hφ0 x)]
    calc _ ≤ √a * φ x * (K1 * (E * √a)) := by gcongr
      _ = _ := by simp only [hφ]; ring
  have k2 : ‖⟪H1.toL2 (phiE ha0), H1.toL2 (HH.x (Ua P h))⟫‖ ≤ K1 * (E * √a) := by
    have e : ⟪H1.toL2 (phiE ha0), H1.toL2 (HH.x (Ua P h))⟫ = ∫ x in Ioi (0:ℝ), (φ x : ℂ) * H1.toL2 (HH.x (Ua P h)) x := by
      rw [L2.inner_eq]; apply integral_congr_ae; filter_upwards [rt] with x hx; rw [hx, Complex.conj_ofReal]; ring
    rw [e]
    refine (exp_L1 hs (B := K1 * (E * √a)) ?_).trans ?_
    · filter_upwards [b2] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hφ0 x), mul_comm]
      exact mul_le_mul_of_nonneg_right hx (hφ0 x).le
    · exact div_le_self (by positivity) hs1
  -- the slip part
  have k3 : ‖⟪mulL P.F (H1.toL2 (phiE ha0)), mulL m wa⟫ - σ * P.b * ∫ x in Ioi (0:ℝ), ((x * φ x : ℝ) : ℂ) * qb a x‖ ≤
      K3 * (C * M0 * a ^ (-1:ℝ) + (σ * (A + C) * E * a ^ (-(1/8):ℝ) + C * M0 * σ) * a ^ (-(11/8):ℝ)) := by
    have e : ⟪mulL P.F (H1.toL2 (phiE ha0)), mulL m wa⟫ = ∫ x in Ioi (0:ℝ), ((P.F x * φ x : ℝ) : ℂ) * mulL m wa x := by
      rw [L2.inner_eq]; apply integral_congr_ae
      filter_upwards [rt, mulL_ae P.bddF (H1.toL2 (phiE ha0))] with x hx hx2
      rw [hx2, hx, ← Complex.ofReal_mul, Complex.conj_ofReal]; ring
    have j1 : IntegrableOn (fun x => ((P.F x * φ x : ℝ) : ℂ) * mulL m wa x) (Ioi 0) := by
      have := L2.integrable_inner (𝕜 := ℂ) (mulL P.F (H1.toL2 (phiE ha0))) (mulL m wa)
      refine this.congr ?_
      filter_upwards [rt, mulL_ae P.bddF (H1.toL2 (phiE ha0))] with x hx hx2
      rw [hx2, hx, RCLike.inner_apply, ← Complex.ofReal_mul, Complex.conj_ofReal]; ring
    have j2 : IntegrableOn (fun x => (σ * P.b : ℂ) * (((x * φ x : ℝ) : ℂ) * qb a x)) (Ioi 0) := by
      have hKL := KL_pos
      have hq : ∀ x, ‖qb a x‖ ≤ KL := fun x => by
        have := qb_le hSec x
        refine this.trans (mul_le_of_le_one_right hKL.le ?_)
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by have : 0 ≤ ‖(a:ℂ)‖ * x ^ 2 := by positivity
                                                               linarith)
      have j3 : IntegrableOn (fun x : ℝ => x * φ x) (Ioi 0) := by
        have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := √a) (by norm_num) one_pos hs
        refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
        simp only [Real.rpow_one, hφ]; congr 2; ring
      have : IntegrableOn (fun x => ((x * φ x : ℝ) : ℂ) * qb a x) (Ioi 0) := by
        refine Integrable.mono' (j3.const_mul KL) ?_ ?_
        · refine Continuous.aestronglyMeasurable ?_
          have := qb_continuous (a:ℂ)
          simp only [hφ]; fun_prop
        · filter_upwards [ae_μp_pos] with x hx
          have hx : 0 < x := hx
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hx.le (hφ0 x).le), mul_comm]
          exact mul_le_mul_of_nonneg_right (hq x) (mul_nonneg hx.le (hφ0 x).le)
      exact this.const_mul _
    rw [e, ← integral_const_mul, ← integral_sub j1 j2]
    have := h3 a E hSec hE0.le (by rw [hna]; exact h.Ea)
      (fun x => ((P.F x * φ x : ℝ) : ℂ) * mulL m wa x - (σ * P.b : ℂ) * (((x * φ x : ℝ) : ℂ) * qb a x)) 0 0 (C * M0) 0 0
      (σ * (A + C) * E * a ^ (-(1/8):ℝ) + C * M0 * σ) le_rfl le_rfl (by positivity) le_rfl le_rfl (by positivity)
      (by
        filter_upwards [mulL_ae hm wa, wUa h, ae_μp_pos] with x a1 a2 hx
        have hx : 0 < x := hx
        rw [a1, hwa, a2]
        have e1 : ((P.F x * φ x : ℝ) : ℂ) * ((m x : ℂ) * (qb a x * P.er k x)) - (σ * P.b : ℂ) * (((x * φ x : ℝ) : ℂ) * qb a x) =
            ((φ x * (σ * (P.F x - P.b * x) * P.er k x + σ * P.b * x * (P.er k x - 1) + P.F x * (m x - σ) * P.er k x) : ℝ) : ℂ) * qb a x := by
          push_cast; ring
        rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hφ0 x)]
        have hes := h.hE.e_sub hk hx.le
        have hea : |P.er k x| ≤ 1 + E * x := by
          have h2 := abs_sub_abs_le_abs_sub (P.er k x) 1
          rw [abs_one] at h2; linarith
        have f1 : |P.F x - P.b * x| ≤ A * x ^ 2 := by
          rcases le_total x 1 with hx1 | hx1
          · have := P.F_sub_le hx.le
            have h3 : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one hx.le hx1 (by norm_num)
            calc _ ≤ C ^ 2 * x ^ 3 := this
              _ ≤ C ^ 2 * x ^ 2 := by gcongr
              _ ≤ _ := by gcongr; linarith
          · have h4 := P.F_le_mul hx.le
            have h5 := P.F_nonneg hx.le
            have h3 : |P.F x - P.b * x| ≤ 2 * C * x := by
              rw [abs_le]; constructor <;> nlinarith
            calc _ ≤ 2 * C * x := h3
              _ ≤ 2 * C * x ^ 2 := by gcongr; nlinarith
              _ ≤ _ := by gcongr; nlinarith [sq_nonneg C]
        have f2 : φ x * x ^ 2 ≤ a ^ (-(1/8):ℝ) * x ^ (7/4:ℝ) := by
          have g1 : φ x * x ^ (1/4:ℝ) ≤ a ^ (-(1/8):ℝ) := by
            have g2 : (√a * x) ^ (1/4:ℝ) * φ x ≤ 1 := by
              have hy : 0 < √a * x := by positivity
              have : (√a * x) ^ (1/4:ℝ) ≤ Real.exp (√a * x) := by
                rcases le_total (√a * x) 1 with h6 | h6
                · exact (Real.rpow_le_one hy.le h6 (by norm_num)).trans (Real.one_le_exp hy.le)
                · calc _ ≤ (√a * x) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le h6 (by norm_num)
                    _ = √a * x := Real.rpow_one _
                    _ ≤ _ := by have := Real.add_one_le_exp (√a * x); linarith
              calc _ ≤ Real.exp (√a * x) * φ x := by gcongr
                _ = 1 := by simp only [hφ]; rw [← Real.exp_add]; simp
            rw [Real.mul_rpow hs.le hx.le, Real.sqrt_eq_rpow, ← Real.rpow_mul ha0.le] at g2
            have g3 : a ^ (-(1/8):ℝ) * a ^ ((1/2:ℝ) * (1/4)) = 1 := by rw [← Real.rpow_add ha0]; norm_num
            calc φ x * x ^ (1/4:ℝ) = a ^ (-(1/8):ℝ) * (a ^ ((1/2:ℝ) * (1/4)) * x ^ (1/4:ℝ) * φ x) := by
                  rw [show a ^ (-(1/8):ℝ) * (a ^ ((1/2:ℝ) * (1/4)) * x ^ (1/4:ℝ) * φ x) = (a ^ (-(1/8):ℝ) * a ^ ((1/2:ℝ) * (1/4))) * (x ^ (1/4:ℝ) * φ x) by ring, g3]; ring
              _ ≤ _ := mul_le_of_le_one_right (by positivity) g2
          have g4 : x ^ 2 = x ^ (1/4:ℝ) * x ^ (7/4:ℝ) := by rw [← Real.rpow_add hx, ← Real.rpow_two]; norm_num
          rw [g4, ← mul_assoc]; gcongr
        have f3 : |σ * (P.F x - P.b * x) * P.er k x + σ * P.b * x * (P.er k x - 1) + P.F x * (m x - σ) * P.er k x| ≤
            (σ * (A + C) * E * x ^ 2 + C * x * (M0 * (1 + σ * x ^ (3/4:ℝ)))) * (1 + E * x) := by
          refine (abs_add_three _ _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hσ0, abs_of_pos hb, abs_of_pos hx, abs_of_nonneg (P.F_nonneg hx.le)]
          have hEx : 1 ≤ 1 + E * x := by have := mul_pos hE0 hx; linarith
          calc _ ≤ σ * (A * x ^ 2) * (1 + E * x) + σ * C * x * (E * x) + (C * x) * (M0 * (1 + σ * x ^ (3/4:ℝ))) * (1 + E * x) := by
                gcongr
                · exact P.F_le_mul hx.le
                · exact hms x hx
            _ ≤ σ * (A * x ^ 2) * E * (1 + E * x) + σ * C * x * (E * x) * (1 + E * x) + (C * x) * (M0 * (1 + σ * x ^ (3/4:ℝ))) * (1 + E * x) := by
                have z1 : σ * (A * x ^ 2) ≤ σ * (A * x ^ 2) * E := le_mul_of_one_le_right (by positivity) hE1
                have z2 : σ * C * x * (E * x) ≤ σ * C * x * (E * x) * (1 + E * x) := le_mul_of_one_le_right (by positivity) hEx
                gcongr
            _ = _ := by ring
        have f4 : x ^ (7/4:ℝ) = x * x ^ (3/4:ℝ) := by rw [← Real.rpow_one_add' hx.le (by norm_num)]; norm_num
        calc _ ≤ φ x * ((σ * (A + C) * E * x ^ 2 + C * x * (M0 * (1 + σ * x ^ (3/4:ℝ)))) * (1 + E * x)) * ‖qb a x‖ := by gcongr
          _ = (σ * (A + C) * E * (φ x * x ^ 2) + φ x * (C * x * (M0 * (1 + σ * x ^ (3/4:ℝ))))) * ((1 + E * x) * ‖qb a x‖) := by ring
          _ ≤ (σ * (A + C) * E * (a ^ (-(1/8):ℝ) * x ^ (7/4:ℝ)) + 1 * (C * x * (M0 * (1 + σ * x ^ (3/4:ℝ))))) * ((1 + E * x) * ‖qb a x‖) := by
              gcongr; exact hφ1 x hx
          _ = _ := by rw [f4]; ring)
    rw [hna] at this
    refine this.trans (le_of_eq (by ring))
  -- put together
  have hκ : κ = σ * P.b ^ 2 / a ^ 2 := by rw [eq_div_iff (by positivity)]; exact h.hrel
  have hκ0 := h.hκ
  have hκC : κ * (E * √a) ≤ C ^ 2 * (σ * E * a ^ (-(3/2):ℝ)) := by
    have e : √a / a ^ 2 = a ^ (-(3/2):ℝ) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_two, ← Real.rpow_neg ha0.le, ← Real.rpow_add ha0]; norm_num
    calc _ = P.b ^ 2 * (σ * E * (√a / a ^ 2)) := by rw [hκ]; ring
      _ ≤ _ := by rw [e]; gcongr
  have e : Rph P h m - Rcm P.b σ κ a = κ * (⟪H1.d (phiE ha0), H1.d (HH.x (Ua P h))⟫ - ∫ x in Ioi (0:ℝ), ((-√a * φ x : ℝ) : ℂ) * (Vb' a x / P.b)) +
      κ * (k:ℂ) ^ 2 * ⟪H1.toL2 (phiE ha0), H1.toL2 (HH.x (Ua P h))⟫ -
      (⟪mulL P.F (H1.toL2 (phiE ha0)), mulL m wa⟫ - σ * P.b * ∫ x in Ioi (0:ℝ), ((x * φ x : ℝ) : ℂ) * qb a x) := by
    unfold Rph Rcm ipk; ring
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) k3).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hκ0.le, Real.norm_of_nonneg hk.le]
  have hkk : k ^ 2 ≤ kb ^ 2 := by have := h.hkb; gcongr
  have r1 : a ^ (-(1/8):ℝ) * a ^ (-(11/8):ℝ) = a ^ (-(3/2):ℝ) := by rw [← Real.rpow_add ha0]; norm_num
  set y1 := σ * E * a ^ (-(3/2):ℝ) with hy1
  set y2 := a ^ (-1:ℝ) with hy2
  set y3 := σ * a ^ (-(11/8):ℝ) with hy3
  have y1' : 0 ≤ y1 := by positivity
  have y2' : 0 ≤ y2 := by positivity
  have y3' : 0 ≤ y3 := by positivity
  calc _ ≤ κ * (K1 * (E * √a)) + κ * kb ^ 2 * (K1 * (E * √a)) +
        K3 * (C * M0 * a ^ (-1:ℝ) + (σ * (A + C) * E * a ^ (-(1/8):ℝ) + C * M0 * σ) * a ^ (-(11/8):ℝ)) := by gcongr
    _ = K1 * (1 + kb ^ 2) * (κ * (E * √a)) + K3 * (C * M0 * y2 + (A + C) * (σ * E * (a ^ (-(1/8):ℝ) * a ^ (-(11/8):ℝ))) + C * M0 * y3) := by
        rw [hy2, hy3]; ring
    _ ≤ K1 * (1 + kb ^ 2) * (C ^ 2 * y1) + K3 * (C * M0 * y2 + (A + C) * y1 + C * M0 * y3) := by rw [r1]; gcongr
    _ ≤ _ := by
        have q1 : 0 ≤ K1 * (1 + kb ^ 2) * C ^ 2 := by positivity
        have q2 : 0 ≤ K3 * (A + C) := by positivity
        have q3 : 0 ≤ K3 * (C * M0) := by positivity
        nlinarith [mul_nonneg q1 y2', mul_nonneg q1 y3', mul_nonneg q2 y2', mul_nonneg q2 y3', mul_nonneg q3 y1']

end

end Tearing
