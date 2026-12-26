import Tearing.WL17
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Whole line, small wavenumbers: one-sided estimates -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- Cauchy–Schwarz for `Q_k` on `H¹₀` -/
theorem Qs_cauchy (P : Prof c C) (k : ℝ) (u v : H10) : ‖Qs P k (u:H1) (v:H1)‖ ≤ √(Qr P k u) * √(Qr P k v) := by
  have hQ : ∀ w : H10, 0 ≤ Qr P k w := fun w => le_trans (by positivity) (Qr_ge P k w)
  rw [← Real.sqrt_mul (hQ u)]
  apply Real.le_sqrt_of_sq_le
  set q := Qs P k (u:H1) (v:H1) with hq
  -- `Q(u - t q v) ≥ 0`
  have h : ∀ t : ℝ, 0 ≤ (‖q‖ ^ 2 * Qr P k v) * (t * t) + (-(2 * ‖q‖ ^ 2)) * t + Qr P k u := fun t => by
    have h1 := hQ (u - ((t:ℂ) * q) • v)
    have e : ((Qr P k ((u - ((t:ℂ) * q) • v : H10) : H1) : ℝ) : ℂ) = (((‖q‖ ^ 2 * Qr P k v) * (t * t) + (-(2 * ‖q‖ ^ 2)) * t + Qr P k u : ℝ) : ℂ) := by
      rw [← Qs_self]
      have e1 : ((u - ((t:ℂ) * q) • v : H10) : H1) = (u:H1) + (-((t:ℂ) * q)) • (v:H1) := by
        rw [Submodule.coe_sub, Submodule.coe_smul, neg_smul, sub_eq_add_neg]
      rw [e1]
      simp only [Qs_add_left, Qs_add_right, Qs_smul_left, Qs_smul_right]
      rw [Qs_self, Qs_self, ← Qs_conj P k u v, ← hq]
      have : ((‖q‖ : ℂ)) ^ 2 = q * conj q := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      push_cast; rw [this, map_neg, map_mul, Complex.conj_ofReal]; ring
    rw [Complex.ofReal_injective e] at h1
    exact h1
  have h2 := discrim_le_zero h
  unfold discrim at h2
  by_cases h0 : ‖q‖ = 0
  · rw [h0]; have := mul_nonneg (hQ u) (hQ v); simpa using this
  have h3 : 0 < ‖q‖ ^ 2 := by positivity
  have h4 : ‖q‖ ^ 2 * ‖q‖ ^ 2 ≤ ‖q‖ ^ 2 * (Qr P k u * Qr P k v) := by nlinarith
  exact le_of_mul_le_mul_left h4 h3

/-- `H¹₀` is dense in `L²` -/
theorem dense10 (g : L2) {δ : ℝ} (hδ : 0 < δ) : ∃ h : H10, ‖g - H1.toL2 (h:H1)‖ ≤ δ := by
  have hd := Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := μp) (p := 2) (by norm_num)
  obtain ⟨w, hwg, φ, hw, h1, h2⟩ := Metric.dense_iff.1 hd g (δ / 2) (by positivity)
  have h2' : ContDiff ℝ 1 φ := h2.of_le (by norm_num)
  have m1 : MemLp φ 2 μp := (h2.continuous.memLp_of_hasCompactSupport h1).restrict _
  have m2 : MemLp (deriv φ) 2 μp := ((h2'.continuous_deriv le_rfl).memLp_of_hasCompactSupport h1.deriv).restrict _
  set u : H1 := H1.mk φ (deriv φ) m1 m2 (fun x _ => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (h2'.differentiable (by norm_num) t).hasDerivAt)
      ((h2'.continuous_deriv le_rfl).intervalIntegrable _ _)]; ring) with hu
  have uf : ∀ x, 0 ≤ x → H1.f u x = φ x := fun x hx => H1.mk_f h2.continuous.continuousOn hx
  have uw : H1.toL2 u = w := by
    apply Lp.ext
    filter_upwards [H1.ae_eq u, hw, ae_μp_pos] with x a b hx
    rw [a, uf x (le_of_lt hx), b]
  set M := ‖φ 0‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  set a : ℝ := max 1 ((M ^ 2 * 2 / δ ^ 2) ^ 2) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha0 : 0 < a := by linarith
  have hsa : 0 < √a := Real.sqrt_pos.2 ha0
  have hp : ‖H1.toL2 (phiE ha0)‖ ^ 2 ≤ 1 / (2 * √a) := by
    rw [L2.norm_sq]
    have e : ∫ x in Ioi (0:ℝ), ‖H1.toL2 (phiE ha0) x‖ ^ 2 = ∫ x in Ioi (0:ℝ), Real.exp (-((2 * √a) * x)) := by
      apply integral_congr_ae
      filter_upwards [H1.ae_eq (phiE ha0), ae_μp_pos] with x hx hx0
      rw [hx, phiE, H1.expE_f _ (le_of_lt hx0), Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
      ring_nf
    rw [e, (exp_int (2 * √a) (by positivity) 0).2]
    simp
  refine ⟨⟨u - φ 0 • phiE ha0, ?_⟩, ?_⟩
  · rw [mem_H10, H1.f_sub, H1.f_smul, phiE_zero, uf 0 le_rfl]; ring
  · rw [map_sub, uw, map_smul]
    have e : g - (w - φ 0 • H1.toL2 (phiE ha0)) = (g - w) + φ 0 • H1.toL2 (phiE ha0) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have q1 : ‖g - w‖ ≤ δ / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.1 hwg).le
    have q2 : M * ‖H1.toL2 (phiE ha0)‖ ≤ δ / 2 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      have q3 : M ^ 2 * 2 / δ ^ 2 ≤ √a := by
        apply Real.le_sqrt_of_sq_le; exact le_max_right _ _
      calc _ ≤ M ^ 2 * (1 / (2 * √a)) := by gcongr
        _ = M ^ 2 / 2 / √a := by field_simp
        _ ≤ _ := by
          rw [div_le_iff₀ hsa]
          rw [div_le_iff₀ (by positivity)] at q3
          nlinarith
    linarith

/-- the part of the flux vanishing at the neutral line -/
def chS (P : Prof c C) (W : HS) : H10 :=
  ⟨HS.p W - H1.f (HS.p W) 0 • P.e 1, by rw [mem_H10, H1.f_sub, H1.f_smul, (P.outer one_pos).e0]; ring⟩

/-- the amplitude of the outer displacement -/
def faS (P : Prof c C) (W : HS) : ℂ := H1.f (chS P W : H1) 1 / P.F 1

theorem p_chS (P : Prof c C) (W : HS) : HS.p W = (chS P W : H1) + H1.f (HS.p W) 0 • P.e 1 := by
  change _ = (HS.p W - H1.f (HS.p W) 0 • P.e 1) + _; abel

theorem Q_chS (P : Prof c C) (k : ℝ) (W : HS) : 0 ≤ Qr P k (chS P W) := le_trans (by positivity) (Qr_ge P k _)

theorem chS_q1 (P : Prof c C) (k : ℝ) (W : HS) {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    ‖H1.f (chS P W : H1) x / P.F x - faS P W‖ ≤ 1 / (c * √x) * √(Qr P k (chS P W)) := by
  have hc := P.c_pos
  rw [norm_sub_rev]
  exact quot_diff P (k := k) (chS P W) hx h1 (B := 1 / (c * √x)) (by positivity) (Fint1 P hx h1)

theorem chS_q (P : Prof c C) (k : ℝ) (W : HS) {x : ℝ} (hx : 0 < x) :
    ‖H1.f (chS P W : H1) x - faS P W * P.F x‖ ≤ C / c * (1 + x) * √(Qr P k (chS P W)) := by
  have hc := P.c_pos
  have hC := P.C_pos
  have hF := P.F_pos hx
  have hFc : (P.F x : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
  have e : H1.f (chS P W : H1) x - faS P W * P.F x = P.F x * (H1.f (chS P W : H1) x / P.F x - faS P W) := by field_simp
  have hq := Real.sqrt_nonneg (Qr P k (chS P W))
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hF.le]
  have hs := sqrt_le_one_add hx.le
  rcases le_total x 1 with h1 | h1
  · have hsx : 0 < √x := Real.sqrt_pos.2 hx
    calc _ ≤ C * x * (1 / (c * √x) * √(Qr P k (chS P W))) := by
          gcongr
          · exact P.F_le_mul hx.le
          · exact chS_q1 P k W hx h1
      _ = C / c * (x / √x) * √(Qr P k (chS P W)) := by field_simp
      _ = C / c * √x * √(Qr P k (chS P W)) := by rw [Real.div_sqrt]
      _ ≤ _ := by gcongr
  · have h2 := quot_diff P (k := k) (chS P W) one_pos h1 (B := √(x - 1) / c) (by positivity) (Fint2 P h1)
    have h3 : √(x - 1) ≤ 1 + x := (Real.sqrt_le_sqrt (by linarith)).trans hs
    calc _ ≤ C * (√(x - 1) / c * √(Qr P k (chS P W))) := by
          gcongr
          · exact P.F_le x hx.le
          · exact h2
      _ = C / c * √(x - 1) * √(Qr P k (chS P W)) := by ring
      _ ≤ _ := by gcongr

/-- `⟨e₁, χ⟩ = b f + O(√Q(χ))` -/
theorem e_chS (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ) (W : HS),
    ‖⟪H1.toL2 (P.e 1), H1.toL2 (chS P W : H1)⟫ - faS P W * P.b‖ ≤ K * √(Qr P k (chS P W)) := by
  obtain ⟨K1, hK1, h1⟩ := e1_facts hc hC
  obtain ⟨J, hJ, iJ, lJ⟩ := exp_lin one_pos
  have hC0 : 0 < C := by linarith
  refine ⟨1 + K1 * (C / c) * J, by have : 0 < K1 * (C / c) * J := by positivity
                                   linarith, fun P k W => ?_⟩
  obtain ⟨a1, -, -, -⟩ := h1 P
  obtain ⟨i1, i2⟩ := P.erF_int one_pos
  have hq := Real.sqrt_nonneg (Qr P k (chS P W))
  set q := √(Qr P k (chS P W)) with hqd
  have ii : Integrable (fun x => H1.f (chS P W : H1) x * conj (H1.f (P.e 1) x)) μp := by
    have := L2.integrable_inner (𝕜 := ℂ) (H1.toL2 (P.e 1)) (H1.toL2 (chS P W : H1))
    refine this.congr ?_
    filter_upwards [H1.ae_eq (P.e 1), H1.ae_eq (chS P W : H1)] with x a b
    rw [a, b]; simp [mul_comm]
  have e1 : ⟪H1.toL2 (P.e 1), H1.toL2 (chS P W : H1)⟫ = ∫ x in Ioi (0:ℝ), H1.f (chS P W : H1) x * conj (H1.f (P.e 1) x) := by
    rw [L2.inner_eq]
    apply integral_congr_ae
    filter_upwards [H1.ae_eq (P.e 1), H1.ae_eq (chS P W : H1)] with x a b
    rw [a, b]
  have e2 : faS P W * P.b = ∫ x in Ioi (0:ℝ), faS P W * ((P.er 1 x * P.F x : ℝ) : ℂ) := by
    rw [integral_const_mul, integral_complex_ofReal, ← i2]; push_cast; ring
  have e0 := integral_sub (μ := volume.restrict (Ioi (0:ℝ))) ii (g := fun x => faS P W * ((P.er 1 x * P.F x : ℝ) : ℂ)) (i1.ofReal.const_mul _)
  rw [e1, e2, ← e0]
  have hb : ‖∫ x in Ioi (0:ℝ), (H1.f (chS P W : H1) x * conj (H1.f (P.e 1) x) - faS P W * ((P.er 1 x * P.F x : ℝ) : ℂ))‖ ≤ K1 * (C / c) * q * J := by
    refine int_bound (g := fun x => K1 * (C / c) * q * ((1 + x) ^ 2 * Real.exp (-(1 * x)))) (fun x hx => ?_) (iJ.const_mul _) ?_
    · have e3 : H1.f (chS P W : H1) x * conj (H1.f (P.e 1) x) - faS P W * ((P.er 1 x * P.F x : ℝ) : ℂ) =
          H1.f (P.e 1) x * (H1.f (chS P W : H1) x - faS P W * P.F x) := by
        rw [P.f_e one_pos hx.le, Complex.conj_ofReal]; push_cast; ring
      rw [e3, norm_mul, one_mul]
      calc _ ≤ (K1 * Real.exp (-x)) * (C / c * (1 + x) * q) :=
            mul_le_mul (a1 x hx.le) (chS_q P k W hx) (norm_nonneg _) (by positivity)
        _ ≤ (K1 * Real.exp (-x)) * (C / c * (1 + x) ^ 2 * q) := by gcongr; nlinarith
        _ = _ := by ring
    · rw [integral_const_mul]; gcongr
  refine hb.trans ?_
  nlinarith

/-- `Q(ψ)` against `Q(χ)`, with the outer amplitude -/
theorem Q_side (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ) (W : HS), 0 < k → k ≤ 1 →
    |Qr P k (HS.p W) - Qr P k (chS P W) - 2 * (k ^ 2 - 1) * P.b * (conj (H1.f (HS.p W) 0) * faS P W).re| ≤
      K * (‖H1.f (HS.p W) 0‖ * √(Qr P k (chS P W)) + ‖H1.f (HS.p W) 0‖ ^ 2) := by
  obtain ⟨K1, hK1, h1⟩ := e1_facts hc hC
  obtain ⟨K2, hK2, h2⟩ := e_chS hc hC
  refine ⟨2 * K2 + (K1 + K1 ^ 2), by nlinarith, fun P k W hk hk1 => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := h1 P
  have h2 := h2 P k W
  set χ : H1 := (chS P W : H1) with hχ
  set p := H1.f (HS.p W) 0 with hp
  set q := √(Qr P k χ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hk2 : |k ^ 2 - 1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have hχ0 : H1.f χ 0 = 0 := (chS P W).2
  have c1 : Qs P k χ (P.e 1) = ((k ^ 2 - 1 : ℝ) : ℂ) * ⟪H1.toL2 (P.e 1), H1.toL2 χ⟫ := by
    rw [Qs_change P 1 k, ← Qs_conj, Qs_e P one_pos, hχ0, one_pow]; simp
  have c3 : |Qr P k (P.e 1)| ≤ K1 + K1 ^ 2 := by
    have e1 : ((Qr P k (P.e 1) : ℝ) : ℂ) = ((-P.D 1 + (k ^ 2 - 1) * ‖H1.toL2 (P.e 1)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Qs_self, Qs_change P 1 k, Qs_e P one_pos, (P.outer one_pos).e0, inner_self_eq_norm_sq_to_K]
      push_cast; simp
    rw [Complex.ofReal_injective e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖H1.toL2 (P.e 1)‖)]
    have : |k ^ 2 - 1| * ‖H1.toL2 (P.e 1)‖ ^ 2 ≤ 1 * K1 ^ 2 := by gcongr
    linarith
  have e : Qr P k (HS.p W) = Qr P k χ + 2 * (conj p * Qs P k χ (P.e 1)).re + ‖p‖ ^ 2 * Qr P k (P.e 1) := by
    have e1 : ((Qr P k (HS.p W) : ℝ) : ℂ) = Qr P k χ + (conj p * Qs P k χ (P.e 1) + conj (conj p * Qs P k χ (P.e 1))) +
        ((‖p‖ ^ 2 : ℝ) : ℂ) * Qr P k (P.e 1) := by
      rw [← Qs_self, p_chS P W, ← hχ, ← hp]
      simp only [Qs_add_left, Qs_add_right, Qs_smul_left, Qs_smul_right]
      rw [Qs_self, Qs_self, ← Qs_conj P k χ (P.e 1), map_mul, Complex.conj_conj]
      have : ((‖p‖ ^ 2 : ℝ) : ℂ) = conj p * p := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rw [this]; ring
    rw [Complex.add_conj] at e1
    exact_mod_cast e1
  have e4 : (conj p * Qs P k χ (P.e 1)).re = (k ^ 2 - 1) * P.b * (conj p * faS P W).re +
      (k ^ 2 - 1) * (conj p * (⟪H1.toL2 (P.e 1), H1.toL2 χ⟫ - faS P W * P.b)).re := by
    rw [c1, show conj p * (((k ^ 2 - 1 : ℝ) : ℂ) * ⟪H1.toL2 (P.e 1), H1.toL2 χ⟫) = (((k ^ 2 - 1) * P.b : ℝ) : ℂ) * (conj p * faS P W) +
      ((k ^ 2 - 1 : ℝ) : ℂ) * (conj p * (⟪H1.toL2 (P.e 1), H1.toL2 χ⟫ - faS P W * P.b)) by push_cast; ring, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have c4 : |(k ^ 2 - 1) * (conj p * (⟪H1.toL2 (P.e 1), H1.toL2 χ⟫ - faS P W * P.b)).re| ≤ ‖p‖ * (K2 * q) := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hk2).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul, RCLike.norm_conj]; gcongr
  have c5 : |‖p‖ ^ 2 * Qr P k (P.e 1)| ≤ ‖p‖ ^ 2 * (K1 + K1 ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖p‖)]; gcongr
  rw [e, e4]
  have c6 := abs_le.1 c4
  have c7 := abs_le.1 c5
  have t1 : 0 ≤ (K1 + K1 ^ 2) * (‖p‖ * q) := by positivity
  have t2 : 0 ≤ 2 * K2 * ‖p‖ ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [c6.1, c6.2, c7.1, c7.2]

/-- the relation between flux, displacement and slip, divided by `F` -/
theorem wS_rel (P : Prof c C) (W : HS) : ∀ᵐ x ∂μp, H1.f (chS P W : H1) x / P.F x + H1.f (HS.p W) 0 * (P.er 1 x / P.F x : ℝ) =
    wS P W x / P.F x + H1.f (HS.x W) x := by
  filter_upwards [Lp.coeFn_sub (H1.toL2 (HS.p W)) (mulL P.F (H1.toL2 (HS.x W))), H1.ae_eq (HS.p W), H1.ae_eq (HS.x W),
    mulL_ae P.bddF (H1.toL2 (HS.x W)), ae_μp_pos] with x e1 e2 e3 e4 hx
  have hx0 : 0 ≤ x := le_of_lt hx
  have hFc : (P.F x : ℂ) ≠ 0 := by exact_mod_cast (P.F_pos hx).ne'
  have ew : wS P W x = H1.f (HS.p W) x - P.F x * H1.f (HS.x W) x := by
    have : wS P W x = (H1.toL2 (HS.p W) - mulL P.F (H1.toL2 (HS.x W)) : L2) x := rfl
    rw [this, e1, Pi.sub_apply, e2, e4, e3]
  have e5 : H1.f (HS.p W) x = H1.f (chS P W : H1) x + H1.f (HS.p W) 0 * (P.er 1 x : ℂ) := by
    conv_lhs => rw [p_chS P W]
    rw [H1.f_add, H1.f_smul, P.f_e one_pos hx0]
  rw [ew, e5]; push_cast; field_simp; ring

end

end Tearing
