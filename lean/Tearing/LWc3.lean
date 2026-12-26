import Tearing.LWc2

/-! # Very long waves, constant resistivity: the solution is a slowly decaying exponential up to `O(√(k/η))` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem ekH_f {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) : H1.f (ekH hk) x = ((Real.exp (-(k * x)) : ℝ) : ℂ) := by
  unfold ekH; rw [H1.ofR_f hx, one_mul]
theorem fkH_f (P : Prof c C) {k m : ℝ} (hk : 0 < k) (hm : 0 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    H1.f (fkH P hk hm) x = ((m * P.F x * Real.exp (-(k * x)) : ℝ) : ℂ) := by
  unfold fkH; rw [H1.ofR_f hx]

theorem conj_eq_normSq_div (z : ℂ) (hz : z ≠ 0) : conj z = Complex.normSq z / z := by
  rw [eq_div_iff hz, Complex.normSq_eq_conj_mul_self]

theorem sq_diff (P : Prof c C) {x : ℝ} (hx : 0 ≤ x) : |P.B ^ 2 - P.F x ^ 2| ≤ 2 * C ^ 2 * Real.exp (-(c * x)) ∧ |P.B ^ 2 - P.F x ^ 2| ≤ C ^ 2 := by
  have h1 := P.F_lim x hx
  have h2 := P.F_nonneg hx; have h3 := P.F_le x hx; have h4 := P.B_pos; have h5 := P.B_le; have hC := P.C_pos
  constructor
  · rw [show P.B ^ 2 - P.F x ^ 2 = -(P.F x - P.B) * (P.B + P.F x) by ring, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ P.B + P.F x)]
    calc _ ≤ C * Real.exp (-(c * x)) * (C + C) := by gcongr
      _ = _ := by ring
  · have q1 : P.F x ^ 2 ≤ C ^ 2 := by gcongr
    have q2 : P.B ^ 2 ≤ C ^ 2 := by gcongr
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (P.F x), sq_nonneg P.B]

set_option maxHeartbeats 1600000 in
theorem lwc_main (hc : 0 < c) (hC : 1 ≤ C) {a0 : ℝ} (ha0 : 0 < a0) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k η : ℝ) (z τ : ℂ) (hk : 0 < k),
    0 < η → η ≤ 1 → k ≤ η → a0 * k ≤ z.re → ∀ U : HH,
    (∀ W, ⟪W, PcOp P k η z U⟫ = ⟪wL P W, (τ * (k ^ 2 / (η * z))) • H1.toL2 (ekH hk)⟫) →
    ∀ x, 0 ≤ x → ‖H1.f (HH.p1 U) x - (2 * P.B ^ 2 * HH.p0 U + τ) / ((z / k) ^ 2 + P.B ^ 2) * Real.exp (-(k * x))‖ ≤
      K * √(k / η) * (sN (HH.p1 U) + ‖τ‖) := by
  obtain ⟨J, hJ, iJ, lJ⟩ := mom hc
  have hC0 : 0 < C := by linarith
  set s0 := √a0 with hs0
  have hs00 : 0 < s0 := Real.sqrt_pos.2 ha0
  set K2 := 3 * C ^ 2 / c + C ^ 2 + 1 with hK2
  set K3 := 4 * K2 / (a0 * s0) with hK3
  set A0 := 6 * C + 2 * C * K3 with hA0
  set K4 := 3 / 2 * (A0 * J) with hK4
  have hK20 : 0 < K2 := by positivity
  have hK30 : 0 < K3 := by positivity
  have hA00 : 0 < A0 := by positivity
  have hK40 : 0 < K4 := by positivity
  set K5 := 1 / s0 * ((2 * C ^ 2 + 1) / a0 ^ 2 + 12 * C ^ 2 / (c * a0) + 4 * C * K4 / (a0 * s0)) with hK5
  have hK50 : 0 < K5 := by positivity
  refine ⟨1 + K5, by linarith, fun P k η z τ hk hη hη1 hkη hza U H x hx => ?_⟩
  have hB := P.B_pos; have hBC := P.B_le
  obtain ⟨ψ1, g, p, a0', b0, a1, a2, a3, a4, a5⟩ := lw_sys P H
  set ψ := HH.p1 U with hψ
  set ξ := HH.x U
  set N := sN ψ with hNd
  have hN := sN_nonneg ψ
  set S := N + ‖τ‖ with hS
  have hτ0 := norm_nonneg τ
  have hS0 : 0 ≤ S := by positivity
  have hNS : N ≤ S := by linarith
  have hτS : ‖τ‖ ≤ S := by linarith
  set δ := √(k / η) with hδd
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ2 : δ ^ 2 = k / η := Real.sq_sqrt (by positivity)
  have hδ1 : δ ≤ 1 := by rw [hδd, Real.sqrt_le_one, div_le_one hη]; exact hkη
  have hkδ : k ≤ δ ^ 2 := by rw [hδ2, le_div_iff₀ hη]; exact mul_le_of_le_one_right hk.le hη1
  have hkδ1 : k ≤ δ := hkδ.trans (by nlinarith)
  have nk : ‖(k:ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  have nη : ‖(η:ℂ)‖ = η := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hzr : 0 < z.re := lt_of_lt_of_le (by positivity) hza
  have hz0 : z ≠ 0 := fun h => by rw [h] at hzr; simp at hzr
  have hzn : a0 * k ≤ ‖z‖ := hza.trans (Complex.re_le_norm z)
  have hzn0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set ν : ℂ := k ^ 2 / (η * z) with hν
  have hνn : ‖ν‖ ≤ δ ^ 2 / a0 := by
    rw [hν, norm_div, norm_mul, norm_pow, nk, nη, hδ2, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc k ^ 2 * (η * a0) = k * η * (a0 * k) := by ring
      _ ≤ k * η * ‖z‖ := by gcongr
      _ = _ := by ring
  -- the wave number `β`
  have hνr : 0 ≤ ν.re := by
    have : ν = ((k ^ 2 / (η * Complex.normSq z) : ℝ) : ℂ) * conj z := by
      rw [hν, conj_eq_normSq_div z hz0]
      have : (Complex.normSq z : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 hz0).ne'
      push_cast; field_simp
    rw [this, Complex.re_ofReal_mul, Complex.conj_re]
    have := Complex.normSq_pos.2 hz0
    positivity
  have hw : a0 * δ ^ 2 ≤ ((k:ℂ) ^ 2 + z / η + ν * P.B ^ 2).re := by
    have e1 : (ν * (P.B:ℂ) ^ 2).re = ν.re * P.B ^ 2 := by rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
    rw [Complex.add_re, Complex.add_re, Complex.div_ofReal_re, ← Complex.ofReal_pow, Complex.ofReal_re, e1, hδ2]
    have : a0 * (k / η) ≤ z.re / η := by rw [← mul_div_assoc]; gcongr
    have : 0 ≤ ν.re * P.B ^ 2 := by positivity
    nlinarith [sq_nonneg k]
  obtain ⟨β, hβ, hr, hβr⟩ := exists_sqrt (lt_of_lt_of_le (by positivity) hw)
  have hβn : s0 * δ ≤ ‖β‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← norm_pow, hβ, mul_pow, Real.sq_sqrt ha0.le]
    exact hw.trans (Complex.re_le_norm _)
  have hr2 : s0 * δ / 2 ≤ β.re := by linarith
  -- `Z`
  have hZ : (z / k) ^ 2 + (P.B:ℂ) ^ 2 = (z / η + ν * P.B ^ 2) / ν := by rw [hν]; field_simp
  have hν0 : ν ≠ 0 := by rw [hν]; positivity
  have hZn : a0 ^ 2 ≤ ‖(z / k) ^ 2 + (P.B:ℂ) ^ 2‖ := by
    have e : (z / k) ^ 2 + (P.B:ℂ) ^ 2 = (z / k) * (z / k + P.B ^ 2 * (k / z)) := by field_simp
    have h1 : a0 ≤ ‖z / k‖ := by rw [norm_div, nk, le_div_iff₀ hk]; exact hzn
    have h2 : a0 ≤ ‖z / k + (P.B:ℂ) ^ 2 * (k / z)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      have e2 : (k:ℂ) / z = ((k / Complex.normSq z : ℝ) : ℂ) * conj z := by
        rw [conj_eq_normSq_div z hz0]
        have : (Complex.normSq z : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 hz0).ne'
        push_cast; field_simp
      have h3 : 0 ≤ ((P.B:ℂ) ^ 2 * (k / z)).re := by
        rw [e2, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.conj_re]
        have := Complex.normSq_pos.2 hz0
        positivity
      rw [Complex.add_re, Complex.div_ofReal_re]
      have : a0 ≤ z.re / k := by rw [le_div_iff₀ hk]; exact hza
      linarith
    rw [e, norm_mul, sq]; gcongr
  have hZ0 : (z / k) ^ 2 + (P.B:ℂ) ^ 2 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hZn)
  -- step 1
  have g1 : sN g ≤ 3 * (C / c) * N := g_bound P hk b0 a4 a5
  -- the equation for `ψ₁`
  have hE : ∀ x, 0 ≤ x → 0 < Real.exp (-(k * x)) ∧ Real.exp (-(k * x)) ≤ 1 := fun x hx => ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by nlinarith)⟩
  have e2 : ∀ᵐ x ∂μp, H1.d ψ1 x = β ^ 2 * H1.f ψ x - ν * (P.F x * H1.f g x + (P.B ^ 2 - P.F x ^ 2) * H1.f ψ x) - τ * ν * Real.exp (-(k * x)) := by
    filter_upwards [a2, ae_μp_pos, Lp.coeFn_smul (τ * ν) (H1.toL2 (ekH hk)), H1.ae_eq (ekH hk)] with x h1 hx h2 h3
    rw [h1, h2, Pi.smul_apply, h3, ekH_f hk hx.le, hβ, a3 x hx.le, smul_eq_mul]
    have : (z / η : ℂ) = ν * (z ^ 2 / k ^ 2) := by rw [hν]; field_simp
    rw [this]; ring
  set M2 := δ ^ 2 / a0 * (K2 * S) with hM2
  have st2 : ∀ x, 0 ≤ x → ‖H1.f ψ1 x‖ ≤ K3 * δ * S := by
    intro x hx
    have := (nb hr a1 (s := fun x => -(ν * (P.F x * H1.f g x + (P.B ^ 2 - P.F x ^ 2) * H1.f ψ x) + τ * ν * Real.exp (-(k * x)))) (β := β)
      (by filter_upwards [e2] with x h; rw [h]; ring) (G := 0) (I := 0) (M := M2) integrableOn_zero (fun _ _ => le_rfl) (by positivity)
      (by simp) (by
        filter_upwards [ae_μp_pos] with y hy
        obtain ⟨hE1, hE2⟩ := hE y hy.le
        rw [norm_neg, Pi.zero_apply, zero_add]
        have q1 : ‖(P.F y : ℂ) * H1.f g y + (P.B ^ 2 - P.F y ^ 2) * H1.f ψ y‖ ≤ (3 * C ^ 2 / c + C ^ 2) * N := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.F_nonneg hy.le)]
          have : ‖(P.B:ℂ) ^ 2 - (P.F y:ℂ) ^ 2‖ ≤ C ^ 2 := by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real]; exact (sq_diff P hy.le).2
          calc _ ≤ C * (3 * (C / c) * N) + C ^ 2 * N := by
                gcongr
                · exact P.F_le y hy.le
                · exact (le_sN g y).trans g1
                · exact le_sN ψ y
            _ = _ := by ring
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE1]
        calc _ ≤ δ ^ 2 / a0 * ((3 * C ^ 2 / c + C ^ 2) * N) + ‖τ‖ * (δ ^ 2 / a0) * 1 := by gcongr
          _ ≤ δ ^ 2 / a0 * ((3 * C ^ 2 / c + C ^ 2) * S) + S * (δ ^ 2 / a0) * 1 := by gcongr
          _ = _ := by rw [hM2, hK2]; ring) hx).2
    rw [a0', norm_zero, zero_add, zero_add] at this
    refine this.trans ?_
    calc _ ≤ 2 * (M2 / (s0 * δ / 2)) := by gcongr
      _ = _ := by rw [hM2, hK3]; field_simp; ring
  -- step 3
  have st3 : ∀ y, 0 ≤ y → ‖H1.f ψ y - HH.p0 U * Real.exp (-(k * y))‖ ≤ (K3 * δ + k) * S * y := by
    intro y hy
    have q1 : ‖H1.f ψ y - H1.f ψ 0‖ ≤ K3 * δ * S * |y - 0| := by
      rw [H1.f_sub_eq ψ le_rfl hy]
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      have := (ae_restrict_iff' measurableSet_Ioi).1 a1
      filter_upwards [this] with t ht hm
      rw [uIoc_of_le hy] at hm
      rw [ht hm.1]; exact st2 t hm.1.le
    rw [sub_zero, abs_of_nonneg hy] at q1
    have q2 : ‖H1.f ψ 0 * (1 - Real.exp (-(k * y)))‖ ≤ S * (k * y) := by
      rw [norm_mul]
      have : ‖(1:ℂ) - Real.exp (-(k * y))‖ ≤ k * y := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hE y hy).2])]
        have := Real.add_one_le_exp (-(k * y)); linarith
      gcongr
      exact (le_sN ψ 0).trans hNS
    have e : H1.f ψ y - HH.p0 U * Real.exp (-(k * y)) = (H1.f ψ y - H1.f ψ 0) + H1.f ψ 0 * (1 - Real.exp (-(k * y))) := by
      rw [HH.p0_apply]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ K3 * δ * S * y + S * (k * y) := by gcongr
      _ = _ := by ring
  -- step 4
  set ψ0 := HH.p0 U with hψ0
  have hψ0N : ‖ψ0‖ ≤ N := le_sN ψ 0
  have st4 : ∀ x, 0 ≤ x → ‖H1.f g x - 2 * ψ0 * P.F x * Real.exp (-(k * x))‖ ≤ K4 * δ * S := by
    intro x hx
    have d1 : ∀ᵐ x ∂μp, H1.d (g - (2 * ψ0) • fkH P hk zero_le_one) x = H1.f (p + (2 * k * ψ0 * P.B) • ekH hk) x +
        (2 * P.F1 x * (H1.f ψ x - ψ0 * Real.exp (-(k * x))) - 2 * k * ψ0 * (P.B - P.F x) * Real.exp (-(k * x))) := by
      have e : H1.d (g - (2 * ψ0) • fkH P hk zero_le_one) = H1.d g - (2 * ψ0) • H1.d (fkH P hk zero_le_one) := by rw [map_sub, map_smul]
      rw [e]
      filter_upwards [Lp.coeFn_sub (H1.d g) ((2 * ψ0) • H1.d (fkH P hk zero_le_one)), Lp.coeFn_smul (2 * ψ0) (H1.d (fkH P hk zero_le_one)),
        a4, fkH_d P hk zero_le_one, ae_μp_pos] with x h1 h2 h3 h4 hx
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, H1.f_add, H1.f_smul, ekH_f hk hx.le, smul_eq_mul]; push_cast; ring
    have d2 : ∀ᵐ x ∂μp, H1.d (p + (2 * k * ψ0 * P.B) • ekH hk) x = k ^ 2 * H1.f (g - (2 * ψ0) • fkH P hk zero_le_one) x +
        2 * k ^ 2 * ψ0 * (P.F x - P.B) * Real.exp (-(k * x)) := by
      have e : H1.d (p + (2 * k * ψ0 * P.B) • ekH hk) = H1.d p + (2 * k * ψ0 * P.B) • H1.d (ekH hk) := by rw [map_add, map_smul]
      rw [e]
      filter_upwards [Lp.coeFn_add (H1.d p) ((2 * k * ψ0 * P.B) • H1.d (ekH hk)), Lp.coeFn_smul (2 * k * ψ0 * P.B) (H1.d (ekH hk)),
        a5, ekH_d hk, ae_μp_pos] with x h1 h2 h3 h4 hx
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, H1.f_sub, H1.f_smul, fkH_f P hk zero_le_one hx.le, smul_eq_mul]; push_cast; ring
    have := gb hk (g := g - (2 * ψ0) • fkH P hk zero_le_one) (by rw [H1.f_sub, H1.f_smul, b0, fkH_zero]; simp) d1 d2
      (G := fun y => k * (A0 * δ * S) * ((1 + y) ^ 2 * Real.exp (-(c * y)))) (iJ.const_mul _) (fun y _ => by positivity)
      (I := k * (A0 * δ * S) * J) (by rw [integral_const_mul]; gcongr) (by
        filter_upwards [ae_μp_pos] with y hy
        obtain ⟨hE1, hE2⟩ := hE y hy.le
        have f1 := P.F_lim y hy.le
        have f2 := P.F1_dec y hy.le
        have f3 := st3 y hy.le
        set ec := Real.exp (-(c * y)) with hec
        have hec0 : 0 < ec := Real.exp_pos _
        have q1 : ‖2 * (k:ℂ) ^ 2 * ψ0 * (P.F y - P.B) * Real.exp (-(k * y))‖ ≤ 2 * k ^ 2 * S * (C * ec) := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, nk, Complex.norm_ofNat, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hE1]
          calc _ ≤ 2 * k ^ 2 * S * (C * ec) * 1 := by gcongr; exact hψ0N.trans hNS
            _ = _ := mul_one _
        have q2 : ‖2 * (P.F1 y:ℂ) * (H1.f ψ y - ψ0 * Real.exp (-(k * y))) - 2 * k * ψ0 * (P.B - P.F y) * Real.exp (-(k * y))‖ ≤
            2 * (C * ec) * ((K3 * δ + k) * S * y) + 2 * k * S * (C * ec) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, nk, Complex.norm_ofNat, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hE1, abs_sub_comm P.B]
          have : 2 * k * ‖ψ0‖ * |P.F y - P.B| * Real.exp (-(k * y)) ≤ 2 * k * S * (C * ec) * 1 := by gcongr; exact hψ0N.trans hNS
          rw [mul_one] at this
          gcongr
        have q3 : (1:ℝ) ≤ (1 + y) ^ 2 := by nlinarith
        have q4 : y ≤ (1 + y) ^ 2 := by nlinarith
        calc _ ≤ 2 * k ^ 2 * S * (C * ec) + k * (2 * (C * ec) * ((K3 * δ + k) * S * y) + 2 * k * S * (C * ec)) := by gcongr
          _ = k * (C * ec * S) * (4 * k * 1 + 2 * (K3 * δ + k) * y) := by ring
          _ ≤ k * (C * ec * S) * (4 * δ * (1 + y) ^ 2 + 2 * (K3 * δ + δ) * (1 + y) ^ 2) := by gcongr
          _ = _ := by rw [hA0]; ring) hx
    rw [H1.f_sub, H1.f_smul, fkH_f P hk zero_le_one hx] at this
    have e : H1.f g x - 2 * ψ0 * P.F x * Real.exp (-(k * x)) = H1.f g x - 2 * ψ0 * ((1 * P.F x * Real.exp (-(k * x)) : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    refine this.trans (le_of_eq ?_)
    rw [hK4]; field_simp
  -- step 5
  set θ := (2 * P.B ^ 2 * ψ0 + τ) / ((z / k) ^ 2 + P.B ^ 2) with hθ
  have hθn : ‖θ‖ ≤ (2 * C ^ 2 + 1) / a0 ^ 2 * S := by
    rw [hθ, norm_div]
    have q1 : ‖2 * (P.B:ℂ) ^ 2 * ψ0 + τ‖ ≤ (2 * C ^ 2 + 1) * S := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
      calc _ ≤ 2 * C ^ 2 * S + S := by gcongr; exact hψ0N.trans hNS
        _ = _ := by ring
    calc _ ≤ (2 * C ^ 2 + 1) * S / a0 ^ 2 := by gcongr
      _ = _ := by ring
  have hθe : θ * (z / η + ν * P.B ^ 2) = ν * (2 * P.B ^ 2 * ψ0 + τ) := by
    rw [hθ, hZ]
    rw [hZ] at hZ0
    have : z / η + ν * (P.B:ℂ) ^ 2 ≠ 0 := fun h => hZ0 (by rw [h, zero_div])
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ this, mul_comm]
  have d1 : ∀ᵐ x ∂μp, H1.d (ψ - θ • ekH hk) x = H1.f (ψ1 + (k * θ) • ekH hk) x := by
    have e : H1.d (ψ - θ • ekH hk) = H1.d ψ - θ • H1.d (ekH hk) := by rw [map_sub, map_smul]
    rw [e]
    filter_upwards [Lp.coeFn_sub (H1.d ψ) (θ • H1.d (ekH hk)), Lp.coeFn_smul θ (H1.d (ekH hk)), a1, ekH_d hk, ae_μp_pos] with x h1 h2 h3 h4 hx
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, H1.f_add, H1.f_smul, ekH_f hk hx.le, smul_eq_mul]; push_cast; ring
  have d2 : ∀ᵐ x ∂μp, H1.d (ψ1 + (k * θ) • ekH hk) x = β ^ 2 * H1.f (ψ - θ • ekH hk) x +
      ν * ((P.B ^ 2 - P.F x ^ 2) * (2 * ψ0 * Real.exp (-(k * x)) - H1.f ψ x) - P.F x * (H1.f g x - 2 * ψ0 * P.F x * Real.exp (-(k * x)))) := by
    have e : H1.d (ψ1 + (k * θ) • ekH hk) = H1.d ψ1 + (k * θ) • H1.d (ekH hk) := by rw [map_add, map_smul]
    rw [e]
    filter_upwards [Lp.coeFn_add (H1.d ψ1) ((k * θ) • H1.d (ekH hk)), Lp.coeFn_smul (k * θ) (H1.d (ekH hk)), e2, ekH_d hk, ae_μp_pos] with x h1 h2 h3 h4 hx
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, H1.f_sub, H1.f_smul, ekH_f hk hx.le, smul_eq_mul, hβ]
    rw [Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (Real.exp (-(k * x)) : ℂ) * hθe
  have hfin := (nb hr d1 d2 (G := fun y => δ ^ 2 / a0 * (6 * C ^ 2 * S) * Real.exp (-(c * y))) (ecx hc _).1 (fun y _ => by have := Real.exp_pos (-(c * y)); positivity)
    (I := δ ^ 2 / a0 * (6 * C ^ 2 * S) / c) (M := δ ^ 2 / a0 * (C * (K4 * δ * S))) (by positivity) (ecx hc _).2 (by
      filter_upwards [ae_μp_pos] with y hy
      obtain ⟨hE1, hE2⟩ := hE y hy.le
      have f1 := (sq_diff P hy.le).1
      set ec := Real.exp (-(c * y)) with hec
      have hec0 : 0 < ec := Real.exp_pos _
      have q1 : ‖((P.B:ℂ) ^ 2 - P.F y ^ 2) * (2 * ψ0 * Real.exp (-(k * y)) - H1.f ψ y)‖ ≤ 6 * C ^ 2 * S * ec := by
        rw [norm_mul]
        have q2 : ‖(P.B:ℂ) ^ 2 - (P.F y:ℂ) ^ 2‖ ≤ 2 * C ^ 2 * ec := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real]; exact f1
        have q3 : ‖2 * ψ0 * Real.exp (-(k * y)) - H1.f ψ y‖ ≤ 3 * S := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE1]
          calc _ ≤ 2 * S * 1 + S := by
                gcongr
                · exact hψ0N.trans hNS
                · exact (le_sN ψ y).trans hNS
            _ = _ := by ring
        calc _ ≤ 2 * C ^ 2 * ec * (3 * S) := by gcongr
          _ = _ := by ring
      have q4 : ‖(P.F y:ℂ) * (H1.f g y - 2 * ψ0 * P.F y * Real.exp (-(k * y)))‖ ≤ C * (K4 * δ * S) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.F_nonneg hy.le)]
        gcongr
        · exact P.F_le y hy.le
        · exact st4 y hy.le
      rw [norm_mul]
      calc _ ≤ δ ^ 2 / a0 * (6 * C ^ 2 * S * ec + C * (K4 * δ * S)) := by
            gcongr; exact (norm_sub_le _ _).trans (add_le_add q1 q4)
        _ = _ := by ring) hx).1
  rw [H1.f_sub, H1.f_smul, ekH_f hk hx, H1.f_add, H1.f_smul, ekH_f hk le_rfl, a0', zero_add] at hfin
  have e0 : ‖(k * θ) * ((Real.exp (-(k * 0)) : ℝ) : ℂ)‖ = k * ‖θ‖ := by rw [norm_mul, norm_mul, nk]; simp
  rw [e0] at hfin
  set X := ‖H1.f ψ x - θ * ((Real.exp (-(k * x)) : ℝ) : ℂ)‖
  have hX0 : 0 ≤ X := norm_nonneg _
  have r1 : s0 * δ * X ≤ δ ^ 2 * ((2 * C ^ 2 + 1) / a0 ^ 2 * S) + 2 * (δ ^ 2 / a0 * (6 * C ^ 2 * S) / c + δ ^ 2 / a0 * (C * (K4 * δ * S)) / (s0 * δ / 2)) := by
    calc _ ≤ ‖β‖ * X := by gcongr
      _ ≤ _ := hfin
      _ ≤ _ := by gcongr
  have r2 : δ ^ 2 * ((2 * C ^ 2 + 1) / a0 ^ 2 * S) + 2 * (δ ^ 2 / a0 * (6 * C ^ 2 * S) / c + δ ^ 2 / a0 * (C * (K4 * δ * S)) / (s0 * δ / 2)) =
      s0 * δ * (K5 * δ * S) := by rw [hK5]; field_simp; ring
  rw [r2] at r1
  have r3 := le_of_mul_le_mul_left r1 (by positivity)
  refine r3.trans ?_
  gcongr; linarith

end

end Tearing
