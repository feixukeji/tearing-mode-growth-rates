import Tearing.LWc3

/-! # Theorem D (c), constant resistivity: `γ ~ B k` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem xi_zero (P : Prof c C) {k η : ℝ} {z : ℂ} (hk : 0 < k) (hz : z ≠ 0) {U : HH} {h : L2}
    (H : ∀ W, ⟪W, PcOp P k η z U⟫ = ⟪wL P W, h⟫) (h0 : sN (HH.p1 U) ≤ 0) : U = 0 := by
  obtain ⟨ψ1, g, p, a0', b0, a1, a2, a3, a4, a5⟩ := lw_sys P H
  have hψ := eq_zero_of_sN h0
  have h1 : sN g ≤ 0 := by
    have h1 := g_bound P hk b0 a4 a5
    have : sN (HH.p1 U) = 0 := le_antisymm h0 (sN_nonneg _)
    rwa [this, mul_zero] at h1
  have hg := eq_zero_of_sN h1
  refine HH.ext' (by rw [map_zero]; exact hψ) (by
    rw [map_zero]
    refine H1.eq_of_f fun x hx => ?_
    have h2 := a3 x hx.le
    rw [hg, hψ] at h2
    have e0 : H1.f (0 : H1) x = 0 := (H1.ev x).map_zero
    rw [e0, mul_zero, add_zero] at h2
    rw [e0]
    have : (z:ℂ) ^ 2 / k ^ 2 ≠ 0 := by have : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
                                       positivity
    exact (mul_eq_zero.1 h2.symm).resolve_left this)

/-- the scalar relation -/
theorem lwc_sc (hc : 0 < c) (hC : 1 ≤ C) {a0 K0 : ℝ} (ha0 : 0 < a0) (hK0 : 0 < K0) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k η : ℝ) (z τ : ℂ) (hk : 0 < k),
    0 < η → η ≤ 1 → k ≤ η → K * √(k / η) ≤ 1 → a0 * k ≤ z.re → ‖z‖ ≤ K0 * k → ∀ U : HH,
    (∀ W, ⟪W, PcOp P k η z U⟫ = ⟪wL P W, (τ * (k ^ 2 / (η * z))) • H1.toL2 (ekH hk)⟫) →
    ‖HH.p0 U * ((z / k) ^ 2 - P.B ^ 2) - τ‖ ≤ K * √(k / η) * (‖HH.p0 U‖ + ‖τ‖) ∧ sN (HH.p1 U) ≤ K * (‖HH.p0 U‖ + ‖τ‖) := by
  obtain ⟨K1, hK1, h1⟩ := lwc_main hc hC ha0
  have hC0 : 0 < C := by linarith
  set A := (2 * C ^ 2 + 1) / a0 ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set K2 := 2 * A + 2 with hK2
  set K := 2 * K1 * (K0 ^ 2 + C ^ 2 + 1) * K2 with hK
  have hK20 : 2 ≤ K2 := by linarith
  have hKC : 1 ≤ K0 ^ 2 + C ^ 2 + 1 := by nlinarith [sq_nonneg K0, sq_nonneg C]
  have hK22 : K2 ≤ K := by
    calc K2 = 1 * 1 * K2 := by ring
      _ ≤ 2 * K1 * (K0 ^ 2 + C ^ 2 + 1) * K2 := by gcongr; linarith
  refine ⟨K, by linarith, fun P k η z τ hk hη hη1 hkη hδ hza hzK U H => ?_⟩
  have h2 := h1 P k η z τ hk hη hη1 hkη hza U H
  have hB := P.B_pos; have hBC := P.B_le
  set δ := √(k / η)
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  set N := sN (HH.p1 U)
  have hN : 0 ≤ N := sN_nonneg _
  set ψ0 := HH.p0 U
  have hτ := norm_nonneg τ
  have hψ := norm_nonneg ψ0
  have nk : ‖(k:ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hzr : 0 < z.re := lt_of_lt_of_le (by positivity) hza
  have hz0 : z ≠ 0 := fun h => by rw [h] at hzr; simp at hzr
  set Q := (z / k) ^ 2 + (P.B:ℂ) ^ 2 with hQ
  have hQ1 : a0 ^ 2 ≤ ‖Q‖ := by
    have e : Q = (z / k) * (z / k + P.B ^ 2 * (k / z)) := by rw [hQ]; field_simp
    have h1 : a0 ≤ ‖z / k‖ := by rw [norm_div, nk, le_div_iff₀ hk]; exact hza.trans (Complex.re_le_norm z)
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
  have hQ0 : Q ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hQ1)
  have hQ2 : ‖Q‖ ≤ K0 ^ 2 + C ^ 2 + 1 := by
    rw [hQ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow, norm_div, nk, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
    have : ‖z‖ / k ≤ K0 := by rw [div_le_iff₀ hk]; exact hzK
    have a1 : (‖z‖ / k) ^ 2 ≤ K0 ^ 2 := by gcongr
    have a2 : P.B ^ 2 ≤ C ^ 2 := by gcongr
    linarith
  set θ := (2 * (P.B:ℂ) ^ 2 * ψ0 + τ) / Q with hθ
  have hθn : ‖θ‖ ≤ A * (‖ψ0‖ + ‖τ‖) := by
    rw [hθ, norm_div]
    have q1 : ‖2 * (P.B:ℂ) ^ 2 * ψ0 + τ‖ ≤ (2 * C ^ 2 + 1) * (‖ψ0‖ + ‖τ‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
      calc _ ≤ 2 * C ^ 2 * ‖ψ0‖ + ‖τ‖ := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) hτ]
    calc _ ≤ (2 * C ^ 2 + 1) * (‖ψ0‖ + ‖τ‖) / a0 ^ 2 := by gcongr
      _ = _ := by ring
  have hδK : K1 * δ ≤ 1 / 2 := by
    have : 2 * K1 ≤ K := by
      calc 2 * K1 = 2 * K1 * 1 * 1 := by ring
        _ ≤ 2 * K1 * (K0 ^ 2 + C ^ 2 + 1) * K2 := by gcongr; linarith
    have := mul_le_mul_of_nonneg_right this hδ0
    linarith
  have hNb : N ≤ K2 * (‖ψ0‖ + ‖τ‖) := by
    have h3 : N ≤ ‖θ‖ + K1 * δ * (N + ‖τ‖) := by
      refine sN_le fun x hx => ?_
      have h4 := h2 x hx
      have h5 : ‖θ * (Real.exp (-(k * x)) : ℝ)‖ ≤ ‖θ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith))
      have h6 := norm_add_le (H1.f (HH.p1 U) x - θ * (Real.exp (-(k * x)) : ℝ)) (θ * (Real.exp (-(k * x)) : ℝ))
      rw [sub_add_cancel] at h6
      linarith
    have h4 : K1 * δ * (N + ‖τ‖) ≤ 1 / 2 * (N + ‖τ‖) := by gcongr
    rw [hK2]
    nlinarith
  refine ⟨?_, hNb.trans (by gcongr)⟩
  have h3 := h2 0 le_rfl
  have e : ψ0 * ((z / k) ^ 2 - P.B ^ 2) - τ = (H1.f (HH.p1 U) 0 - θ * (Real.exp (-(k * 0)) : ℝ)) * Q := by
    rw [sub_mul, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one, hθ, div_mul_cancel₀ _ hQ0]
    change ψ0 * _ - τ = ψ0 * Q - _
    rw [hQ]; ring
  rw [e, norm_mul]
  have h4 : N + ‖τ‖ ≤ 2 * K2 * (‖ψ0‖ + ‖τ‖) := by nlinarith
  calc _ ≤ K1 * δ * (N + ‖τ‖) * (K0 ^ 2 + C ^ 2 + 1) := by gcongr
    _ ≤ K1 * δ * (2 * K2 * (‖ψ0‖ + ‖τ‖)) * (K0 ^ 2 + C ^ 2 + 1) := by gcongr
    _ = _ := by rw [hK]; ring

/-- no spectrum with `Re z ≥ (B+ε)k` -/
theorem lwc_excl (hc : 0 < c) (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) : ∃ d0 > 0, ∀ (P : Prof c C) (k η : ℝ), 0 < k → 0 < η → η ≤ 1 → k ≤ d0 * η →
    ∀ z : ℂ, (P.B + ε) * k ≤ z.re → z ∈ (Gc P.F P.V k η).resolventSet := by
  have hC0 : 0 < C := by linarith
  obtain ⟨K, hK, h⟩ := lwc_sc hc hC (a0 := ε) (K0 := 4 * C ^ 2 / c) hε (by positivity)
  set d := min 1 (min (1 / K) (ε * c / (2 * K))) with hd
  have hd0 : 0 < d := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨d ^ 2, by positivity, fun P k η hk hη hη1 hkη z hz => ?_⟩
  have hB := P.B_pos; have hBc := P.B_ge
  have hzr : 0 < z.re := lt_of_lt_of_le (by positivity) hz
  by_contra hcon
  have hzK := z_le_k P hk hη hzr hcon
  rw [Gc_resolvent_iff P hk hη hzr] at hcon
  push Not at hcon
  obtain ⟨U, hU, hU0⟩ := hcon
  have hq : √(k / η) ≤ d := by
    rw [Real.sqrt_le_left hd0.le, div_le_iff₀ hη]; exact hkη
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d ≤ 1 / K := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : d ≤ ε * c / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
  have hkη' : k ≤ η := hkη.trans (mul_le_of_le_one_left hη.le (pow_le_one₀ hd0.le hd1))
  have hδ : K * √(k / η) ≤ 1 := by
    calc _ ≤ K * (1 / K) := by gcongr; exact hq.trans hd2
      _ = 1 := by field_simp
  have H : ∀ W, ⟪W, PcOp P k η z U⟫ = ⟪wL P W, ((0:ℂ) * (k ^ 2 / (η * z))) • H1.toL2 (ekH hk)⟫ := fun W => by
    rw [hU W, zero_mul, zero_smul, inner_zero_right]
  obtain ⟨h1, h2⟩ := h P k η z 0 hk hη hη1 hkη' hδ (le_trans (by gcongr; linarith) hz) hzK U H
  rw [sub_zero, norm_zero, add_zero, norm_mul] at h1
  rw [norm_zero, add_zero] at h2
  have h3 : ε * c ≤ ‖(z / k) ^ 2 - (P.B:ℂ) ^ 2‖ := by
    rw [show (z / k) ^ 2 - (P.B:ℂ) ^ 2 = (z / k - P.B) * (z / k + P.B) by ring, norm_mul]
    have a : P.B + ε ≤ z.re / k := by rw [le_div_iff₀ hk]; exact hz
    have a1 : ε ≤ ‖z / k - P.B‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.sub_re, Complex.div_ofReal_re, Complex.ofReal_re]; linarith
    have a2 : c ≤ ‖z / k + P.B‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.div_ofReal_re, Complex.ofReal_re]; linarith
    gcongr
  have h4 : ‖HH.p0 U‖ * (ε * c) ≤ ε * c / 2 * ‖HH.p0 U‖ := by
    calc _ ≤ ‖HH.p0 U‖ * ‖(z / k) ^ 2 - (P.B:ℂ) ^ 2‖ := by gcongr
      _ ≤ K * √(k / η) * ‖HH.p0 U‖ := h1
      _ ≤ K * (ε * c / (2 * K)) * ‖HH.p0 U‖ := by gcongr; exact hq.trans hd3
      _ = _ := by field_simp
  have h5 : ‖HH.p0 U‖ = 0 := by
    have := norm_nonneg (HH.p0 U)
    have : 0 < ε * c := by positivity
    nlinarith
  rw [h5, mul_zero] at h2
  exact hU0 (xi_zero P hk (fun h => by rw [h] at hzr; simp at hzr) H h2)

theorem wL_J' (P : Prof c C) (W : HH) {u : H1} (hu : H1.J u = u) : ⟪wL P (HH.J W), H1.toL2 u⟫ = conj ⟪wL P W, H1.toL2 u⟫ := by
  rw [L2.inner_eq, L2.inner_eq, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [wL_ae P (HH.J W), wL_ae P W, H1.ae_eq u, ae_μp_pos] with x h1 h2 h3 hx
  have h4 : conj (H1.f u x) = H1.f u x := by rw [← H1.J_f u hx.le, hu]
  rw [h1, h2, h3, HH.p1_J, HH.x_J, H1.J_f _ hx.le, H1.J_f _ hx.le]
  simp only [map_mul, map_sub, Complex.conj_conj, Complex.conj_ofReal, h4]

set_option maxHeartbeats 2000000 in
theorem lwc_exist (hc : 0 < c) (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) (hεc : ε ≤ c / 2) : ∃ d0 > 0, ∀ (P : Prof c C) (k η : ℝ), 0 < k → 0 < η → η ≤ 1 → k ≤ d0 * η →
    ∃ s : ℝ, (P.B - ε) * k ≤ s ∧ s ≤ (P.B + ε) * k ∧ (s : ℂ) ∉ (Gc P.F P.V k η).resolventSet := by
  have hC0 : 0 < C := by linarith
  obtain ⟨K, hK, h⟩ := lwc_sc hc hC (a0 := c / 2) (K0 := C + c) (by positivity) (by positivity)
  set m := ε * c / 2 with hm
  have hm0 : 0 < m := by positivity
  set d := min 1 (min (1 / K) (min (m / (2 * K)) (1 / (4 * K * (3 / m + 1))))) with hd
  have hd0 : 0 < d := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨d ^ 2, by positivity, fun P k η hk hη hη1 hkη => ?_⟩
  have hB := P.B_pos; have hBc := P.B_ge; have hBC := P.B_le
  have hq : √(k / η) ≤ d := by rw [Real.sqrt_le_left hd0.le, div_le_iff₀ hη]; exact hkη
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d ≤ 1 / K := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : d ≤ m / (2 * K) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd4 : d ≤ 1 / (4 * K * (3 / m + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hkη' : k ≤ η := hkη.trans (mul_le_of_le_one_left hη.le (pow_le_one₀ hd0.le hd1))
  have hδ : K * √(k / η) ≤ 1 := by
    calc _ ≤ K * (1 / K) := by gcongr; exact hq.trans hd2
      _ = 1 := by field_simp
  have hδm : K * √(k / η) ≤ m / 2 := by
    calc _ ≤ K * (m / (2 * K)) := by gcongr; exact hq.trans hd3
      _ = _ := by field_simp
  have hδ4 : K * √(k / η) * (3 / m + 1) ≤ 1 / 4 := by
    calc _ ≤ K * (1 / (4 * K * (3 / m + 1))) * (3 / m + 1) := by gcongr; exact hq.trans hd4
      _ = _ := by field_simp
  by_contra hcon
  push Not at hcon
  set s1 := (P.B - ε) * k with hs1
  set s2 := (P.B + ε) * k with hs2
  have h12 : s1 ≤ s2 := by rw [hs1, hs2]; gcongr; linarith
  have hs1c : c / 2 * k ≤ s1 := by rw [hs1]; gcongr; linarith
  have hs10 : 0 < s1 := lt_of_lt_of_le (by positivity) hs1c
  -- the forced solution
  have hbij : ∀ s ∈ Icc s1 s2, Function.Bijective (PcOp P k η (s:ℝ)) := fun s hs => by
    have hs0 : 0 < s := hs10.trans_le hs.1
    refine PcOp_bij P hk hη (by simpa using hs0) ((injective_iff_ker _).2 ?_)
    exact (Gc_resolvent_iff P hk hη (by simpa using hs0)).1 (hcon s hs.1 hs.2)
  set Φ : ℝ → HH := fun s => (wL P).adjoint (((1:ℂ) * (k ^ 2 / (η * s))) • H1.toL2 (ekH hk)) with hΦ
  set Us : ℝ → HH := fun s => Ring.inverse (PcOp P k η (s:ℝ)) (Φ s) with hUs
  have hunit : ∀ s ∈ Icc s1 s2, IsUnit (PcOp P k η (s:ℝ)) := fun s hs => ContinuousLinearMap.isUnit_iff_bijective.2 (hbij s hs)
  have hsol : ∀ s ∈ Icc s1 s2, PcOp P k η (s:ℝ) (Us s) = Φ s := fun s hs => by
    have := Ring.mul_inverse_cancel _ (hunit s hs)
    have := congrArg (fun T : HH →L[ℂ] HH => T (Φ s)) this
    simpa using this
  have hcont : ContinuousOn Us (Icc s1 s2) := by
    intro s hs
    have hs0 : 0 < s := hs10.trans_le hs.1
    obtain ⟨u, hu⟩ := hunit s hs
    have c1 : ContinuousAt (fun s : ℝ => Ring.inverse (PcOp P k η (s:ℝ))) s := by
      have := NormedRing.inverse_continuousAt u
      rw [hu] at this
      exact ContinuousAt.comp (f := fun s : ℝ => PcOp P k η (s:ℝ)) this (PcOp_continuous P k η).continuousAt
    have c2 : ContinuousAt Φ s := by
      have hne : (η:ℂ) * (s:ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hη.ne') (by exact_mod_cast hs0.ne')
      have cc : ContinuousAt (fun s : ℝ => (1:ℂ) * (k ^ 2 / (η * (s:ℂ)))) s := by
        refine continuousAt_const.mul (ContinuousAt.div continuousAt_const ?_ hne)
        exact (continuous_const.mul Complex.continuous_ofReal).continuousAt
      exact (wL P).adjoint.continuous.continuousAt.comp (cc.smul (continuousAt_const : ContinuousAt (fun _ : ℝ => H1.toL2 (ekH hk)) s))
    exact (c1.clm_apply c2).continuousWithinAt
  have hH : ∀ s ∈ Icc s1 s2, ∀ W, ⟪W, PcOp P k η (s:ℝ) (Us s)⟫ = ⟪wL P W, ((1:ℂ) * (k ^ 2 / (η * (s:ℝ)))) • H1.toL2 (ekH hk)⟫ := fun s hs W => by
    rw [hsol s hs, hΦ]; exact ContinuousLinearMap.adjoint_inner_right _ _ _
  have hsc : ∀ s ∈ Icc s1 s2, ‖HH.p0 (Us s) * (((s / k) ^ 2 - P.B ^ 2 : ℝ) : ℂ) - 1‖ ≤ K * √(k / η) * (‖HH.p0 (Us s)‖ + 1) ∧
      sN (HH.p1 (Us s)) ≤ K * (‖HH.p0 (Us s)‖ + 1) := fun s hs => by
    have hs0 : 0 < s := hs10.trans_le hs.1
    have := h P k η (s:ℝ) 1 hk hη hη1 hkη' hδ (by simpa using hs1c.trans hs.1) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      refine hs.2.trans ?_
      rw [hs2]; gcongr; linarith) (Us s) (hH s hs)
    rw [norm_one] at this
    push_cast; exact this
  -- reality
  have hEJ : H1.J (ekH hk) = ekH hk := H1.eq_of_f fun x hx => by
    rw [H1.J_f _ hx.le, ekH_f hk hx.le, Complex.conj_ofReal]
  have hreal : ∀ s ∈ Icc s1 s2, (HH.p0 (Us s)).im = 0 := fun s hs => by
    have hs0 : 0 < s := hs10.trans_le hs.1
    have e : HH.J (Us s) = Us s := by
      apply (hbij s hs).1
      refine ext_inner_left ℂ fun W => ?_
      have := PcOp_J P k η (s:ℂ) (Us s) (HH.J W)
      rw [Complex.conj_ofReal, HH.J_J] at this
      rw [this, hH s hs, hH s hs, inner_smul_right, inner_smul_right, map_mul]
      have h3 := wL_J' P (HH.J W) hEJ
      rw [HH.J_J] at h3
      rw [h3]
      congr 1
      simp only [map_mul, map_div₀, map_pow, map_one, Complex.conj_ofReal]
    have := HH.p0_J (Us s)
    rw [e] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  -- signs at the end points
  have hend : ∀ s ∈ Icc s1 s2, ∀ x : ℝ, x = (s / k) ^ 2 - P.B ^ 2 → m ≤ |x| → 0 < x * (HH.p0 (Us s)).re := by
    intro s hs x hx hxm
    obtain ⟨h1, -⟩ := hsc s hs
    rw [← hx] at h1
    set w := HH.p0 (Us s)
    have a1 : ‖w‖ * |x| ≤ 1 + K * √(k / η) * (‖w‖ + 1) := by
      have := norm_sub_norm_le (w * (x:ℂ)) 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_one] at this
      linarith
    have hw := norm_nonneg w
    have a2 : ‖w‖ ≤ 3 / m := by
      rw [le_div_iff₀ hm0]
      have : ‖w‖ * m ≤ ‖w‖ * |x| := by gcongr
      have : K * √(k / η) * ‖w‖ ≤ m / 2 * ‖w‖ := by gcongr
      have h9 : K * √(k / η) * 1 ≤ K * √(k / η) * (3 / m + 1) := by
        gcongr; have : 0 < 3 / m := by positivity
        linarith
      linarith
    have a3 : ‖w * (x:ℂ) - 1‖ ≤ 1 / 4 := h1.trans (le_trans (by gcongr) hδ4)
    have a4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans a3)).1
    rw [Complex.sub_re, Complex.re_mul_ofReal, Complex.one_re] at a4
    linarith
  have m1 : s1 ∈ Icc s1 s2 := ⟨le_rfl, h12⟩
  have m2 : s2 ∈ Icc s1 s2 := ⟨h12, le_rfl⟩
  have f1 : (HH.p0 (Us s1)).re < 0 := by
    have e : (s1 / k) ^ 2 - P.B ^ 2 = -(ε * (2 * P.B - ε)) := by rw [hs1]; field_simp; ring
    have hp : m ≤ ε * (2 * P.B - ε) := by rw [hm, mul_div_assoc]; gcongr; linarith
    have := hend s1 m1 _ rfl (by rw [e, abs_neg, abs_of_pos (hm0.trans_le hp)]; exact hp)
    rw [e] at this
    by_contra hcon2
    push Not at hcon2
    have := mul_nonneg (hm0.le.trans hp) hcon2
    linarith
  have f2 : 0 < (HH.p0 (Us s2)).re := by
    have e : (s2 / k) ^ 2 - P.B ^ 2 = ε * (2 * P.B + ε) := by rw [hs2]; field_simp; ring
    have hp : m ≤ ε * (2 * P.B + ε) := by rw [hm, mul_div_assoc]; gcongr; linarith
    have := hend s2 m2 _ rfl (by rw [e, abs_of_pos (hm0.trans_le hp)]; exact hp)
    rw [e] at this
    exact (pos_iff_pos_of_mul_pos this).1 (hm0.trans_le hp)
  obtain ⟨s, hs, h0⟩ := intermediate_value_Icc h12 (Complex.continuous_re.comp_continuousOn (HH.p0.continuous.comp_continuousOn hcont))
    (show (0:ℝ) ∈ Icc _ _ from ⟨f1.le, f2.le⟩)
  have h00 : HH.p0 (Us s) = 0 := Complex.ext h0 (hreal s hs)
  have h3 := (hsc s hs).1
  rw [h00, zero_mul, zero_sub, norm_neg, norm_one, norm_zero, zero_add, mul_one] at h3
  have : 1 ≤ 3 / m + 1 := by have : 0 < 3 / m := by positivity
                             linarith
  have : K * √(k / η) * 1 ≤ K * √(k / η) * (3 / m + 1) := by gcongr
  linarith

/-- **Theorem D (c)**, constant resistivity: `γ ~ B_∞ k` as `k/η → 0`, uniformly for `η ≤ 1` -/
theorem Dc_const (hc : 0 < c) (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) : ∃ d0 > 0, ∀ (P : Prof c C) (k η : ℝ),
    0 < k → 0 < η → η ≤ 1 → k ≤ d0 * η → |growth (Gc P.F P.V k η) - P.B * k| ≤ ε * k := by
  set e := min ε (c / 2) with he
  have he0 : 0 < e := lt_min hε (by positivity)
  obtain ⟨d1, hd1, h1⟩ := lwc_excl hc hC he0
  obtain ⟨d2, hd2, h2⟩ := lwc_exist hc hC he0 (min_le_right _ _)
  refine ⟨min d1 d2, lt_min hd1 hd2, fun P k η hk hη hη1 hkη => ?_⟩
  have hx := h1 P k η hk hη hη1 (hkη.trans (by gcongr; exact min_le_left _ _))
  have hex := h2 P k η hk hη hη1 (hkη.trans (by gcongr; exact min_le_right _ _))
  have hec : e ≤ c / 2 := min_le_right _ _
  have hBc := P.B_ge
  obtain ⟨g1, g2⟩ := growth_mem (Gc P.F P.V k η) (mul_pos (by linarith) hk) hex (fun z hz _ hz2 => absurd (hx z hz) hz2)
  have : e * k ≤ ε * k := by gcongr; exact min_le_left _ _
  rw [abs_le]; constructor <;> linarith

/-- `γ = O(k)` for all `k, η`, hence `γ = O(η)` for `k ≤ Mη` -/
theorem growth_c_le (P : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) : growth (Gc P.F P.V k η) ≤ 4 * C ^ 2 / c * k := by
  have := P.c_pos; have := P.C_pos
  refine Real.sSup_le ?_ (by positivity)
  rintro x ⟨z, hz, hz1, rfl⟩
  exact (Complex.re_le_norm z).trans (z_le_k P hk hη hz1 hz)

end

end Tearing
