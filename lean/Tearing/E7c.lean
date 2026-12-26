import Tearing.E7b
import Mathlib.Analysis.Complex.Liouville

/-! # Proposition 3.7, abstract form -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem hz_ivt (P : Prof c C) {k η s1 s2 : ℝ} (h12 : s1 ≤ s2) (hu : ∀ s ∈ Icc s1 s2, IsUnit (Bz P k η (s:ℝ)))
    (h1 : (hz P k η (s1:ℝ)).re < 0) (h2 : 0 < (hz P k η (s2:ℝ)).re) : ∃ γ ∈ Icc s1 s2, hz P k η (γ:ℝ) = 0 := by
  have hc : ContinuousOn (fun s : ℝ => (hz P k η (s:ℝ)).re) (Icc s1 s2) := fun s hs => by
    have := (hz_diff P (hu s hs)).continuousAt
    have h3 : ContinuousAt (fun s : ℝ => hz P k η (s:ℝ)) s := ContinuousAt.comp (f := fun s : ℝ => (s:ℂ)) this Complex.continuous_ofReal.continuousAt
    exact (Complex.continuous_re.continuousAt.comp h3).continuousWithinAt
  obtain ⟨γ, hγ, h0⟩ := intermediate_value_Icc h12 hc (show (0:ℝ) ∈ Icc _ _ from ⟨h1.le, h2.le⟩)
  exact ⟨γ, hγ, Complex.ext h0 (hz_real P (hu γ hγ))⟩

theorem Bz_contAt (P : Prof c C) (η : ℝ) (p : ℝ × ℂ) (hp : 0 < p.1) : ContinuousAt (fun p : ℝ × ℂ => Bz P p.1 η p.2) p := by
  unfold Bz; exact (Pc_contAt P η p hp).add continuousAt_const

theorem hz_contAt (P : Prof c C) (η : ℝ) (p : ℝ × ℂ) (hp : 0 < p.1) (hu : IsUnit (Bz P p.1 η p.2)) : ContinuousAt (fun p : ℝ × ℂ => hz P p.1 η p.2) p := by
  obtain ⟨u, hu'⟩ := hu
  have h1 : ContinuousAt (fun p : ℝ × ℂ => Ring.inverse (Bz P p.1 η p.2)) p := by
    have := NormedRing.inverse_continuousAt u
    rw [hu'] at this
    exact ContinuousAt.comp (f := fun p : ℝ × ℂ => Bz P p.1 η p.2) this (Bz_contAt P η p hp)
  unfold hz Uz
  exact continuousAt_const.sub (HH.p0.continuous.continuousAt.comp (h1.clm_apply continuousAt_const))

/-- persistence of the sign change for nearby wavenumbers -/
theorem persist (P : Prof c C) {k η s1 s2 : ℝ} (hk : 0 < k) (hη : 0 < η) (h0 : 0 < s1) (h12 : s1 ≤ s2) (hu : ∀ s ∈ Icc s1 s2, IsUnit (Bz P k η (s:ℝ)))
    (h1 : (hz P k η (s1:ℝ)).re < 0) (h2 : 0 < (hz P k η (s2:ℝ)).re) :
    ∀ᶠ k' in 𝓝 k, ∃ γ ∈ Icc s1 s2, ((γ:ℝ):ℂ) ∉ (Gc P.F P.V k' η).resolventSet := by
  have e1 : ∀ᶠ k' in 𝓝 k, ∀ s ∈ Icc s1 s2, IsUnit (Bz P k' η (s:ℝ)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : ContinuousAt (fun q : ℝ × ℝ => Bz P q.1 η ((q.2:ℝ):ℂ)) (k, s) :=
      ContinuousAt.comp (g := fun p : ℝ × ℂ => Bz P p.1 η p.2) (f := fun q : ℝ × ℝ => (q.1, ((q.2:ℝ):ℂ))) (Bz_contAt P η _ hk)
        (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousAt
    obtain ⟨u, hu'⟩ := hu s hs
    exact hc.eventually (show {x | IsUnit x} ∈ 𝓝 (Bz P k η (s:ℝ)) from hu' ▸ u.nhds)
  have hcs : ∀ s ∈ Icc s1 s2, ContinuousAt (fun k' : ℝ => (hz P k' η (s:ℝ)).re) k := fun s hs =>
    Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := fun p : ℝ × ℂ => hz P p.1 η p.2) (f := fun k' : ℝ => (k', ((s:ℝ):ℂ)))
      (hz_contAt P η _ hk (hu s hs)) (continuous_id.prodMk continuous_const).continuousAt)
  filter_upwards [e1, (hcs s1 ⟨le_rfl, h12⟩).eventually_lt_const h1, (hcs s2 ⟨h12, le_rfl⟩).eventually_const_lt h2, lt_mem_nhds hk] with k' a1 a2 a3 a4
  obtain ⟨γ, hγ, hγ0⟩ := hz_ivt P h12 a1 a2 a3
  exact ⟨γ, hγ, hz_zero P a4 hη (by simpa using h0.trans_le hγ.1) (a1 γ hγ) hγ0⟩

/-- limiting function `G(Z) = A Z^{5/4} - N/k² Z` -/
def G7 (A M : ℝ) (Z : ℂ) : ℂ := A * Z ^ ((5/4:ℝ):ℂ) - M * Z

theorem Q_eq {b k η : ℝ} (hb : 0 < b) (hk : 0 < k) (hη : 0 < η) (N : ℝ) {z : ℂ} (hz : 0 < z.re) :
    C0 * (βz b k η z ^ (-(1/2) : ℂ) * (z / η)) + η * z / k ^ 2 * (-(N:ℂ)) = (η:ℂ) ^ 8 * G7 (C0 * (k * b) ^ (-(1/2):ℝ)) (N / k ^ 2) (z / (η:ℂ) ^ 7) := by
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hzn : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hz0 : z ≠ 0 := norm_pos_iff.1 hzn
  have e1 : (z / (η:ℂ) ^ 7) ^ ((5/4:ℝ):ℂ) = ((‖z‖ ^ (5/4:ℝ) * η ^ (-(35/4):ℝ) : ℝ) : ℂ) * Complex.exp ((5 / 4 * z.arg : ℝ) * Complex.I) := by
    have h1 : (z / (η:ℂ) ^ 7) = (((η ^ 7)⁻¹ : ℝ) : ℂ) * z := by push_cast; rw [div_eq_inv_mul]
    have h2 : (z / (η:ℂ) ^ 7) ≠ 0 := div_ne_zero hz0 (pow_ne_zero 7 hηc)
    rw [Complex.cpow_def_of_ne_zero h2, h1, Complex.log_ofReal_mul (by positivity) hz0]
    have h3 : ‖z‖ ^ (5/4:ℝ) * η ^ (-(35/4):ℝ) = Real.exp ((Real.log (η ^ 7)⁻¹ + Real.log ‖z‖) * (5/4)) := by
      rw [Real.rpow_def_of_pos hzn, Real.rpow_def_of_pos hη, ← Real.exp_add, Real.log_inv, Real.log_pow]; congr 1; push_cast; ring
    rw [h3, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have h4 : Complex.log z = Real.log ‖z‖ + z.arg * Complex.I := rfl
    rw [h4]; push_cast; ring
  have e2 : C0 * (βz b k η z ^ (-(1/2) : ℂ) * (z / η)) = (η:ℂ) ^ 8 * (((C0 * (k * b) ^ (-(1/2):ℝ) : ℝ) : ℂ) * (z / (η:ℂ) ^ 7) ^ ((5/4:ℝ):ℂ)) := by
    rw [βz_half_mul hb hk hη hz, e1, Gf_eq hb hk hη hzn]
    have : η ^ (-(3/4):ℝ) = η ^ 8 * η ^ (-(35/4):ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add hη]; norm_num
    rw [this]; push_cast; ring
  unfold G7
  rw [mul_sub, ← e2]
  push_cast; field_simp; ring

/-- `h(z) = η⁸ G(z/η⁷) + O(η⁹)` for `|z| ≤ Z₂η⁷`, `Re z > 0` -/
theorem h7 (P : Prof c C) {V1 : ℝ → ℝ} (hV : C1b P.V V1) {k : ℝ} (hk : 0 < k) (hD : P.D k = 0) {j : L2}
    (hj : Pk P k j = mulL P.V (H1.toL2 (P.e k))) {N : ℝ} (hN : ⟪H1.toL2 (P.e k), j⟫ = -(N:ℂ)) {Z2 : ℝ} (hZ2 : 0 < Z2) :
    ∃ K η1, 0 < K ∧ 0 < η1 ∧ η1 ≤ 1 ∧ ∀ (η : ℝ) (z : ℂ), 0 < η → η ≤ η1 → 0 < z.re → ‖z‖ ≤ Z2 * η ^ 7 →
      IsUnit (Bz P k η z) ∧ ‖hz P k η z - (η:ℂ) ^ 8 * G7 (C0 * (k * P.b) ^ (-(1/2):ℝ)) (N / k ^ 2) (z / (η:ℂ) ^ 7)‖ ≤ K * η ^ 9 := by
  obtain ⟨K, η1, hK, hη1, hη11, h⟩ := est7 P hV hk hD hj hZ2
  have hb := P.b_pos
  have hC0p := C0_pos
  set A := C0 * (k * P.b) ^ (-(1/2):ℝ) with hA
  have hA0 : 0 < A := by positivity
  set M := N / k ^ 2 with hM
  set K' := A * Z2 ^ (5/4:ℝ) + |M| * Z2 with hK'
  have hK'0 : 0 < K' := by positivity
  refine ⟨2 * (K' + K) * K' + 3 * K, min η1 (1 / (4 * (K' + K))), by positivity, lt_min hη1 (by positivity), (min_le_left _ _).trans hη11, fun η z hη hηs hz' hzn => ?_⟩
  have g1 : η ≤ η1 := hηs.trans (min_le_left _ _)
  have g2 : η ≤ 1 / (4 * (K' + K)) := hηs.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at g2
  have g3 : η ≤ 1 := g1.trans hη11
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz'
  set Q := (η:ℂ) ^ 8 * G7 A M (z / (η:ℂ) ^ 7) with hQ
  have hQn : ‖Q‖ ≤ K' * η ^ 8 := by
    have h1 : ‖z / (η:ℂ) ^ 7‖ ≤ Z2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη.le, div_le_iff₀ (by positivity)]; exact hzn
    have h2 : (z / (η:ℂ) ^ 7) ≠ 0 := div_ne_zero hz0 (pow_ne_zero 7 hηc)
    rw [hQ, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη.le, mul_comm]
    gcongr
    unfold G7
    refine (norm_sub_le _ _).trans ?_
    have h3 : ‖(z / (η:ℂ) ^ 7) ^ ((5/4:ℝ):ℂ)‖ = ‖z / (η:ℂ) ^ 7‖ ^ (5/4:ℝ) := by
      rw [Complex.norm_cpow_of_ne_zero h2]; simp
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hA0.le, Real.norm_eq_abs, h3, hK']
    gcongr
  have hest : ∀ (t : ℂ) (U : HH), (∀ W, ⟪W, PcOp P k η z U⟫ = t * conj (HH.p0 W)) → (HH.p0 U = 0 → U = 0) ∧
      ‖t - HH.p0 U * Q‖ ≤ K * η ^ 9 * ‖HH.p0 U‖ := fun t U hU => by
    obtain ⟨a1, a2⟩ := h η z t U hη g1 hz' hzn hU
    refine ⟨a1, ?_⟩
    rw [hN, Q_eq hb hk hη N hz'] at a2; exact a2
  have s1 : ‖Q‖ ≤ 1 / 4 ∧ K * η ^ 9 ≤ 1 / 4 := by
    have i1 : η ^ 8 ≤ η := pow_le_of_le_one hη.le g3 (by norm_num)
    have i2 : η ^ 9 ≤ η := pow_le_of_le_one hη.le g3 (by norm_num)
    constructor
    · calc _ ≤ K' * η := hQn.trans (by gcongr)
        _ ≤ (K' + K) * η := by gcongr; linarith
        _ ≤ _ := by linarith
    · calc _ ≤ K * η := by gcongr
        _ ≤ (K' + K) * η := by gcongr; linarith
        _ ≤ _ := by linarith
  have hinj : Function.Injective (Bz P k η z) := by
    rw [injective_iff_ker]
    intro U hU
    obtain ⟨a1, a2⟩ := hest (-HH.p0 U) U fun W => by
      have := hU W
      rw [Bz_apply, inner_add_right, inner_smul_right, inner_Ph] at this
      linear_combination this
    apply a1
    have b1 : ‖HH.p0 U‖ ≤ ‖-HH.p0 U - HH.p0 U * Q‖ + ‖HH.p0 U * Q‖ := by
      have := norm_add_le (-HH.p0 U - HH.p0 U * Q) (HH.p0 U * Q)
      rwa [sub_add_cancel, norm_neg] at this
    rw [norm_mul] at b1
    have hp := norm_nonneg (HH.p0 U)
    have b2 : ‖HH.p0 U‖ * ‖Q‖ ≤ ‖HH.p0 U‖ * (1 / 4) := by gcongr; exact s1.1
    have b3 : K * η ^ 9 * ‖HH.p0 U‖ ≤ 1 / 4 * ‖HH.p0 U‖ := by gcongr; exact s1.2
    exact norm_eq_zero.1 (le_antisymm (by linarith) hp)
  have hu : IsUnit (Bz P k η z) := ContinuousLinearMap.isUnit_iff_bijective.2 (Bz_bij P hk hη hz' hinj)
  refine ⟨hu, ?_⟩
  obtain ⟨-, a2⟩ := hest (hz P k η z) (Uz P k η z) (Pc_Uz P hu)
  have a3 : HH.p0 (Uz P k η z) = 1 - hz P k η z := by unfold hz; ring
  rw [a3] at a2
  set h := hz P k η z
  have n1 : ‖1 - h‖ ≤ 1 + ‖h‖ := (norm_sub_le _ _).trans (by rw [norm_one])
  have hh := norm_nonneg h
  have hQ0 := norm_nonneg Q
  have b1 : ‖h - Q‖ ≤ ‖h‖ * ‖Q‖ + K * η ^ 9 * (1 + ‖h‖) := by
    have e : h - Q = (h - (1 - h) * Q) + -(h * Q) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, add_comm]
    gcongr; exact a2.trans (by gcongr)
  have b2 : ‖h‖ ≤ ‖h - Q‖ + ‖Q‖ := by have := norm_add_le (h - Q) Q; rwa [sub_add_cancel] at this
  have b3 : ‖h‖ * ‖Q‖ ≤ ‖h‖ * (1 / 4) := by gcongr; exact s1.1
  have b4 : K * η ^ 9 * ‖h‖ ≤ 1 / 4 * ‖h‖ := by gcongr; exact s1.2
  have i98 : η ^ 9 ≤ η ^ 8 := pow_le_pow_of_le_one hη.le g3 (by norm_num)
  have b5 : ‖h‖ ≤ 2 * (K' + K) * η ^ 8 := by
    have : K * η ^ 9 ≤ K * η ^ 8 := by gcongr
    linarith
  have b6 : ‖h‖ ≤ 1 := by
    have : 2 * (K' + K) * η ^ 8 ≤ 2 * (K' + K) * η := by gcongr; exact pow_le_of_le_one hη.le g3 (by norm_num)
    linarith
  calc _ ≤ ‖h‖ * ‖Q‖ + K * η ^ 9 * (1 + ‖h‖) := b1
    _ ≤ 2 * (K' + K) * η ^ 8 * (K' * η ^ 8) + K * η ^ 9 * (1 + 1) := by gcongr
    _ = 2 * (K' + K) * K' * η ^ 16 + 2 * K * η ^ 9 := by ring
    _ ≤ 2 * (K' + K) * K' * η ^ 9 + 3 * K * η ^ 9 := by
      have : η ^ 16 ≤ η ^ 9 := pow_le_pow_of_le_one hη.le g3 (by norm_num)
      gcongr; norm_num
    _ = _ := by ring

theorem G7_real (A M : ℝ) {x : ℝ} (hx : 0 < x) : G7 A M (x:ℂ) = ((x * (A * x ^ (1/4:ℝ) - M) : ℝ) : ℂ) := by
  unfold G7
  rw [← Complex.ofReal_cpow hx.le]
  have : x ^ (5/4:ℝ) = x * x ^ (1/4:ℝ) := by nth_rewrite 2 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; norm_num
  rw [this]; push_cast; ring

theorem G7_deriv (A M : ℝ) {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun z : ℂ => (η:ℂ) ^ 8 * G7 A M (z / (η:ℂ) ^ 7)) (η * (A * ((5/4:ℝ) * (z / (η:ℂ) ^ 7) ^ ((1/4:ℝ):ℂ)) - M)) z := by
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have h1 : HasDerivAt (fun z : ℂ => z / (η:ℂ) ^ 7) (1 / (η:ℂ) ^ 7) z := (hasDerivAt_id z).div_const _
  have hs : (z / (η:ℂ) ^ 7) ∈ Complex.slitPlane := by
    left
    rw [show z / (η:ℂ) ^ 7 = (((η ^ 7)⁻¹ : ℝ) : ℂ) * z by push_cast; rw [div_eq_inv_mul], Complex.re_ofReal_mul]; positivity
  have h2 := h1.cpow_const (c := ((5/4:ℝ):ℂ)) hs
  have h3 := ((h2.const_mul (A:ℂ)).sub (h1.const_mul (M:ℂ))).const_mul ((η:ℂ) ^ 8)
  unfold G7
  convert h3 using 1
  have : ((5/4:ℝ):ℂ) - 1 = ((1/4:ℝ):ℂ) := by push_cast; ring
  rw [this]; field_simp

set_option maxHeartbeats 1000000 in
/-- **Proposition 3.7**, abstract form: `D(k) = 0`, `V e = P j`, `∫ j e = -N < 0`. -/
theorem eta7 (P : Prof c C) {V1 : ℝ → ℝ} (hV : C1b P.V V1) {k : ℝ} (hk : 0 < k) (hD : P.D k = 0) {j : L2}
    (hj : Pk P k j = mulL P.V (H1.toL2 (P.e k))) {N : ℝ} (hN0 : 0 < N) (hN : ⟪H1.toL2 (P.e k), j⟫ = -(N:ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η0 > 0, ∀ η : ℝ, 0 < η → η ≤ η0 → (∃ γ : ℝ, 0 < γ ∧ |γ - (N * √(k * P.b) / (k ^ 2 * C0)) ^ 4 * η ^ 7| ≤ ε * η ^ 7 ∧
      (γ:ℂ) ∉ (Gc P.F P.V k η).resolventSet ∧ IsSimpleEig (GcG P.F P.V k η) γ) ∧
      ∀ᶠ k' in 𝓝 k, ∃ γ : ℝ, 0 < γ ∧ (γ:ℂ) ∉ (Gc P.F P.V k' η).resolventSet := by
  have hb := P.b_pos
  have hC0p := C0_pos
  set A := C0 * (k * P.b) ^ (-(1/2):ℝ) with hA
  have hA0 : 0 < A := by positivity
  set M := N / k ^ 2 with hM
  have hM0 : 0 < M := by positivity
  have hq : N * √(k * P.b) / (k ^ 2 * C0) = M / A := by
    rw [hM, hA, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]; field_simp
  rw [hq]
  set q := M / A with hqd
  have hq0 : 0 < q := by positivity
  set Zs := q ^ 4 with hZs
  have hZs0 : 0 < Zs := by positivity
  have hZq : Zs ^ (1/4:ℝ) = q := by rw [hZs, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  have hAq : A * q = M := by rw [hqd]; field_simp
  set ε' := min ε (Zs / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  have hε'1 : ε' ≤ ε := min_le_left _ _
  have hε'2 : ε' ≤ Zs / 2 := min_le_right _ _
  obtain ⟨K, η1, hK, hη1, hη11, h⟩ := h7 P hV hk hD hj hN (Z2 := 2 * Zs) (by positivity)
  rw [← hA, ← hM] at h
  set Z1 := Zs - ε' with hZ1
  set Z2 := Zs + ε' with hZ2
  have hZ10 : 0 < Z1 := by linarith
  have hZ20 : 0 < Z2 := by linarith
  set m1 := Z1 * (M - A * Z1 ^ (1/4:ℝ)) with hm1
  set m2 := Z2 * (A * Z2 ^ (1/4:ℝ) - M) with hm2
  have hm10 : 0 < m1 := by
    have : Z1 ^ (1/4:ℝ) < q := by rw [← hZq]; exact Real.rpow_lt_rpow hZ10.le (by linarith) (by norm_num)
    have : A * Z1 ^ (1/4:ℝ) < A * q := by gcongr
    exact mul_pos hZ10 (by linarith)
  have hm20 : 0 < m2 := by
    have : q < Z2 ^ (1/4:ℝ) := by rw [← hZq]; exact Real.rpow_lt_rpow hZs0.le (by linarith) (by norm_num)
    have : A * q < A * Z2 ^ (1/4:ℝ) := by gcongr
    exact mul_pos hZ20 (by linarith)
  refine ⟨min η1 (min (m1 / (2 * K)) (min (m2 / (2 * K)) (Zs * M / (64 * K)))), lt_min hη1 (lt_min (by positivity) (lt_min (by positivity) (by positivity))), fun η hη hηs => ?_⟩
  have g1 : η ≤ η1 := hηs.trans (min_le_left _ _)
  have g2 : η ≤ m1 / (2 * K) := hηs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have g3 : η ≤ m2 / (2 * K) := hηs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have g4 : η ≤ Zs * M / (64 * K) := hηs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [le_div_iff₀ (by positivity)] at g2 g3 g4
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have h7' : 0 < η ^ 7 := by positivity
  have hu : ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ 2 * Zs * η ^ 7 → IsUnit (Bz P k η z) := fun z h1 h2 => (h η z hη g1 h1 h2).1
  have hreal : ∀ x : ℝ, 0 < x → x ≤ 2 * Zs → |(hz P k η ((x * η ^ 7 : ℝ) : ℂ)).re - η ^ 8 * (x * (A * x ^ (1/4:ℝ) - M))| ≤ K * η ^ 9 := fun x hx hx2 => by
    have h1 := (h η ((x * η ^ 7 : ℝ) : ℂ) hη g1 (by rw [Complex.ofReal_re]; positivity) (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; gcongr)).2
    have e : ((x * η ^ 7 : ℝ) : ℂ) / (η:ℂ) ^ 7 = (x:ℂ) := by push_cast; field_simp
    rw [e, G7_real A M hx] at h1
    have h2 := (Complex.abs_re_le_norm _).trans h1
    rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re] at h2
    exact h2
  have hs1 : (hz P k η ((Z1 * η ^ 7 : ℝ) : ℂ)).re < 0 := by
    have h1 := (abs_le.1 (hreal Z1 hZ10 (by linarith))).2
    have e : η ^ 8 * (Z1 * (A * Z1 ^ (1/4:ℝ) - M)) = -(η ^ 8 * m1) := by rw [hm1]; ring
    rw [e] at h1
    have : K * η ^ 9 ≤ η ^ 8 * (m1 / 2) := by
      calc _ = η ^ 8 * (K * η) := by ring
        _ ≤ _ := by gcongr; linarith
    have : 0 < η ^ 8 * m1 := by positivity
    linarith
  have hs2 : 0 < (hz P k η ((Z2 * η ^ 7 : ℝ) : ℂ)).re := by
    have h1 := (abs_le.1 (hreal Z2 hZ20 (by linarith))).1
    rw [← hm2] at h1
    have : K * η ^ 9 ≤ η ^ 8 * (m2 / 2) := by
      calc _ = η ^ 8 * (K * η) := by ring
        _ ≤ _ := by gcongr; linarith
    have : 0 < η ^ 8 * m2 := by positivity
    linarith
  have h12 : Z1 * η ^ 7 ≤ Z2 * η ^ 7 := by gcongr; linarith
  have huI : ∀ s ∈ Icc (Z1 * η ^ 7) (Z2 * η ^ 7), IsUnit (Bz P k η (s:ℝ)) := fun s hs => by
    have : 0 < s := (by positivity : 0 < Z1 * η ^ 7).trans_le hs.1
    refine hu _ (by simpa using this) ?_
    rw [Complex.norm_real, Real.norm_of_nonneg this.le]
    exact hs.2.trans (by gcongr; linarith)
  refine ⟨?_, (persist P hk hη (by positivity) h12 huI hs1 hs2).mono fun k' ⟨γ, hγ, h0⟩ => ⟨γ, (by positivity : 0 < Z1 * η ^ 7).trans_le hγ.1, h0⟩⟩
  obtain ⟨γ, hγ, h0⟩ := hz_ivt P h12 huI hs1 hs2
  have hγ0 : 0 < γ := (by positivity : 0 < Z1 * η ^ 7).trans_le hγ.1
  have hγre : 0 < (γ:ℂ).re := hγ0
  refine ⟨γ, hγ0, ?_, hz_zero P hk hη hγre (huI γ hγ) h0, hz_simple P hk hη (by exact_mod_cast hγ0.ne') (huI γ hγ) h0 ?_⟩
  · have a1 := hγ.1; have a2 := hγ.2
    rw [hZ1, sub_mul] at a1; rw [hZ2, add_mul] at a2
    have : ε' * η ^ 7 ≤ ε * η ^ 7 := by gcongr
    rw [abs_le]; constructor <;> linarith
  -- simplicity
  set Z := γ / η ^ 7 with hZ
  have hγZ : γ = Z * η ^ 7 := by rw [hZ]; field_simp
  have hZlo : Zs / 2 ≤ Z := by rw [hZ, le_div_iff₀ h7']; refine le_trans ?_ hγ.1; gcongr; linarith
  have hZhi : Z ≤ 3 / 2 * Zs := by rw [hZ, div_le_iff₀ h7']; refine hγ.2.trans ?_; gcongr; linarith
  have hZ0 : 0 < Z := by linarith
  have c1 := hreal Z hZ0 (by linarith)
  rw [← hγZ, h0, Complex.zero_re, zero_sub, abs_neg] at c1
  have c2 : -(K * η) ≤ Z * (A * Z ^ (1/4:ℝ) - M) := by
    have := (abs_le.1 c1).1
    have h8 : 0 < η ^ 8 := by positivity
    refine le_of_mul_le_mul_left ?_ h8
    calc _ = -(K * η ^ 9) := by ring
      _ ≤ _ := this
  have c3 : M / 8 ≤ A * ((5/4:ℝ) * Z ^ (1/4:ℝ)) - M := by
    by_contra hcon
    push Not at hcon
    have h1 : A * Z ^ (1/4:ℝ) - M < -(M / 10) := by linarith
    have h2 : Z * (A * Z ^ (1/4:ℝ) - M) ≤ Zs / 2 * -(M / 10) := by
      calc _ ≤ Z * -(M / 10) := by gcongr
        _ ≤ _ := by nlinarith
    have : 0 < Zs * M := by positivity
    linarith
  set f : ℂ → ℂ := fun z => hz P k η z - (η:ℂ) ^ 8 * G7 A M (z / (η:ℂ) ^ 7) with hf
  have hR : 0 < Zs / 4 * η ^ 7 := by positivity
  have hball : ∀ z ∈ Metric.closedBall (γ:ℂ) (Zs / 4 * η ^ 7), 0 < z.re ∧ ‖z‖ ≤ 2 * Zs * η ^ 7 := fun z hz' => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz'
    have a1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans hz')).1
    rw [Complex.sub_re, Complex.ofReal_re, hγZ] at a1
    have a2 := norm_sub_norm_le z (γ:ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hγ0.le] at a2
    replace a2 := a2.trans hz'
    have a3 : Zs / 2 * η ^ 7 ≤ Z * η ^ 7 := by gcongr
    have a4 : Z * η ^ 7 ≤ 3 / 2 * Zs * η ^ 7 := by gcongr
    have a5 : 0 < Zs * η ^ 7 := by positivity
    constructor
    · linarith
    · rw [hγZ] at a2; linarith
  have hfd : ∀ z ∈ Metric.closedBall (γ:ℂ) (Zs / 4 * η ^ 7), DifferentiableAt ℂ f z := fun z hz' => by
    obtain ⟨a1, a2⟩ := hball z hz'
    exact (hz_diff P (hu z a1 a2)).sub (G7_deriv A M hη a1).differentiableAt
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := f) (C := K * η ^ 9) hR
    (DifferentiableOn.diffContOnCl fun z hz' => by
      rw [closure_ball _ hR.ne'] at hz'
      exact (hfd z hz').differentiableWithinAt)
    (fun z hz' => by
      obtain ⟨a1, a2⟩ := hball z (Metric.sphere_subset_closedBall hz')
      exact (h η z hη g1 a1 a2).2)
  have hd1 : deriv f γ = deriv (hz P k η) γ - ((η * (A * ((5/4:ℝ) * Z ^ (1/4:ℝ)) - M) : ℝ) : ℂ) := by
    have a1 := (hz_diff P (huI γ hγ)).hasDerivAt.sub (G7_deriv A M hη hγre)
    rw [show deriv f γ = _ from a1.deriv]
    congr 1
    have : ((γ:ℝ):ℂ) / (η:ℂ) ^ 7 = ((Z:ℝ):ℂ) := by rw [hZ]; push_cast; rfl
    rw [this, ← Complex.ofReal_cpow hZ0.le]; push_cast; ring
  intro hbad
  rw [hd1, hbad, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by have : 0 < M / 8 := by positivity
                                                                                exact mul_nonneg hη.le (by linarith))] at hder
  have d1 : η * (M / 8) ≤ K * η ^ 9 / (Zs / 4 * η ^ 7) := le_trans (by gcongr) hder
  rw [le_div_iff₀ hR] at d1
  have d2 : K * η ^ 9 ≤ η ^ 8 * (Zs * M / 64) := by
    calc _ = η ^ 8 * (K * η) := by ring
      _ ≤ _ := by gcongr; linarith
  have : 0 < η ^ 8 * (Zs * M) := by positivity
  nlinarith

end

end Tearing
