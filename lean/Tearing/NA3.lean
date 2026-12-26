import Tearing.NA2
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! # Abstract semilinear parabolic equations: high frequencies and approximate eigenvectors -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

theorem beta_bound {t : ℝ} (ht : 0 < t) : IntegrableOn (fun s : ℝ => (t / 2) ^ (-(1/8):ℝ) * s ^ (-(3/4):ℝ) + (t / 2) ^ (-(3/4):ℝ) * (t - s) ^ (-(1/8):ℝ)) (Ioc 0 t) ∧
    ∫ s in Ioc 0 t, ((t / 2) ^ (-(1/8):ℝ) * s ^ (-(3/4):ℝ) + (t / 2) ^ (-(3/4):ℝ) * (t - s) ^ (-(1/8):ℝ)) ≤ 11 * t ^ (1/8:ℝ) := by
  have i1 := Par.rpow_int t ht.le
  have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(1/8):ℝ)) volume 0 t := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1/8):ℝ)) volume 0 t := by
    have := (h1.comp_sub_left t).symm; simpa using this
  have h3 : ∫ s in (0:ℝ)..t, (t - s) ^ (-(1/8):ℝ) = 8 / 7 * t ^ (7/8:ℝ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => s ^ (-(1/8):ℝ)) t, sub_self, sub_zero, integral_rpow (Or.inl (by norm_num))]
    norm_num; ring
  rw [intervalIntegral.integral_of_le ht.le] at h3
  have i2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1 h2
  refine ⟨(i1.1.const_mul _).add (i2.const_mul _), ?_⟩
  rw [integral_add (i1.1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, i1.2, h3]
  have e1 : (t / 2) ^ (-(1/8):ℝ) = t ^ (-(1/8):ℝ) * 2 ^ (1/8:ℝ) := by
    rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
  have e2 : (t / 2) ^ (-(3/4):ℝ) = t ^ (-(3/4):ℝ) * 2 ^ (3/4:ℝ) := by
    rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
  have e3 : t ^ (-(1/8):ℝ) * t ^ (1/4:ℝ) = t ^ (1/8:ℝ) := by rw [← Real.rpow_add ht]; norm_num
  have e4 : t ^ (-(3/4):ℝ) * t ^ (7/8:ℝ) = t ^ (1/8:ℝ) := by rw [← Real.rpow_add ht]; norm_num
  have b1 : (2:ℝ) ^ (1/8:ℝ) ≤ 2 := by
    calc (2:ℝ) ^ (1/8:ℝ) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have b2 : (2:ℝ) ^ (3/4:ℝ) ≤ 2 := by
    calc (2:ℝ) ^ (3/4:ℝ) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have hp : 0 < t ^ (1/8:ℝ) := by positivity
  calc _ = (4 * 2 ^ (1/8:ℝ) + 8 / 7 * 2 ^ (3/4:ℝ)) * t ^ (1/8:ℝ) := by rw [e1, e2, add_mul]; nth_rw 1 [← e3]; rw [← e4]; ring
    _ ≤ (4 * 2 + 8 / 7 * 2) * t ^ (1/8:ℝ) := by gcongr
    _ ≤ _ := by gcongr; norm_num

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

namespace Par

variable (Q : Par H) {τ : ℝ} (hτ : 0 < τ)

theorem V0_sing (g : Cc τ H) {N : ℝ} (hN : 0 ≤ N) (hg : ∀ t : Icc (0:ℝ) τ, 0 < (t:ℝ) → ‖g t‖ ≤ N * (t:ℝ) ^ (-(1/8):ℝ)) {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    ‖Q.V0 hτ g t‖ ≤ 11 * Q.CK * N * t ^ (1/8:ℝ) := by
  have hC := Q.CK_pos
  obtain ⟨b1, b2⟩ := beta_bound ht
  have h3 : Q.V0 hτ g t = ∫ s in Ioo 0 t, Q.K s (ext hτ g (t - s)) := by
    unfold V0
    have h3 : Q.ig hτ g t = (Iio t).indicator fun s => Q.K s (ext hτ g (t - s)) := by
      funext s; unfold ig; simp only [indicator, mem_Iio]
    rw [h3, setIntegral_indicator measurableSet_Iio]
    congr 2
    ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans htτ⟩, h.2⟩⟩
  rw [h3]
  have h4 := norm_integral_le_of_norm_le (f := fun s => Q.K s (ext hτ g (t - s))) ((b1.mono_set Ioo_subset_Ioc_self).const_mul (Q.CK * N)) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)
  · refine h4.trans ?_
    rw [← integral_Ioc_eq_integral_Ioo, integral_const_mul]
    calc _ ≤ Q.CK * N * (11 * t ^ (1/8:ℝ)) := by gcongr
      _ = _ := by ring
  · have hs1 : 0 < s := hs.1
    have hs2 : 0 < t - s := by linarith [hs.2]
    have hmem : t - s ∈ Icc 0 τ := ⟨hs2.le, by linarith⟩
    have h5 : ‖ext hτ g (t - s)‖ ≤ N * (t - s) ^ (-(1/8):ℝ) := by rw [ext_eq hτ g hmem]; exact hg ⟨_, hmem⟩ hs2
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc _ ≤ (Q.CK * s ^ (-(3/4):ℝ)) * (N * (t - s) ^ (-(1/8):ℝ)) := by gcongr; exact Q.K_le s hs1
      _ = Q.CK * N * (s ^ (-(3/4):ℝ) * (t - s) ^ (-(1/8):ℝ)) := by ring
      _ ≤ _ := by
        gcongr
        have ht2 : 0 < t / 2 := by linarith
        rcases le_total s (t / 2) with h | h
        · have : (t - s) ^ (-(1/8):ℝ) ≤ (t / 2) ^ (-(1/8):ℝ) := Real.rpow_le_rpow_of_nonpos ht2 (by linarith) (by norm_num)
          have h6 : 0 ≤ (t / 2) ^ (-(3/4):ℝ) * (t - s) ^ (-(1/8):ℝ) := by positivity
          calc _ ≤ s ^ (-(3/4):ℝ) * (t / 2) ^ (-(1/8):ℝ) := by gcongr
            _ = (t / 2) ^ (-(1/8):ℝ) * s ^ (-(3/4):ℝ) := mul_comm _ _
            _ ≤ _ := by linarith
        · have : s ^ (-(3/4):ℝ) ≤ (t / 2) ^ (-(3/4):ℝ) := Real.rpow_le_rpow_of_nonpos ht2 h (by norm_num)
          have h6 : 0 ≤ (t / 2) ^ (-(1/8):ℝ) * s ^ (-(3/4):ℝ) := by positivity
          calc _ ≤ (t / 2) ^ (-(3/4):ℝ) * (t - s) ^ (-(1/8):ℝ) := by gcongr
            _ ≤ _ := by linarith

variable [CompleteSpace H] (hs : 11 * Q.CK * ‖Q.L‖ * τ ^ (1/4 : ℝ) ≤ 1 / 2)

/-- smoothing of a linear solution whose free part is small with a weak singularity at `t = 0` -/
theorem TT_small {v : H} {D : ℝ} (hD : 0 ≤ D) (hv : ∀ t, 0 < t → t ≤ τ → ‖Q.E t v‖ ≤ D * t ^ (-(1/8):ℝ)) :
    ‖Q.TT hτ hs v‖ ≤ 2 * D * τ ^ (-(1/8):ℝ) := by
  have hC := Q.CK_pos
  set a := Q.RR hτ hs (Q.EE v) with ha
  have h0 := Q.RR_eq hτ hs (Q.EE v)
  rw [← ha] at h0
  have h1 : ∀ t, a t = Q.E t v + Q.V0 hτ (Lc Q.L a) t := fun t => congrArg (fun f : Cc τ H => f t) h0
  have hcont : Continuous fun t : Icc (0:ℝ) τ => (t:ℝ) ^ (1/8:ℝ) * ‖a t‖ :=
    ((Real.continuous_rpow_const (by norm_num)).comp continuous_subtype_val).mul a.continuous.norm
  obtain ⟨t0, -, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨⟨τ, hτ.le, le_rfl⟩, mem_univ _⟩ hcont.continuousOn
  set N := (t0:ℝ) ^ (1/8:ℝ) * ‖a t0‖ with hN
  have hN0 : 0 ≤ N := mul_nonneg (Real.rpow_nonneg t0.2.1 _) (norm_nonneg _)
  have hle : ∀ t : Icc (0:ℝ) τ, (t:ℝ) ^ (1/8:ℝ) * ‖a t‖ ≤ N := fun t => hmax (mem_univ t)
  have inv : ∀ t : ℝ, 0 < t → t ^ (-(1/8):ℝ) * t ^ (1/8:ℝ) = 1 := fun t ht => by rw [← Real.rpow_add ht]; norm_num
  have hle' : ∀ t : Icc (0:ℝ) τ, 0 < (t:ℝ) → ‖a t‖ ≤ N * (t:ℝ) ^ (-(1/8):ℝ) := fun t ht => by
    calc ‖a t‖ = (t:ℝ) ^ (-(1/8):ℝ) * ((t:ℝ) ^ (1/8:ℝ) * ‖a t‖) := by rw [← mul_assoc, inv _ ht, one_mul]
      _ ≤ (t:ℝ) ^ (-(1/8):ℝ) * N := by gcongr; exact hle t
      _ = _ := mul_comm _ _
  have key : N ≤ 2 * D := by
    rcases (show (0:ℝ) ≤ t0 from t0.2.1).eq_or_lt with h | h
    · have : N = 0 := by rw [hN, ← h, Real.zero_rpow (by norm_num), zero_mul]
      rw [this]; positivity
    · have h2 := Q.V0_sing hτ (Lc Q.L a) (N := ‖Q.L‖ * N) (by positivity) (fun t ht => by
        rw [Lc_apply]
        refine (Q.L.le_opNorm _).trans ?_
        rw [mul_assoc]; gcongr; exact hle' t ht) h t0.2.2
      have h3 : ‖a t0‖ ≤ D * (t0:ℝ) ^ (-(1/8):ℝ) + 11 * Q.CK * (‖Q.L‖ * N) * (t0:ℝ) ^ (1/8:ℝ) := by
        rw [h1 t0]; exact norm_add_le_of_le (hv _ h t0.2.2) h2
      have h4 : N ≤ D + (11 * Q.CK * ‖Q.L‖ * (t0:ℝ) ^ (1/4:ℝ)) * N := by
        calc N ≤ (t0:ℝ) ^ (1/8:ℝ) * (D * (t0:ℝ) ^ (-(1/8):ℝ) + 11 * Q.CK * (‖Q.L‖ * N) * (t0:ℝ) ^ (1/8:ℝ)) := by rw [hN]; gcongr
          _ = D * ((t0:ℝ) ^ (-(1/8):ℝ) * (t0:ℝ) ^ (1/8:ℝ)) + 11 * Q.CK * ‖Q.L‖ * ((t0:ℝ) ^ (1/8:ℝ) * (t0:ℝ) ^ (1/8:ℝ)) * N := by ring
          _ = _ := by rw [inv _ h, mul_one, ← Real.rpow_add h]; norm_num
      have h5 : 11 * Q.CK * ‖Q.L‖ * (t0:ℝ) ^ (1/4:ℝ) ≤ 1 / 2 := by
        refine le_trans ?_ hs
        gcongr; exact t0.2.2
      have h6 : (11 * Q.CK * ‖Q.L‖ * (t0:ℝ) ^ (1/4:ℝ)) * N ≤ 1 / 2 * N := by gcongr
      linarith
  rw [TT_eq, ← ha]
  have := hle' ⟨τ, hτ.le, le_rfl⟩ hτ
  refine this.trans ?_
  gcongr

/-- the time-`τ` map is small on high frequencies -/
theorem TT_hf (J : H →L[ℂ] H) (hP : ∀ δ > 0, ∃ (Pr : H →L[ℂ] H) (C : ℝ), 0 ≤ C ∧ (∀ v, ‖Pr v‖ ≤ C * ‖J v‖) ∧
      ∀ t, 0 < t → t ≤ τ → ∀ v, ‖Q.E t (v - Pr v)‖ ≤ δ * t ^ (-(1/8):ℝ) * ‖v‖) :
    ∃ C > 0, ∀ v, ‖Q.TT hτ hs v‖ ≤ 1 / 2 * ‖v‖ + C * ‖J v‖ := by
  obtain ⟨Pr, C, hC, h1, h2⟩ := hP (1 / 4 * τ ^ (1/8:ℝ)) (by positivity)
  refine ⟨‖Q.TT hτ hs‖ * C + 1, by positivity, fun v => ?_⟩
  have a1 := Q.TT_small hτ hs (v := v - Pr v) (D := 1 / 4 * τ ^ (1/8:ℝ) * ‖v‖) (by positivity) (fun t ht ht1 => (h2 t ht ht1 v).trans (le_of_eq (by ring)))
  have e1 : 2 * (1 / 4 * τ ^ (1/8:ℝ) * ‖v‖) * τ ^ (-(1/8):ℝ) = 1 / 2 * ‖v‖ := by
    have : τ ^ (1/8:ℝ) * τ ^ (-(1/8):ℝ) = 1 := by rw [← Real.rpow_add hτ]; norm_num
    calc _ = 1 / 2 * ‖v‖ * (τ ^ (1/8:ℝ) * τ ^ (-(1/8):ℝ)) := by ring
      _ = _ := by rw [this, mul_one]
  rw [e1] at a1
  have a2 : Q.TT hτ hs v = Q.TT hτ hs (v - Pr v) + Q.TT hτ hs (Pr v) := by rw [← map_add, sub_add_cancel]
  rw [a2]
  refine norm_add_le_of_le a1 ?_
  calc _ ≤ ‖Q.TT hτ hs‖ * (C * ‖J v‖) := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact h1 v)
    _ ≤ _ := by nlinarith [norm_nonneg (J v)]

end Par

/-! ### spectral radius and approximate eigenvectors -/

variable [CompleteSpace H]

/-- a point of the spectrum of maximal modulus is an approximate eigenvalue -/
theorem approx_eig [Nontrivial H] (T : H →L[ℂ] H) : ∃ z : ℂ, (‖z‖₊ : ENNReal) = spectralRadius ℂ T ∧ z ∈ spectrum ℂ T ∧ ∀ δ > 0, ∃ v, ‖v‖ = 1 ∧ ‖T v - z • v‖ ≤ δ := by
  obtain ⟨z, hz, hz1⟩ := spectrum.exists_nnnorm_eq_spectralRadius T
  refine ⟨z, hz1, hz, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, hv⟩ := hcon
  have low : ∀ v, δ * ‖v‖ ≤ ‖T v - z • v‖ := fun v => by
    rcases eq_or_ne v 0 with rfl | h0
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
    have := (hv ((‖v‖⁻¹ : ℂ) • v) (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn.ne'])).le
    rw [map_smul, smul_comm, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hn] at this
    exact this
  -- a nearby point of larger modulus
  obtain ⟨z1, hz1a, hz1b⟩ : ∃ z1 : ℂ, ‖z1 - z‖ ≤ δ / 4 ∧ ‖z‖ < ‖z1‖ := by
    rcases eq_or_ne z 0 with h | h
    · exact ⟨(δ / 4 : ℝ), by rw [h, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)],
        by rw [h, norm_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; positivity⟩
    · have hn : 0 < ‖z‖ := norm_pos_iff.2 h
      refine ⟨((1 + δ / 4 / ‖z‖ : ℝ) : ℂ) * z, ?_, ?_⟩
      · have : ((1 + δ / 4 / ‖z‖ : ℝ) : ℂ) * z - z = ((δ / 4 / ‖z‖ : ℝ) : ℂ) * z := by push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact le_of_eq (by field_simp)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : 0 < δ / 4 / ‖z‖ := by positivity
        nlinarith
  have hres : z1 ∈ resolventSet ℂ T := by
    apply spectrum.mem_resolventSet_of_spectralRadius_lt
    rw [← hz1]
    change ((‖z‖₊ : ENNReal)) < (‖z1‖₊ : ENNReal)
    exact ENNReal.coe_lt_coe.2 hz1b
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) z1 - T) := hres
  obtain ⟨u, hu⟩ := hu
  have happ : ∀ v, (u : H →L[ℂ] H) v = z1 • v - T v := fun v => by rw [hu]; rfl
  have hinv : ∀ v, ‖(↑u⁻¹ : H →L[ℂ] H) v‖ ≤ (3 / 4 * δ)⁻¹ * ‖v‖ := fun v => by
    set x := (↑u⁻¹ : H →L[ℂ] H) v with hx
    have e : (u : H →L[ℂ] H) x = v := by
      have := congrArg (fun S : H →L[ℂ] H => S v) u.mul_inv; exact this
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), ← e, happ]
    have e2 : z1 • x - T x = (z1 - z) • x - (T x - z • x) := by rw [sub_smul]; abel
    rw [e2]
    have h1 := low x
    have h2 : ‖(z1 - z) • x‖ ≤ δ / 4 * ‖x‖ := by rw [norm_smul]; gcongr
    have h3 := norm_sub_norm_le (T x - z • x) ((z1 - z) • x)
    rw [norm_sub_rev (T x - z • x) ((z1 - z) • x)] at h3
    linarith
  -- hence `z - T` is invertible
  have hunit : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - T) := by
    set y := (↑u⁻¹ : H →L[ℂ] H) * (algebraMap ℂ (H →L[ℂ] H) (z1 - z)) with hy
    have hyn : ‖y‖ < 1 := by
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (show (0:ℝ) ≤ 1 / 3 by norm_num) fun v => ?_) (by norm_num : (1/3:ℝ) < 1)
      change ‖(↑u⁻¹ : H →L[ℂ] H) ((z1 - z) • v)‖ ≤ _
      refine (hinv _).trans ?_
      rw [norm_smul]
      calc _ ≤ (3 / 4 * δ)⁻¹ * (δ / 4 * ‖v‖) := by gcongr
        _ = _ := by field_simp
    have e : algebraMap ℂ (H →L[ℂ] H) z - T = u * (1 - y) := by
      rw [mul_sub, mul_one, hy, ← mul_assoc, Units.mul_inv, one_mul, hu, map_sub]; abel
    rw [e]
    exact u.isUnit.mul (Units.oneSub y hyn).isUnit
  exact hz hunit

/-- powers of `T` are bounded by powers of any number above the spectral radius -/
theorem pow_bound (T : H →L[ℂ] H) {ρ : ℝ} (hρ : 0 < ρ) (h : spectralRadius ℂ T < ENNReal.ofReal ρ) : ∃ C > 0, ∀ n : ℕ, ‖T ^ n‖ ≤ C * ρ ^ n := by
  have h1 := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius T
  obtain ⟨N, hN⟩ := (h1.eventually_lt_const h).exists_forall_of_atTop
  set N' := max N 1 with hN'
  refine ⟨1 + ∑ i ∈ Finset.range N', ‖T ^ i‖ / ρ ^ i, by positivity, fun n => ?_⟩
  rcases lt_or_ge n N' with hn | hn
  · have : ‖T ^ n‖ / ρ ^ n ≤ ∑ i ∈ Finset.range N', ‖T ^ i‖ / ρ ^ i :=
      Finset.single_le_sum (f := fun i => ‖T ^ i‖ / ρ ^ i) (fun i _ => by positivity) (Finset.mem_range.2 hn)
    rw [← div_le_iff₀ (by positivity)]; linarith
  · have h2 := hN n ((le_max_left _ _).trans hn)
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    have h3 : ‖T ^ n‖ ≤ ρ ^ n := by
      have h4 : ((‖T ^ n‖₊ : ENNReal) ^ (1 / n : ℝ)) ^ (n:ℝ) ≤ (ENNReal.ofReal ρ) ^ (n:ℝ) := ENNReal.rpow_le_rpow h2.le (by positivity)
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hn0, ENNReal.rpow_one, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hρ.le] at h4
      have h5 : ENNReal.ofReal ‖T ^ n‖ ≤ ENNReal.ofReal (ρ ^ n) := by rw [ofReal_norm]; exact h4
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
    have h6 : 0 ≤ ∑ i ∈ Finset.range N', ‖T ^ i‖ / ρ ^ i := Finset.sum_nonneg fun i _ => by positivity
    calc _ ≤ 1 * ρ ^ n := by rw [one_mul]; exact h3
      _ ≤ _ := by gcongr; linarith

/-- iterates of an approximate eigenvector -/
theorem approx_pow (T : H →L[ℂ] H) (z : ℂ) (n : ℕ) : ∃ C > 0, ∀ j ≤ n, ∀ v, ‖(T ^ j) v - z ^ j • v‖ ≤ C * ‖T v - z • v‖ := by
  have h1 : ∀ j : ℕ, ∃ C > 0, ∀ v, ‖(T ^ j) v - z ^ j • v‖ ≤ C * ‖T v - z • v‖ := by
    intro j
    induction j with
    | zero => exact ⟨1, one_pos, fun v => by simp⟩
    | succ j ih =>
      obtain ⟨C, hC, h⟩ := ih
      refine ⟨‖T‖ * C + ‖z‖ ^ j + 1, by positivity, fun v => ?_⟩
      have e : (T ^ (j + 1)) v - z ^ (j + 1) • v = T ((T ^ j) v - z ^ j • v) + z ^ j • (T v - z • v) := by
        rw [pow_succ', map_sub, map_smul, smul_sub, smul_smul, ← pow_succ]
        change T ((T ^ j) v) - _ = _
        abel
      rw [e]
      have h2 : ‖T ((T ^ j) v - z ^ j • v)‖ ≤ ‖T‖ * (C * ‖T v - z • v‖) := (T.le_opNorm _).trans (by gcongr; exact h v)
      have h3 : ‖z ^ j • (T v - z • v)‖ ≤ ‖z‖ ^ j * ‖T v - z • v‖ := by rw [norm_smul, norm_pow]
      calc _ ≤ ‖T‖ * (C * ‖T v - z • v‖) + ‖z‖ ^ j * ‖T v - z • v‖ := norm_add_le_of_le h2 h3
        _ ≤ _ := by nlinarith [norm_nonneg (T v - z • v)]
  choose C hC h using h1
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1), C i, by have := Finset.sum_nonneg (s := Finset.range (n + 1)) fun i _ => (hC i).le; linarith, fun j hj v => (h j v).trans ?_⟩
  have := Finset.single_le_sum (f := C) (fun i _ => (hC i).le) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  gcongr; linarith

end

end Tearing
