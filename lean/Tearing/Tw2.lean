import Tearing.Tw

/-! # Lemma 3.5: asymptotics of `T_ϖ` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- `m = F/(F²+ℓ²)` -/
def mF (P : Prof c C) (l x : ℝ) : ℝ := P.F x / (P.F x ^ 2 + l ^ 2)
def mF' (P : Prof c C) (l x : ℝ) : ℝ := P.F1 x * (l ^ 2 - P.F x ^ 2) / (P.F x ^ 2 + l ^ 2) ^ 2

theorem mF_C1 (P : Prof c C) {l : ℝ} (hl : 0 < l) : C1b (mF P l) (mF' P l) := by
  have hF := P.F_cont; have hF1 := P.F1_cont
  have h0 : ∀ x, P.F x ^ 2 + l ^ 2 ≠ 0 := fun x => by positivity
  have c1 : Continuous (mF P l) := by unfold mF; exact hF.div (by fun_prop) h0
  have c2 : Continuous (mF' P l) := by unfold mF'; exact (by fun_prop : Continuous fun x => P.F1 x * (l ^ 2 - P.F x ^ 2)).div (by fun_prop) fun x => pow_ne_zero 2 (h0 x)
  refine ⟨.of_continuous c1 ⟨C / l ^ 2, fun x hx => ?_⟩, .of_continuous c2 ⟨C / l ^ 2, fun x hx => ?_⟩, c1, c2, fun x hx => ?_⟩
  · have h1 := P.F_nonneg hx.le; have h2 := P.F_le x hx.le; have := P.C_pos
    unfold mF; rw [abs_of_nonneg (by positivity)]
    gcongr; nlinarith
  · have h1 := P.F1_le hx.le
    have h2 : |l ^ 2 - P.F x ^ 2| ≤ P.F x ^ 2 + l ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (P.F x), sq_nonneg l]
    have := P.C_pos
    unfold mF'; rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (P.F x ^ 2 + l ^ 2))]
    calc _ ≤ C * (P.F x ^ 2 + l ^ 2) / (P.F x ^ 2 + l ^ 2) ^ 2 := by gcongr
      _ = C / (P.F x ^ 2 + l ^ 2) := by have := h0 x; field_simp
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg (P.F x)]
  · have := (P.hF x hx).div (((P.hF x hx).fun_pow 2).add_const (l ^ 2)) (h0 x)
    unfold mF; convert this using 1
    unfold mF'; congr 1; push_cast; ring

/-- `∫₀^∞ x/(c²x²+l²)² dx = 1/(2c²l²)` -/
theorem int_x (hc : 0 < c) {l : ℝ} (hl : 0 < l) : IntegrableOn (fun x : ℝ => x / (c ^ 2 * x ^ 2 + l ^ 2) ^ 2) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), x / (c ^ 2 * x ^ 2 + l ^ 2) ^ 2 = 1 / (2 * c ^ 2 * l ^ 2) := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x : ℝ => -(1 / (2 * c ^ 2)) * (c ^ 2 * x ^ 2 + l ^ 2)⁻¹) (x / (c ^ 2 * x ^ 2 + l ^ 2) ^ 2) x := fun x _ => by
    have h1 : HasDerivAt (fun x : ℝ => c ^ 2 * x ^ 2 + l ^ 2) (c ^ 2 * (2 * x)) x := by
      have := ((hasDerivAt_pow 2 x).const_mul (c ^ 2)).add_const (l ^ 2); convert this using 1; simp
    have := (h1.inv (by positivity)).const_mul (-(1 / (2 * c ^ 2)))
    convert this using 1; field_simp
  have hl' : Tendsto (fun x : ℝ => -(1 / (2 * c ^ 2)) * (c ^ 2 * x ^ 2 + l ^ 2)⁻¹) atTop (𝓝 (-(1 / (2 * c ^ 2)) * 0)) := by
    refine Tendsto.const_mul _ (tendsto_inv_atTop_zero.comp ?_)
    exact tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity))
  have hc' : ContinuousWithinAt (fun x : ℝ => -(1 / (2 * c ^ 2)) * (c ^ 2 * x ^ 2 + l ^ 2)⁻¹) (Ici 0) 0 := by
    have h1 : Continuous fun x : ℝ => c ^ 2 * x ^ 2 + l ^ 2 := by fun_prop
    have h2 : ∀ x : ℝ, c ^ 2 * x ^ 2 + l ^ 2 ≠ 0 := fun x => by positivity
    exact (continuous_const.mul (h1.inv₀ h2)).continuousWithinAt
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc' hd (fun x hx => div_nonneg (le_of_lt hx) (by positivity)) hl', ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc' hd (fun x hx => div_nonneg (le_of_lt hx) (by positivity)) hl']
  simp; field_simp

/-- `∫ |f|²/(F²+l²)² ≤ K‖f‖²/l²` for `f(0) = 0`, `l ≤ 1` -/
theorem wt_sq (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 0 < K ∧ ∀ (P : Prof c C) (l : ℝ), 0 < l → l ≤ 1 → ∀ f : H10,
    IntegrableOn (fun x => (‖H1.f (f : H1) x‖ / (P.F x ^ 2 + l ^ 2)) ^ 2) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), (‖H1.f (f : H1) x‖ / (P.F x ^ 2 + l ^ 2)) ^ 2 ≤ K * ‖(f : H1)‖ ^ 2 / l ^ 2 := by
  refine ⟨1 / (2 * c ^ 2) + 1 / c ^ 4, by positivity, fun P l hl hl1 f => ?_⟩
  obtain ⟨i1, e1⟩ := int_x hc hl
  have i2 := (H1.f_memLp (f : H1)).norm.integrable_sq
  have e2 := H1.norm_toL2_sq (f : H1)
  have hn := H1.norm_sq (f : H1)
  have hf0 : H1.f (f : H1) 0 = 0 := f.2
  have key : ∀ x, 0 < x → (‖H1.f (f : H1) x‖ / (P.F x ^ 2 + l ^ 2)) ^ 2 ≤ ‖H1.d (f : H1)‖ ^ 2 * (x / (c ^ 2 * x ^ 2 + l ^ 2) ^ 2) + 1 / c ^ 4 * ‖H1.f (f : H1) x‖ ^ 2 := by
    intro x hx
    have h1 := P.F_ge x hx.le
    have h2 : ‖H1.f (f : H1) x‖ ^ 2 ≤ x * ‖H1.d (f : H1)‖ ^ 2 := by
      have := H1.f_sub_zero_le (f : H1) hx.le
      rw [hf0, sub_zero] at this
      calc _ ≤ (√x * ‖H1.d (f : H1)‖) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, Real.sq_sqrt hx.le]
    rw [div_pow]
    rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_left hx1] at h1
      have h3 : c ^ 2 * x ^ 2 + l ^ 2 ≤ P.F x ^ 2 + l ^ 2 := by
        have : (c * x) ^ 2 ≤ P.F x ^ 2 := by gcongr
        linarith [mul_pow c x 2]
      calc _ ≤ x * ‖H1.d (f : H1)‖ ^ 2 / (c ^ 2 * x ^ 2 + l ^ 2) ^ 2 := by gcongr
        _ = ‖H1.d (f : H1)‖ ^ 2 * (x / (c ^ 2 * x ^ 2 + l ^ 2) ^ 2) := by ring
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hx1, mul_one] at h1
      have h3 : c ^ 4 ≤ (P.F x ^ 2 + l ^ 2) ^ 2 := by
        have : c ^ 2 ≤ P.F x ^ 2 + l ^ 2 := by
          have : c ^ 2 ≤ P.F x ^ 2 := by gcongr
          linarith [sq_nonneg l]
        calc c ^ 4 = (c ^ 2) ^ 2 := by ring
          _ ≤ _ := by gcongr
      calc _ ≤ ‖H1.f (f : H1) x‖ ^ 2 / c ^ 4 := by gcongr
        _ = 1 / c ^ 4 * ‖H1.f (f : H1) x‖ ^ 2 := by ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have iR := (i1.const_mul (‖H1.d (f : H1)‖ ^ 2)).add (i2.const_mul (1 / c ^ 4))
  have hF := P.F_cont
  have hm : AEStronglyMeasurable (fun x => (‖H1.f (f : H1) x‖ / (P.F x ^ 2 + l ^ 2)) ^ 2) μp :=
    ((((H1.f_continuous (f : H1)).norm.div (by fun_prop) fun x => by positivity)).pow 2).aestronglyMeasurable
  have i3 : IntegrableOn (fun x => (‖H1.f (f : H1) x‖ / (P.F x ^ 2 + l ^ 2)) ^ 2) (Ioi 0) :=
    iR.mono' hm (ae_μp fun x hx => by rw [Real.norm_of_nonneg (by positivity)]; exact key x hx)
  refine ⟨i3, (integral_mono_ae i3 iR (ae_μp key)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, e1, ← e2, le_div_iff₀ (by positivity)]
  have a1 := sq_nonneg ‖H1.d (f : H1)‖; have a2 := sq_nonneg ‖H1.toL2 (f : H1)‖
  have hl2 : l ^ 2 ≤ 1 := pow_le_one₀ hl.le hl1
  rw [hn]
  have q1 : ‖H1.d (f : H1)‖ ^ 2 * (1 / (2 * c ^ 2 * l ^ 2)) * l ^ 2 = 1 / (2 * c ^ 2) * ‖H1.d (f : H1)‖ ^ 2 := by field_simp
  have q2 : 1 / c ^ 4 * ‖H1.toL2 (f : H1)‖ ^ 2 * l ^ 2 ≤ 1 / c ^ 4 * ‖H1.toL2 (f : H1)‖ ^ 2 * 1 := by gcongr
  have q3 : 0 ≤ 1 / (2 * c ^ 2) * ‖H1.toL2 (f : H1)‖ ^ 2 := by positivity
  have q4 : 0 ≤ 1 / c ^ 4 * ‖H1.d (f : H1)‖ ^ 2 := by positivity
  rw [add_mul, q1]; linarith

/-- **Lemma 3.5**, last bound: `⟨T_s f, f⟩ ≤ Kℓ²‖f‖²` for `f ∈ H¹₀`, `s = b²ℓ⁴` -/
theorem JT_H10 (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) : ∃ K, 0 < K ∧ ∀ (P : Prof c C) (k l : ℝ), 0 < k → k ≤ kb → 0 < l → l ≤ 1 →
    ∀ f : H10, ∃ ζ : H10, JT P k (P.b ^ 2 * l ^ 4) (H1.toL2 (f : H1)) ζ ≤ K * l ^ 2 * ‖(f : H1)‖ ^ 2 := by
  have hC0 : 0 < C := by linarith
  obtain ⟨K1, hK1, h1⟩ := wt_sq hc hC
  refine ⟨K1 + C ^ 2 * (2 * (1 / 2) ^ 2 + 2 * C ^ 2 * K1 + kb ^ 2 * (1 / 2) ^ 2), by positivity, fun P k l hk hkb' hl hl1 f => ?_⟩
  obtain ⟨i1, l1⟩ := h1 P l hl hl1 f
  have hb := P.b_pos; have hbC := P.b_le
  set A := ∫ x in Ioi (0:ℝ), (‖H1.f (f : H1) x‖ / (P.F x ^ 2 + l ^ 2)) ^ 2 with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hC1 := mF_C1 P hl
  have h0 : ∀ x, 0 < P.F x ^ 2 + l ^ 2 := fun x => by positivity
  refine ⟨⟨mulH hC1 (f : H1), by rw [mem_H10, mulH_f _ _ le_rfl, show H1.f (f : H1) 0 = 0 from f.2, mul_zero]⟩, ?_⟩
  set ζ : H1 := mulH hC1 (f : H1) with hζ
  have hmF : ∀ x, 0 < x → |mF P l x| ≤ 1 / (2 * l) := fun x hx => by
    have h2 := P.F_nonneg hx.le
    unfold mF; rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (h0 x) (by positivity)]
    nlinarith [sq_nonneg (P.F x - l)]
  -- the L² part
  have p1 : ‖H1.toL2 (f : H1) - mulL P.F (H1.toL2 ζ)‖ ^ 2 ≤ l ^ 4 * A := by
    rw [L2.norm_sq, hA, ← integral_const_mul]
    refine integral_mono_ae (L2.memLp _).norm.integrable_sq (i1.const_mul _) ?_
    filter_upwards [Lp.coeFn_sub (H1.toL2 (f : H1)) (mulL P.F (H1.toL2 ζ)), mulL_ae P.bddF (H1.toL2 ζ), H1.ae_eq (f : H1), H1.ae_eq ζ, ae_μp_pos] with x a1 a2 a3 a4 hx
    rw [a1, Pi.sub_apply, a2, a3, a4, hζ, mulH_f _ _ hx.le]
    have e : H1.f (f : H1) x - (P.F x : ℂ) * ((mF P l x : ℂ) * H1.f (f : H1) x) = ((l ^ 2 / (P.F x ^ 2 + l ^ 2) : ℝ) : ℂ) * H1.f (f : H1) x := by
      have := (h0 x).ne'
      have e1 : 1 - P.F x * mF P l x = l ^ 2 / (P.F x ^ 2 + l ^ 2) := by unfold mF; field_simp; ring
      rw [← e1]; push_cast; ring
    have := h0 x
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    apply le_of_eq; ring
  have p2 : ‖H1.toL2 ζ‖ ^ 2 ≤ (1 / (2 * l)) ^ 2 * ‖(f : H1)‖ ^ 2 := by
    have e2 := H1.norm_toL2_sq (f : H1)
    have : ‖H1.toL2 ζ‖ ^ 2 ≤ (1 / (2 * l)) ^ 2 * ‖H1.toL2 (f : H1)‖ ^ 2 := by
      rw [H1.norm_toL2_sq, e2, ← integral_const_mul]
      refine setIntegral_mono_on (H1.f_memLp ζ).norm.integrable_sq ((H1.f_memLp (f : H1)).norm.integrable_sq.const_mul _) measurableSet_Ioi fun x hx => ?_
      rw [hζ, mulH_f _ _ (le_of_lt hx), norm_mul, Complex.norm_real, mul_pow]
      gcongr; exact hmF x hx
    refine this.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [H1.norm_sq (f : H1)]; linarith [sq_nonneg ‖H1.d (f : H1)‖]
  have p3 : ‖H1.d ζ‖ ^ 2 ≤ 2 * (1 / (2 * l)) ^ 2 * ‖(f : H1)‖ ^ 2 + 2 * C ^ 2 * A := by
    have : ‖H1.d ζ‖ ^ 2 ≤ 2 * C ^ 2 * A + 2 * (1 / (2 * l)) ^ 2 * ‖H1.d (f : H1)‖ ^ 2 := by
      rw [L2.norm_sq, L2.norm_sq (H1.d (f : H1)), hA, ← integral_const_mul, ← integral_const_mul]
      rw [← integral_add (i1.const_mul _) ((L2.memLp _).norm.integrable_sq.const_mul _)]
      refine integral_mono_ae (L2.memLp _).norm.integrable_sq ((i1.const_mul _).add ((L2.memLp _).norm.integrable_sq.const_mul _)) ?_
      filter_upwards [mulH_d hC1 (f : H1), ae_μp_pos] with x a1 hx
      rw [hζ, a1]
      have q1 : ‖(mF' P l x : ℂ) * H1.f (f : H1) x‖ ≤ C * (‖H1.f (f : H1) x‖ / (P.F x ^ 2 + l ^ 2)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 : |mF' P l x| ≤ C / (P.F x ^ 2 + l ^ 2) := by
          have h2 : |l ^ 2 - P.F x ^ 2| ≤ P.F x ^ 2 + l ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (P.F x), sq_nonneg l]
          unfold mF'; rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (P.F x ^ 2 + l ^ 2))]
          calc _ ≤ C * (P.F x ^ 2 + l ^ 2) / (P.F x ^ 2 + l ^ 2) ^ 2 := by gcongr; exact P.F1_le hx.le
            _ = _ := by have := (h0 x).ne'; field_simp
        calc _ ≤ C / (P.F x ^ 2 + l ^ 2) * ‖H1.f (f : H1) x‖ := by gcongr
          _ = _ := by ring
      have q2 : ‖(mF P l x : ℂ) * H1.d (f : H1) x‖ ≤ 1 / (2 * l) * ‖H1.d (f : H1) x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr; exact hmF x hx
      have q3 := (norm_add_le _ _).trans (add_le_add q1 q2)
      calc _ ≤ (C * (‖H1.f (f : H1) x‖ / (P.F x ^ 2 + l ^ 2)) + 1 / (2 * l) * ‖H1.d (f : H1) x‖) ^ 2 := by gcongr
        _ ≤ _ := by
          nlinarith [sq_nonneg (C * (‖H1.f (f : H1) x‖ / (P.F x ^ 2 + l ^ 2)) - 1 / (2 * l) * ‖H1.d (f : H1) x‖)]
    refine this.trans ?_
    have : ‖H1.d (f : H1)‖ ^ 2 ≤ ‖(f : H1)‖ ^ 2 := by rw [H1.norm_sq (f : H1)]; linarith [sq_nonneg ‖H1.toL2 (f : H1)‖]
    have : 2 * (1 / (2 * l)) ^ 2 * ‖H1.d (f : H1)‖ ^ 2 ≤ 2 * (1 / (2 * l)) ^ 2 * ‖(f : H1)‖ ^ 2 := by gcongr
    linarith
  unfold JT nk2
  rw [FH_apply]
  set n := ‖(f : H1)‖ ^ 2
  have hn : 0 ≤ n := sq_nonneg _
  have hkk : k ^ 2 ≤ kb ^ 2 := by gcongr
  calc _ ≤ l ^ 4 * A + P.b ^ 2 * l ^ 4 * ((2 * (1 / (2 * l)) ^ 2 * n + 2 * C ^ 2 * A) + kb ^ 2 * ((1 / (2 * l)) ^ 2 * n)) := by gcongr
    _ ≤ l ^ 4 * (K1 * n / l ^ 2) + C ^ 2 * l ^ 4 * ((2 * (1 / (2 * l)) ^ 2 * n + 2 * C ^ 2 * (K1 * n / l ^ 2)) + kb ^ 2 * ((1 / (2 * l)) ^ 2 * n)) := by gcongr
    _ = _ := by field_simp

end

end Tearing
