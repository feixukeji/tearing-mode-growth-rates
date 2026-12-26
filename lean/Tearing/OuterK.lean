import Tearing.OuterP

/-! # The outer solution for small `k`: rescaling `e_k = e^{-kx} m` -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

theorem exp_int (a : ℝ) (ha : 0 < a) (x : ℝ) :
    IntegrableOn (fun t => Real.exp (-(a * t))) (Ioi x) ∧
      ∫ t in Ioi x, Real.exp (-(a * t)) = Real.exp (-(a * x)) / a := by
  have h := integrableOn_exp_mul_Ioi (a := -a) (by linarith) x
  have h2 := integral_exp_mul_Ioi (a := -a) (by linarith) x
  simp only [neg_mul] at h h2
  exact ⟨h, by rw [h2]; field_simp⟩

section gronwall

/-- weight `exp(A e^{-cx/2})` -/
def om (A c x : ℝ) : ℝ := Real.exp (A * Real.exp (-(c / 2 * x)))

theorem om_ge {A c x : ℝ} (hA : 0 ≤ A) : 1 ≤ om A c x :=
  Real.one_le_exp (by positivity)
theorem om_le {A c x : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hx : 0 ≤ x) : om A c x ≤ Real.exp A := by
  unfold om; rw [Real.exp_le_exp]
  exact mul_le_of_le_one_right hA (Real.exp_le_one_iff.2 (by have := mul_nonneg hc.le hx; linarith))
theorem om_cont (A c : ℝ) : Continuous (om A c) := by unfold om; fun_prop

theorem om_int {A c : ℝ} (hA : 0 < A) (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t => Real.exp (-(c / 2 * t)) * om A c t) (Ioi x) ∧
    ∫ t in Ioi x, Real.exp (-(c / 2 * t)) * om A c t ≤ 2 / (A * c) * om A c x := by
  have h1 : IntegrableOn (fun t => Real.exp (-(c / 2 * t)) * om A c t) (Ioi x) := by
    refine Integrable.mul_bdd (c := Real.exp A) (exp_int (c/2) (by positivity) x).1
      (om_cont A c).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ om A c t from (Real.exp_pos _).le)]
    exact om_le hA.le hc (hx.trans (le_of_lt ht))
  refine ⟨h1, ?_⟩
  have hd : ∀ t, HasDerivAt (fun t => -(2 / (A * c)) * om A c t)
      (Real.exp (-(c / 2 * t)) * om A c t) t := by
    intro t
    have e1 : HasDerivAt (fun t => A * Real.exp (-(c / 2 * t))) (A * (Real.exp (-(c / 2 * t)) *
      (-(c/2)))) t := ((hd_negmul (c/2) t).exp).const_mul A
    refine (e1.exp.const_mul (-(2 / (A * c)))).congr_deriv ?_
    unfold om; field_simp
  have hlim : Tendsto (fun t => -(2 / (A * c)) * om A c t) atTop (𝓝 (-(2 / (A * c)) * 1)) := by
    refine Tendsto.const_mul _ ?_
    have h2 : Tendsto (fun t : ℝ => Real.exp (-(c / 2 * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by positivity)))
    have h3 := (Real.continuous_exp.tendsto _).comp (h2.const_mul A)
    simp only [mul_zero, Real.exp_zero] at h3
    exact h3
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) h1 hlim]
  have : 0 < 2 / (A * c) := by positivity
  linarith

variable {c C : ℝ}

/-- backward Gronwall constant -/
def KG (c C : ℝ) : ℝ := (1 + C) * (1 + 1 / c) ^ 2 * 100 * Real.exp (4 * (C + 1) / c)

theorem gronwall_bw (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) {g g1 : ℝ → ℝ} (hg : Continuous g)
    (hg1 : Continuous g1)
    {ginf S1 : ℝ} (hS1 : 0 ≤ S1) (hb : ∃ M, ∀ x, 0 ≤ x → |g x| ≤ M)
    (h1 : ∀ x, 0 ≤ x → |g1 x| ≤ S1 * Real.exp (-(c / 2 * x)) +
      ∫ t in Ioi x, C * Real.exp (-(c * t)) * |g t|)
    (h2 : ∀ x, 0 ≤ x → IntegrableOn g1 (Ioi x) → |g x - ginf| ≤ ∫ t in Ioi x, |g1 t|) :
    ∀ x, 0 ≤ x → |g x| ≤ KG c C * (|ginf| + S1) ∧
      |g1 x| ≤ KG c C * (|ginf| + S1) * Real.exp (-(c / 2 * x)) ∧
      |g x - ginf| ≤ KG c C * (|ginf| + S1) * Real.exp (-(c / 2 * x)) := by
  set A := 4 * (C + 1) / c with hA
  have hA0 : 0 < A := by positivity
  have hAc : A * c = 4 * (C + 1) := by rw [hA]; field_simp
  -- one step
  have step : ∀ T, 0 ≤ T → (∀ x, 0 ≤ x → |g x| ≤ T * om A c x) → ∀ x, 0 ≤ x →
      |g1 x| ≤ (S1 + T / 2 * om A c x) * Real.exp (-(c / 2 * x)) ∧
      IntegrableOn g1 (Ioi x) := by
    intro T hT hgT
    have hb1 : ∀ x, 0 ≤ x → |g1 x| ≤ (S1 + T / 2 * om A c x) * Real.exp (-(c / 2 * x)) := by
      intro x hx
      refine (h1 x hx).trans ?_
      obtain ⟨i1, i2⟩ := om_int hA0 hc hx
      have : ∫ t in Ioi x, C * Real.exp (-(c * t)) * |g t| ≤
          ∫ t in Ioi x, (C * T * Real.exp (-(c / 2 * x))) * (Real.exp (-(c / 2 * t)) * om A c t) := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun t => by positivity
        · exact i1.const_mul _
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
          have ht' : x < t := ht
          have e1 : Real.exp (-(c * t)) ≤ Real.exp (-(c / 2 * x)) * Real.exp (-(c / 2 * t)) := by
            rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
          calc C * Real.exp (-(c * t)) * |g t| ≤ C * (Real.exp (-(c / 2 * x)) *
                Real.exp (-(c / 2 * t))) * (T * om A c t) := by
                gcongr; exact hgT t (hx.trans ht'.le)
            _ = _ := by ring
      rw [integral_const_mul] at this
      have h3 : C * T * Real.exp (-(c / 2 * x)) * ∫ t in Ioi x, Real.exp (-(c / 2 * t)) * om A c t ≤
          C * T * Real.exp (-(c / 2 * x)) * (2 / (A * c) * om A c x) := by gcongr
      have h4 : C * T * Real.exp (-(c / 2 * x)) * (2 / (A * c) * om A c x) ≤
          T / 2 * om A c x * Real.exp (-(c / 2 * x)) := by
        rw [hAc]
        have h5 : C * (2 / (4 * (C + 1))) ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h6 : 0 ≤ T * om A c x * Real.exp (-(c / 2 * x)) := by
          have := om_ge (A := A) (c := c) (x := x) hA0.le; positivity
        calc _ = C * (2 / (4 * (C + 1))) * (T * om A c x * Real.exp (-(c / 2 * x))) := by ring
          _ ≤ 1 / 2 * (T * om A c x * Real.exp (-(c / 2 * x))) := by gcongr
          _ = _ := by ring
      linarith
    intro x hx
    refine ⟨hb1 x hx, ?_⟩
    refine Integrable.mono' ((exp_int (c/2) (by positivity) x).1.const_mul (S1 + T / 2 * Real.exp A))
      hg1.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : 0 ≤ t := hx.trans (le_of_lt ht)
    refine (hb1 t ht').trans ?_
    have := om_le hA0.le hc ht'
    gcongr
  have step2 : ∀ T, 0 ≤ T → (∀ x, 0 ≤ x → |g x| ≤ T * om A c x) → ∀ x, 0 ≤ x →
      |g x - ginf| ≤ 2 / c * S1 * Real.exp (-(c / 2 * x)) + T / 8 * om A c x ∧
      |g x - ginf| ≤ 2 / c * (S1 + T / 2 * Real.exp A) * Real.exp (-(c / 2 * x)) := by
    intro T hT hgT x hx
    have hs := step T hT hgT
    have h3 := h2 x hx (hs x hx).2
    obtain ⟨j1, j2⟩ := exp_int (c/2) (by positivity) x
    obtain ⟨i1, i2⟩ := om_int hA0 hc hx
    constructor
    · refine h3.trans ?_
      have : ∫ t in Ioi x, |g1 t| ≤ ∫ t in Ioi x, (S1 * Real.exp (-(c / 2 * t)) +
          T / 2 * (Real.exp (-(c / 2 * t)) * om A c t)) := by
        apply setIntegral_mono_on (hs x hx).2.abs ((j1.const_mul _).add (i1.const_mul _)) measurableSet_Ioi
        intro t ht
        refine (hs t (hx.trans (le_of_lt ht))).1.trans (le_of_eq ?_)
        simp only [Pi.add_apply]; ring
      rw [integral_add (j1.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
        j2] at this
      have h5 : T / 2 * ∫ t in Ioi x, Real.exp (-(c / 2 * t)) * om A c t ≤ T / 8 * om A c x := by
        refine (mul_le_mul_of_nonneg_left i2 (by positivity)).trans ?_
        rw [hAc]
        have h6 : 2 / (4 * (C + 1)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have := om_ge (A := A) (c := c) (x := x) hA0.le
        calc _ ≤ T / 2 * (1 / 4 * om A c x) := by gcongr
          _ = _ := by ring
      have h7 : S1 * (Real.exp (-(c / 2 * x)) / (c / 2)) = 2 / c * S1 * Real.exp (-(c / 2 * x)) := by
        field_simp
      linarith
    · refine h3.trans ?_
      have : ∫ t in Ioi x, |g1 t| ≤ ∫ t in Ioi x, (S1 + T / 2 * Real.exp A) * Real.exp (-(c / 2 * t)) := by
        apply setIntegral_mono_on (hs x hx).2.abs (j1.const_mul _) measurableSet_Ioi
        intro t ht
        have ht' := hx.trans (le_of_lt ht)
        refine (hs t ht').1.trans ?_
        have := om_le hA0.le hc ht'
        gcongr
      rw [integral_const_mul, j2] at this
      refine this.trans (le_of_eq ?_); field_simp
  -- the best constant
  obtain ⟨M, hM⟩ := hb
  set S := |ginf| + S1 with hS
  have hS0 : 0 ≤ S := by positivity
  let T := ⨆ x : Ici (0:ℝ), |g x| / om A c x
  have hbd : BddAbove (range fun x : Ici (0:ℝ) => |g x| / om A c x) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    have := om_ge (A := A) (c := c) (x := x) hA0.le
    exact (div_le_self (abs_nonneg _) this).trans (hM x x.2)
  have hT : ∀ x, 0 ≤ x → |g x| ≤ T * om A c x := by
    intro x hx
    have := le_ciSup hbd ⟨x, hx⟩
    have h3 := om_ge (A := A) (c := c) (x := x) hA0.le
    exact (div_le_iff₀ (by linarith)).1 this
  have hT0 : 0 ≤ T := by
    have h3 := om_ge (A := A) (c := c) (x := 0) hA0.le
    exact le_trans (by positivity) (le_ciSup hbd ⟨0, self_mem_Ici⟩)
  have hc2 : 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
  have hT1 : T ≤ |ginf| + 2 / c * S1 + T / 8 := by
    apply ciSup_le
    rintro ⟨x, hx⟩
    have h3 := om_ge (A := A) (c := c) (x := x) hA0.le
    simp only
    rw [div_le_iff₀ (by linarith)]
    have h4 := (step2 T hT0 hT x hx).1
    have h5 : |g x| ≤ |ginf| + |g x - ginf| := by
      have := abs_add_le ginf (g x - ginf); rwa [add_sub_cancel] at this
    have h6 : Real.exp (-(c / 2 * x)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_nonneg hc.le hx; linarith)
    have h7 : 2 / c * S1 * Real.exp (-(c / 2 * x)) ≤ 2 / c * S1 :=
      mul_le_of_le_one_right (by positivity) h6
    have h8 : 0 ≤ |ginf| + 2 / c * S1 := by positivity
    nlinarith
  have h2c : 2 / c = 2 * (1 / c) := by ring
  have hT2 : T ≤ 4 * (1 / c) * S := by
    have h3 : 2 * (1 / c) * S1 ≤ 2 * (1 / c) * S := by
      gcongr; rw [hS]; linarith [abs_nonneg ginf]
    have h4 : |ginf| ≤ 1 / c * S := by
      have : |ginf| ≤ S := by rw [hS]; linarith
      nlinarith
    rw [h2c] at hT1
    nlinarith
  have hE : 1 ≤ Real.exp A := Real.one_le_exp hA0.le
  have hKG : KG c C = (1 + C) * (1 + 1 / c) ^ 2 * 100 * Real.exp A := by
    unfold KG; rw [hA]
  have q0 : 0 < 1 / c := by positivity
  have hS1S : S1 ≤ S := by rw [hS]; linarith [abs_nonneg ginf]
  intro x hx
  have hom := om_le hA0.le hc hx
  have hom1 := om_ge (A := A) (c := c) (x := x) hA0.le
  have f1 : 4 * (1 / c) * S * Real.exp A ≤ KG c C * S := by
    rw [hKG]
    have : 4 * (1 / c) ≤ (1 + C) * (1 + 1 / c) ^ 2 * 100 := by
      have h1 : 1 ≤ 1 + C := by linarith
      nlinarith [sq_nonneg (1 / c)]
    calc _ = 4 * (1 / c) * (Real.exp A * S) := by ring
      _ ≤ (1 + C) * (1 + 1 / c) ^ 2 * 100 * (Real.exp A * S) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc |g x| ≤ T * om A c x := hT x hx
      _ ≤ 4 * (1 / c) * S * Real.exp A := by gcongr
      _ ≤ _ := f1
  · refine (step T hT0 hT x hx).1.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc S1 + T / 2 * om A c x ≤ S * Real.exp A + (4 * (1 / c) * S) / 2 * Real.exp A := by
          gcongr; nlinarith
      _ = (1 + 2 * (1 / c)) * (Real.exp A * S) := by ring
      _ ≤ (1 + C) * (1 + 1 / c) ^ 2 * 100 * (Real.exp A * S) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : 1 ≤ 1 + C := by linarith
          nlinarith [sq_nonneg (1 / c)]
      _ = _ := by rw [hKG]; ring
  · refine (step2 T hT0 hT x hx).2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc 2 / c * (S1 + T / 2 * Real.exp A) ≤ 2 / c * (S * Real.exp A + (4 * (1 / c) * S) / 2 * Real.exp A) := by
          gcongr; nlinarith
      _ = 2 * (1 / c) * (1 + 2 * (1 / c)) * (Real.exp A * S) := by ring
      _ ≤ (1 + C) * (1 + 1 / c) ^ 2 * 100 * (Real.exp A * S) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : 1 ≤ 1 + C := by linarith
          nlinarith [sq_nonneg (1 / c)]
      _ = _ := by rw [hKG]; ring

end gronwall

end

end Tearing
