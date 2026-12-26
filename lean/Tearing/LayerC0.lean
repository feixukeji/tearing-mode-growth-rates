import Tearing.Laplace
import Tearing.BetaReal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The constant-flux layer: the function `v₀` with `-v'' + X² v = X`, `v(0)=0` -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

/-- weight `(1-u²)^{-1/4}` -/
def g0 (u : ℝ) : ℝ := (1 - u ^ 2) ^ (-(1/4) : ℝ)

theorem g0_integrable : IntegrableOn g0 (Ioo 0 1) := by
  have h : IntegrableOn (fun u : ℝ => (1 - u) ^ (-(1/4) : ℝ)) (Ioo 0 1) := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1/4) : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 := (h1.comp_sub_left 1).symm
    simp only [sub_zero, sub_self] at h2
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h2
  refine Integrable.mono h ?_ ?_
  · apply Measurable.aestronglyMeasurable; unfold g0; fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
    have h1 : 0 < 1 - u := by linarith [hu.2]
    have h2 : 1 - u ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have h3 : 0 < 1 - u ^ 2 := by linarith
    change ‖(1 - u ^ 2) ^ (-(1/4) : ℝ)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h3.le _), Real.norm_of_nonneg (Real.rpow_nonneg h1.le _)]
    exact Real.rpow_le_rpow_of_nonpos h1 h2 (by norm_num)

theorem g0_nonneg {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : 0 ≤ g0 u :=
  Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _

theorem g0_le {u : ℝ} (hu : u ∈ Ioo (0:ℝ) (1/2)) : |g0 u| ≤ 2 := by
  have h : (3/4 : ℝ) ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  change |(1 - u ^ 2) ^ (-(1/4) : ℝ)| ≤ _
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  calc (1 - u ^ 2) ^ (-(1/4) : ℝ) ≤ (3/4 : ℝ) ^ (-(1/4) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h (by norm_num)
    _ ≤ (3/4 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    _ ≤ 2 := by rw [Real.rpow_neg_one]; norm_num

/-- the basic identity: `(3/2) L[u g] + Y L[(1-u²) g] = 1` -/
theorem g0_identity (Y : ℝ) :
    3 / 2 * Lap (fun u => u * g0 u) Y + Y * (Lap g0 Y - Lap (fun u => u * (u * g0 u)) Y) = 1 := by
  have h1 := integrable_id_mul g0_integrable
  have h2 := integrable_id_mul h1
  have key := Lap_ibp (G := fun u => (1 - u ^ 2) ^ ((3/4) : ℝ)) (G' := fun u => -(3/2) * (u * g0 u))
    (by
      apply ContinuousOn.rpow_const (by fun_prop)
      intro x _; right; norm_num)
    (by
      intro u hu
      have h3 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have e1 := hd_one_sub_sq u
      refine (e1.rpow_const (p := 3/4) (Or.inl h3.ne')).congr_deriv ?_
      unfold g0; norm_num; ring)
    (h1.const_mul _) Y
  have e2 : Lap (fun u => (1 - u ^ 2) ^ ((3/4) : ℝ)) Y =
      Lap g0 Y - Lap (fun u => u * (u * g0 u)) Y := by
    unfold Lap
    rw [← integral_sub (integrable_mul_exp g0_integrable Y) (integrable_mul_exp h2 Y)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have h3 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have : (1 - u ^ 2) ^ ((3/4) : ℝ) = (1 - u ^ 2) * g0 u := by
      unfold g0; nth_rewrite 2 [← Real.rpow_one (1 - u ^ 2)]
      rw [← Real.rpow_add h3]; norm_num
    simp only [this]; ring
  have e3 : Lap (fun u => -(3/2) * (u * g0 u)) Y = -(3/2) * Lap (fun u => u * g0 u) Y := by
    unfold Lap; rw [← integral_const_mul]; congr 1; ext u; ring
  rw [e2, e3] at key
  norm_num at key
  linarith

/-- `v₀(X) = (X/2) ∫₀¹ (1-u²)^{-1/4} e^{-uX²/2} du` -/
def v0 (X : ℝ) : ℝ := X / 2 * Lap g0 (X ^ 2 / 2)

/-- derivative of `v₀` -/
def v0' (X : ℝ) : ℝ := 1 / 2 * Lap g0 (X ^ 2 / 2) - X ^ 2 / 2 * Lap (fun u => u * g0 u) (X ^ 2 / 2)

/-- `q₀ = 1 - X v₀` -/
def q0 (X : ℝ) : ℝ := 1 - X * v0 X

theorem sq_half_hasDerivAt (X : ℝ) : HasDerivAt (fun X : ℝ => X ^ 2 / 2) X X := by
  exact hd_sq_half X

theorem v0_hasDerivAt (X : ℝ) : HasDerivAt v0 (v0' X) X := by
  have h := hd_comp (g := fun X => X ^ 2 / 2) (f := Lap g0) (Lap_hasDerivAt g0_integrable (X ^ 2 / 2)) (sq_half_hasDerivAt X)
  refine (((hasDerivAt_id X).div_const 2).mul h).congr_deriv ?_
  simp only [v0', id, Function.comp]; ring

theorem v0'_hasDerivAt (X : ℝ) : HasDerivAt v0' (-(X * q0 X)) X := by
  have h1 := integrable_id_mul g0_integrable
  have h : HasDerivAt (fun X => Lap g0 (X ^ 2 / 2)) (-Lap (fun u => u * g0 u) (X ^ 2 / 2) * X) X :=
    hd_comp (g := fun X => X ^ 2 / 2) (f := Lap g0) (Lap_hasDerivAt g0_integrable (X ^ 2 / 2)) (sq_half_hasDerivAt X)
  have h' : HasDerivAt (fun X => Lap (fun u => u * g0 u) (X ^ 2 / 2))
      (-Lap (fun u => u * (u * g0 u)) (X ^ 2 / 2) * X) X :=
    hd_comp (g := fun X => X ^ 2 / 2) (f := Lap (fun u => u * g0 u)) (Lap_hasDerivAt h1 (X ^ 2 / 2)) (sq_half_hasDerivAt X)
  refine ((h.const_mul (1/2)).fun_sub ((sq_half_hasDerivAt X).fun_mul h')).congr_deriv ?_
  have key := g0_identity (X ^ 2 / 2)
  simp only [q0, v0]
  linear_combination -X * key

theorem v0_zero : v0 0 = 0 := by simp [v0]

/-- total mass of the weight -/
def m0 : ℝ := ∫ u in Ioo (0:ℝ) 1, |g0 u|

theorem m0_nonneg : 0 ≤ m0 := integral_nonneg fun _ => abs_nonneg _

theorem m0_ug0 : ∫ u in Ioo (0:ℝ) 1, |u * g0 u| ≤ m0 := by
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) g0_integrable.norm
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
  simp only [abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [hu.1], hu.2.le⟩)

theorem v0'_bound (X : ℝ) : (1 + X ^ 2) * |v0' X| ≤ 10 + 12 * m0 := by
  set y := X ^ 2 / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hX : X ^ 2 = 2 * y := by rw [hy]; ring
  have a1 : |Lap g0 y| ≤ m0 := Lap_abs_le g0_integrable hy0
  have a2 : y * |Lap (fun u => u * g0 u) y| ≤ m0 := Lap_mul_id_abs_le g0_integrable hy0
  have a3 : y * |Lap g0 y| ≤ 2 + 2 * m0 := Lap_decay0 g0_integrable zero_le_two (fun u hu => g0_le hu) hy0
  have a4 : y ^ 2 * |Lap (fun u => u * g0 u) y| ≤ 2 + 4 * m0 :=
    Lap_decay1 g0_integrable zero_le_two (fun u hu => g0_le hu) hy0
  have e : |v0' X| ≤ 1 / 2 * |Lap g0 y| + y * |Lap (fun u => u * g0 u) y| := by
    change |1 / 2 * Lap g0 y - y * Lap (fun u => u * g0 u) y| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hy0]; norm_num
  have := m0_nonneg
  rw [hX]
  calc (1 + 2 * y) * |v0' X| ≤ (1 + 2 * y) * (1 / 2 * |Lap g0 y| +
        y * |Lap (fun u => u * g0 u) y|) := by gcongr
    _ = 1 / 2 * |Lap g0 y| + y * |Lap (fun u => u * g0 u) y| + y * |Lap g0 y| +
        2 * (y ^ 2 * |Lap (fun u => u * g0 u) y|) := by ring
    _ ≤ _ := by linarith

theorem q0_eq (X : ℝ) : q0 X = 3 / 2 * Lap (fun u => u * g0 u) (X ^ 2 / 2) -
    X ^ 2 / 2 * Lap (fun u => u * (u * g0 u)) (X ^ 2 / 2) := by
  have key := g0_identity (X ^ 2 / 2)
  simp only [q0, v0]; linear_combination -key

theorem q0_bound (X : ℝ) : (1 + X ^ 2) * |q0 X| ≤ 20 + 20 * m0 := by
  set y := X ^ 2 / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hX : X ^ 2 = 2 * y := by rw [hy]; ring
  have i1 := integrable_id_mul g0_integrable
  have a1 : |Lap (fun u => u * g0 u) y| ≤ m0 := (Lap_abs_le i1 hy0).trans m0_ug0
  have a2 : y * |Lap (fun u => u * g0 u) y| ≤ m0 := Lap_mul_id_abs_le g0_integrable hy0
  have a3 : y * |Lap (fun u => u * (u * g0 u)) y| ≤ m0 :=
    (Lap_mul_id_abs_le i1 hy0).trans m0_ug0
  have a4 : y ^ 2 * |Lap (fun u => u * (u * g0 u)) y| ≤ 1 + 4 * m0 := by
    have := Lap_decay1 i1 zero_le_one (fun u hu => by
      rw [abs_mul, abs_of_nonneg hu.1.le]
      have := g0_le hu
      nlinarith [hu.1, hu.2, abs_nonneg (g0 u)]) hy0
    linarith [m0_ug0]
  have e : |q0 X| ≤ 3 / 2 * |Lap (fun u => u * g0 u) y| + y * |Lap (fun u => u * (u * g0 u)) y| := by
    rw [q0_eq]
    change |3 / 2 * Lap (fun u => u * g0 u) y - y * Lap (fun u => u * (u * g0 u)) y| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hy0]; norm_num
  have := m0_nonneg
  rw [hX]
  calc (1 + 2 * y) * |q0 X| ≤ (1 + 2 * y) * (3 / 2 * |Lap (fun u => u * g0 u) y| +
        y * |Lap (fun u => u * (u * g0 u)) y|) := by gcongr
    _ = 3 / 2 * |Lap (fun u => u * g0 u) y| + y * |Lap (fun u => u * (u * g0 u)) y| +
        3 * (y * |Lap (fun u => u * g0 u) y|) +
        2 * (y ^ 2 * |Lap (fun u => u * (u * g0 u)) y|) := by ring
    _ ≤ _ := by linarith

theorem v0_bound (X : ℝ) : (1 + |X|) * |v0 X| ≤ 50 + 50 * m0 := by
  have hm := m0_nonneg
  rcases le_total |X| 1 with h | h
  · have a1 : |Lap g0 (X ^ 2 / 2)| ≤ m0 := Lap_abs_le g0_integrable (by positivity)
    have : |v0 X| ≤ m0 := by
      unfold v0; rw [abs_mul, abs_div]
      have : |X| / |2| ≤ 1 := by rw [abs_two]; linarith
      calc |X| / |2| * _ ≤ 1 * m0 := by gcongr
        _ = m0 := one_mul _
    calc (1 + |X|) * |v0 X| ≤ (1 + 1) * m0 := by gcongr
      _ ≤ _ := by linarith
  · have h1 : |X| * |v0 X| ≤ 21 + 20 * m0 := by
      rw [← abs_mul]
      have e : X * v0 X = 1 - q0 X := by unfold q0; ring
      have := q0_bound X
      have h2 : |q0 X| ≤ 20 + 20 * m0 := by nlinarith [sq_nonneg X, abs_nonneg (q0 X)]
      rw [e]; refine (abs_sub _ _).trans ?_
      rw [abs_one]; linarith
    have h2 : |v0 X| ≤ |X| * |v0 X| := le_mul_of_one_le_left (abs_nonneg _) h
    linarith

/-- `C₀ = π Γ(3/4)/Γ(1/4)` -/
def C0 : ℝ := Real.pi * Real.Gamma (3/4) / Real.Gamma (1/4)

theorem integral_g0 : ∫ u in Ioo (0:ℝ) 1, u * g0 u * u ^ (-(1/2) : ℝ) =
    Real.Gamma (3/4) ^ 2 / √Real.pi := by
  have h1 := integral_sq_subst (fun y => 1 / 2 * (y ^ ((3/4 : ℝ) - 1) * (1 - y) ^ ((3/4 : ℝ) - 1)))
  rw [integral_const_mul, beta_integral (by norm_num) (by norm_num)] at h1
  have e : ∫ u in Ioo (0:ℝ) 1, u * g0 u * u ^ (-(1/2) : ℝ) = ∫ x in Ioo (0:ℝ) 1, 2 * x *
      (1 / 2 * ((x ^ 2) ^ ((3/4 : ℝ) - 1) * (1 - x ^ 2) ^ ((3/4 : ℝ) - 1))) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have h2 : (u ^ 2) ^ ((3/4 : ℝ) - 1) = u ^ (-(1/2) : ℝ) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.1.le]; norm_num
    simp only
    rw [h2]; unfold g0
    norm_num; ring
  rw [e, h1]
  have h3 : Real.Gamma (3/4 + 3/4) = √Real.pi / 2 := by
    have : (3/4 + 3/4 : ℝ) = 1/2 + 1 := by norm_num
    rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [h3]
  field_simp

theorem C0_eq : C0 = Real.Gamma (3/4) ^ 2 / √2 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1/4)
  have h1 : (1 - 1/4 : ℝ) = 3/4 := by norm_num
  have h2 : Real.sin (Real.pi * (1/4)) = √2 / 2 := by
    rw [mul_one_div, Real.sin_pi_div_four]
  rw [h1, h2] at h
  have p1 : 0 < Real.Gamma (1/4) := Real.Gamma_pos_of_pos (by norm_num)
  have p2 : 0 < Real.Gamma (3/4) := Real.Gamma_pos_of_pos (by norm_num)
  have s2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have s0 : 0 < √2 := by positivity
  have h' : Real.Gamma (1/4) * Real.Gamma (3/4) = Real.pi * √2 := by
    rw [h, div_div_eq_mul_div, div_eq_iff s0.ne']; linear_combination -Real.pi * s2
  unfold C0
  rw [div_eq_div_iff p1.ne' s0.ne']
  linear_combination (-Real.Gamma (3/4)) * h'

theorem integrable_of_bound {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ}
    (h : ∀ X, (1 + X ^ 2) * |f X| ≤ K) : Integrable f := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul K) hf.aestronglyMeasurable ?_
  refine Eventually.of_forall fun X => ?_
  rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith [h X]

theorem v0_continuous : Continuous v0 :=
  continuous_iff_continuousAt.2 fun X => (v0_hasDerivAt X).continuousAt

theorem v0'_continuous : Continuous v0' :=
  continuous_iff_continuousAt.2 fun X => (v0'_hasDerivAt X).continuousAt

theorem q0_continuous : Continuous q0 := by
  unfold q0; exact continuous_const.sub (continuous_id.mul v0_continuous)

theorem integral_q0 : IntegrableOn q0 (Ioi 0) ∧ ∫ X in Ioi (0:ℝ), q0 X = C0 := by
  have iq : Integrable q0 := integrable_of_bound q0_continuous q0_bound
  refine ⟨iq.integrableOn, ?_⟩
  have i1 := integrable_id_mul g0_integrable
  have hs2 : (0:ℝ) < √2 := by positivity
  have hs : √2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  -- weight integrable
  have iw : IntegrableOn (fun u => u * g0 u * u ^ (-(1/2) : ℝ)) (Ioo 0 1) := by
    refine Integrable.congr (f := fun u => g0 u * u ^ ((1/2) : ℝ)) ?_ ?_
    · refine Integrable.mul_bdd (c := 1) g0_integrable (by fun_prop) ?_
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
      exact Real.rpow_le_one hu.1.le hu.2.le (by norm_num)
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_)
      simp only
      have : u ^ ((1/2) : ℝ) = u * u ^ (-(1/2) : ℝ) := by
        nth_rewrite 2 [← Real.rpow_one u]
        rw [← Real.rpow_add hu.1]; norm_num
      rw [this]; ring
  obtain ⟨i2, h2⟩ := integral_Lap_sq iw
  -- `R(r) = r L₁(r²)`
  set R : ℝ → ℝ := fun r => r * Lap (fun u => u * g0 u) (r ^ 2) with hR
  have eq : ∀ r, q0 (√2 * r) = Lap (fun u => u * g0 u) (r ^ 2) + 1 / 2 *
      (Lap (fun u => u * g0 u) (r ^ 2) - 2 * r ^ 2 * Lap (fun u => u * (u * g0 u)) (r ^ 2)) := by
    intro r
    rw [q0_eq]
    have : (√2 * r) ^ 2 / 2 = r ^ 2 := by rw [mul_pow, hs]; ring
    rw [this]; ring
  have hRd : ∀ r, HasDerivAt R (Lap (fun u => u * g0 u) (r ^ 2) -
      2 * r ^ 2 * Lap (fun u => u * (u * g0 u)) (r ^ 2)) r := by
    intro r
    have e1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := hd_sq r
    refine ((hasDerivAt_id r).mul ((Lap_hasDerivAt i1 (r ^ 2)).comp r e1)).congr_deriv ?_
    simp only [id, Function.comp]; ring
  have iq2 : IntegrableOn (fun r => q0 (√2 * r)) (Ioi 0) :=
    (iq.comp_mul_left' hs2.ne').integrableOn
  have iR' : IntegrableOn (fun r => Lap (fun u => u * g0 u) (r ^ 2) -
      2 * r ^ 2 * Lap (fun u => u * (u * g0 u)) (r ^ 2)) (Ioi 0) := by
    refine ((iq2.sub i2).const_mul 2).congr (Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply]
    rw [eq]; ring
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have hb : ∀ r, 0 < r → |R r| ≤ m0 * r⁻¹ := by
      intro r hr
      have := Lap_mul_id_abs_le g0_integrable (sq_nonneg r)
      simp only [hR]
      rw [abs_mul, abs_of_pos hr, ← div_eq_mul_inv, le_div_iff₀ hr]
      calc _ = r ^ 2 * |Lap (fun u => u * g0 u) (r ^ 2)| := by ring
        _ ≤ _ := this
    refine squeeze_zero_norm' (a := fun r => m0 * r⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr using hb r hr
    · simpa using tendsto_inv_atTop_zero.const_mul m0
  have hR0 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun r _ => hRd r) iR' hRlim
  have hsub := integral_comp_mul_left_Ioi q0 0 hs2
  rw [mul_zero, smul_eq_mul] at hsub
  have e3 : ∫ r in Ioi (0:ℝ), q0 (√2 * r) = √Real.pi / 2 * (Real.Gamma (3/4) ^ 2 / √Real.pi) := by
    simp_rw [eq]
    rw [integral_add i2 (iR'.const_mul _), integral_const_mul, hR0, h2, integral_g0]
    simp [hR]
  rw [e3] at hsub
  rw [C0_eq]
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp at hsub ⊢
  nlinarith [hsub, hs]

end

end Tearing
