import Tearing.Inner
import Tearing.H1

/-! # Proposition 5.1: the inner variational problem and the dispersion function `H` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace Tearing

noncomputable section

variable {l : ℝ}

/-- a pair `(Φ, v)` of `H¹_loc[0,∞)` functions with `v(0)=0`, given by `Φ(0)`, `Φ'`, `v'`, for which the
functional of (5.1) is finite -/
structure InPair (A : ℂ) where
  p : ℂ
  g : ℝ → ℂ
  q : ℝ → ℂ
  hg : MemLp (fun X => g X - A) 2 μp
  hq : MemLp q 2 μp
  hw : MemLp (fun X => (p + ∫ t in (0:ℝ)..X, g t) - X * ∫ t in (0:ℝ)..X, q t) 2 μp

/-- `Φ` -/
def InPair.Φ {A : ℂ} (U : InPair A) (X : ℝ) : ℂ := U.p + ∫ t in (0:ℝ)..X, U.g t
/-- `v` -/
def InPair.v {A : ℂ} (U : InPair A) (X : ℝ) : ℂ := ∫ t in (0:ℝ)..X, U.q t

/-- the functional (5.1) -/
def Jin (l : ℝ) (A : ℂ) (U : InPair A) : ℝ := -2 * (conj A * U.Φ 0).re +
  ∫ X in Ioi (0:ℝ), (‖U.g X - A‖ ^ 2 + l * ‖U.Φ X - X * U.v X‖ ^ 2 + l ^ 2 * ‖U.q X‖ ^ 2)

theorem memLp_of_bound {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ} (h : ∀ X, 0 ≤ X → (1 + X) * |f X| ≤ K) :
    MemLp (fun X => (f X : ℂ)) 2 μp := by
  refine (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.comp hf).aestronglyMeasurable).2 ?_
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (K ^ 2)).integrableOn
    ((Complex.continuous_ofReal.comp hf).norm.pow 2).aestronglyMeasurable (ae_μp fun X hX => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖((f X : ℝ) : ℂ)‖ ^ 2 ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have h1 := h X hX.le
  have h2 : (1 + X ^ 2) ≤ (1 + X) ^ 2 := by nlinarith
  calc |f X| ^ 2 * (1 + X ^ 2) ≤ |f X| ^ 2 * (1 + X) ^ 2 := by gcongr
    _ = ((1 + X) * |f X|) ^ 2 := by ring
    _ ≤ K ^ 2 := by have : 0 ≤ (1 + X) * |f X| := by positivity
                    gcongr

theorem IB.mem {K : ℝ} (hl : 0 < l) (h : IB K l) : MemLp (fun X => (hi' l X : ℂ)) 2 μp ∧
    MemLp (fun X => (wi l X : ℂ)) 2 μp ∧ MemLp (fun X => (V1 l X : ℂ)) 2 μp := by
  refine ⟨memLp_of_bound (K := K) (continuous_iff_continuousAt.2 fun X => (hi'_deriv hl X).continuousAt) fun X hX => ?_,
    memLp_of_bound (K := 2 * K) (wi_cont hl) fun X hX => ?_, memLp_of_bound (K := 2 * K) (V1_cont hl) fun X hX => ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)) (h.h_le X hX)
  · have := h.w_le X hX
    have h2 : (1 + X) * |wi l X| ≤ (2 * (1 + X ^ 2) ^ 2) * |wi l X| :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (X - 1), sq_nonneg X, sq_nonneg (X ^ 2)]) (abs_nonneg _)
    linarith
  · have := h.V1_le X hX
    have h2 : (1 + X) * |V1 l X| ≤ (2 * (1 + X ^ 2)) * |V1 l X| :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (X - 1), sq_nonneg X]) (abs_nonneg _)
    linarith

theorem prim_cast {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (X : ℝ) :
    (f X : ℂ) = f 0 + ∫ t in (0:ℝ)..X, (f' t : ℂ) := by
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable _ _)]; push_cast; ring

theorem prim_growth {g : ℝ → ℂ} (hg : MemLp g 2 μp) (a0 : ℂ) {X : ℝ} (hX : 0 ≤ X) :
    ‖a0 + ∫ t in (0:ℝ)..X, g t‖ ≤ (‖a0‖ + √(∫ x in Ioi (0:ℝ), ‖g x‖ ^ 2)) * (1 + X) := by
  have h1 := norm_integral_le_sqrt hg le_rfl hX
  rw [sub_zero] at h1
  have h2 : √X ≤ 1 + X := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h3 := norm_nonneg a0
  have h4 := Real.sqrt_nonneg (∫ x in Ioi (0:ℝ), ‖g x‖ ^ 2)
  refine (norm_add_le _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right h2 h4]

/-- the weak form of the layer equations -/
theorem inner_cross (hl : 0 < l) {K : ℝ} (hB : IB K l) {a' b' : ℝ → ℂ} (ha : MemLp a' 2 μp) (hb : MemLp b' 2 μp)
    (a0 b0 : ℂ) (hw : MemLp (fun X => (a0 + ∫ t in (0:ℝ)..X, a' t) - X * (b0 + ∫ t in (0:ℝ)..X, b' t)) 2 μp) :
    IntegrableOn (fun X => (hi' l X : ℂ) * a' X + l * (wi l X * ((a0 + ∫ t in (0:ℝ)..X, a' t) -
      X * (b0 + ∫ t in (0:ℝ)..X, b' t))) + l ^ 2 * (V1 l X * b' X)) (Ioi 0) ∧
    ∫ X in Ioi (0:ℝ), ((hi' l X : ℂ) * a' X + l * (wi l X * ((a0 + ∫ t in (0:ℝ)..X, a' t) -
      X * (b0 + ∫ t in (0:ℝ)..X, b' t))) + l ^ 2 * (V1 l X * b' X)) = a0 - l ^ 2 * V1 l 0 * b0 := by
  obtain ⟨m1, m2, m3⟩ := hB.mem hl
  have int2 : ∀ {f g : ℝ → ℂ}, MemLp f 2 μp → MemLp g 2 μp → IntegrableOn (fun X => f X * g X) (Ioi 0) :=
    fun hf hg => hf.integrable_mul hg
  have i1 := int2 m1 ha
  have i2 := (int2 m2 hw).const_mul (l:ℂ)
  have i3 := (int2 m3 hb).const_mul ((l:ℂ) ^ 2)
  have hi : IntegrableOn (fun X => (hi' l X : ℂ) * a' X + l * (wi l X * ((a0 + ∫ t in (0:ℝ)..X, a' t) -
      X * (b0 + ∫ t in (0:ℝ)..X, b' t))) + l ^ 2 * (V1 l X * b' X)) (Ioi 0) := (i1.add i2).add i3
  refine ⟨hi, ?_⟩
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id) ?_
  have hR : ∀ R, 0 ≤ R → ∫ X in (0:ℝ)..R, ((hi' l X : ℂ) * a' X + l * (wi l X * ((a0 + ∫ t in (0:ℝ)..X, a' t) -
      X * (b0 + ∫ t in (0:ℝ)..X, b' t))) + l ^ 2 * (V1 l X * b' X)) =
      hi' l R * (a0 + ∫ t in (0:ℝ)..R, a' t) + l ^ 2 * (V1 l R * (b0 + ∫ t in (0:ℝ)..R, b' t)) +
        (a0 - l ^ 2 * V1 l 0 * b0) := by
    intro R hR
    have ia := intInt_of_memLp ha le_rfl hR
    have ib := intInt_of_memLp hb le_rfl hR
    have cw := wi_cont hl
    have c1 : Continuous fun X => l * wi l X := continuous_const.mul cw
    have c2 : Continuous fun X => -(X * wi l X) / l := ((continuous_id.mul cw).neg).div_const _
    have e1 := prim_cast (hi'_deriv hl) c1
    have e2 := prim_cast (V1_deriv hl) c2
    rw [hi'_zero] at e1
    have p1 := prim_mul hR ((Complex.continuous_ofReal.comp c1).intervalIntegrable 0 R) ia ((-1 : ℝ) : ℂ) a0
    have p2 := prim_mul hR ((Complex.continuous_ofReal.comp c2).intervalIntegrable 0 R) ib (V1 l 0 : ℂ) b0
    simp only [Function.comp] at p1 p2
    simp_rw [← e1] at p1
    simp_rw [← e2] at p2
    have cA : ContinuousOn (fun X => a0 + ∫ t in (0:ℝ)..X, a' t) (uIcc 0 R) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' ia left_mem_uIcc)
    have cB : ContinuousOn (fun X => b0 + ∫ t in (0:ℝ)..X, b' t) (uIcc 0 R) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' ib left_mem_uIcc)
    have ch : Continuous fun X => (hi' l X : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun X => (hi'_deriv hl X).continuousAt)
    have cv : Continuous fun X => (V1 l X : ℂ) := Complex.continuous_ofReal.comp (V1_cont hl)
    have q1 : IntervalIntegrable (fun X => ((l * wi l X : ℝ) : ℂ) * (a0 + ∫ t in (0:ℝ)..X, a' t) + hi' l X * a' X) volume 0 R :=
      (((Complex.continuous_ofReal.comp c1).continuousOn.mul cA).intervalIntegrable).add (ia.continuousOn_mul ch.continuousOn)
    have q2 : IntervalIntegrable (fun X => ((-(X * wi l X) / l : ℝ) : ℂ) * (b0 + ∫ t in (0:ℝ)..X, b' t) + V1 l X * b' X) volume 0 R :=
      (((Complex.continuous_ofReal.comp c2).continuousOn.mul cB).intervalIntegrable).add (ib.continuousOn_mul cv.continuousOn)
    have hlc : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have : ∫ X in (0:ℝ)..R, ((hi' l X : ℂ) * a' X + l * (wi l X * ((a0 + ∫ t in (0:ℝ)..X, a' t) -
      X * (b0 + ∫ t in (0:ℝ)..X, b' t))) + l ^ 2 * (V1 l X * b' X)) =
      (∫ X in (0:ℝ)..R, (((l * wi l X : ℝ) : ℂ) * (a0 + ∫ t in (0:ℝ)..X, a' t) + hi' l X * a' X)) +
      l ^ 2 * ∫ X in (0:ℝ)..R, (((-(X * wi l X) / l : ℝ) : ℂ) * (b0 + ∫ t in (0:ℝ)..X, b' t) + V1 l X * b' X) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add q1 (q2.const_mul _)]
      apply intervalIntegral.integral_congr
      intro X _
      simp only; push_cast; field_simp; ring
    rw [this]
    push_cast at p1 p2 ⊢
    linear_combination -p1 - (l:ℂ) ^ 2 * p2
  set Na := ‖a0‖ + √(∫ x in Ioi (0:ℝ), ‖a' x‖ ^ 2) with hNa
  set Nb := ‖b0‖ + √(∫ x in Ioi (0:ℝ), ‖b' x‖ ^ 2) with hNb
  have hNa0 : 0 ≤ Na := by positivity
  have hNb0 : 0 ≤ Nb := by positivity
  have hK : 0 ≤ K := (mul_nonneg (by norm_num) (abs_nonneg _)).trans (hB.h_le 0 le_rfl)
  have t0 : Tendsto (fun R : ℝ => (K * Na + l ^ 2 * (2 * K * Nb)) / (1 + R)) atTop (𝓝 0) :=
    (tendsto_const_nhds).div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  have t1 : Tendsto (fun R => hi' l R * (a0 + ∫ t in (0:ℝ)..R, a' t) + l ^ 2 * (V1 l R * (b0 + ∫ t in (0:ℝ)..R, b' t)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ t0
    filter_upwards [eventually_ge_atTop 0] with R hR0
    have hR1 : 0 < 1 + R := by linarith
    rw [le_div_iff₀ hR1]
    have g1 := prim_growth ha a0 hR0
    have g2 := prim_growth hb b0 hR0
    rw [← hNa] at g1; rw [← hNb] at g2
    have g3 := hB.h_le R hR0
    have g4 := hB.V1_le R hR0
    have g5 := abs_nonneg (hi' l R); have g6 := abs_nonneg (V1 l R)
    have n1 : ‖(hi' l R : ℂ) * (a0 + ∫ t in (0:ℝ)..R, a' t) + l ^ 2 * (V1 l R * (b0 + ∫ t in (0:ℝ)..R, b' t))‖ ≤
        |hi' l R| * (Na * (1 + R)) + l ^ 2 * (|V1 l R| * (Nb * (1 + R))) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hl.le, Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
    have n2 : (1 + R) ^ 2 * |V1 l R| ≤ 2 * K := by
      have : (1 + R) ^ 2 * |V1 l R| ≤ (2 * (1 + R ^ 2)) * |V1 l R| :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (R - 1)]) g6
      linarith
    calc _ ≤ (|hi' l R| * (Na * (1 + R)) + l ^ 2 * (|V1 l R| * (Nb * (1 + R)))) * (1 + R) := by gcongr
      _ = Na * ((1 + R) ^ 2 * |hi' l R|) + l ^ 2 * (Nb * ((1 + R) ^ 2 * |V1 l R|)) := by ring
      _ ≤ Na * K + l ^ 2 * (Nb * (2 * K)) := by gcongr
      _ = _ := by ring
  have t2 := t1.add_const (a0 - (l:ℂ) ^ 2 * V1 l 0 * b0)
  rw [zero_add] at t2
  refine t2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR0
  exact (hR R hR0).symm

theorem Vi_cast (hl : 0 < l) (X : ℝ) : (Vi l X : ℂ) = ∫ t in (0:ℝ)..X, (V1 l t : ℂ) := by
  have := prim_cast (Vi_deriv hl) (V1_cont hl) X
  rw [this, Vi_zero]; simp

theorem gi_cast (hl : 0 < l) (X : ℝ) : ((gi l X + Hd l : ℝ) : ℂ) = wi l 0 + ∫ t in (0:ℝ)..X, (hi' l t : ℂ) := by
  have := prim_cast (gi_deriv hl) (continuous_iff_continuousAt.2 fun X => (hi'_deriv hl X).continuousAt) X
  push_cast
  rw [this]; simp [gi, Vi_zero]; ring

/-- the energy of the explicit solution -/
theorem inner_self (hl : 0 < l) {K : ℝ} (hB : IB K l) :
    IntegrableOn (fun X => hi' l X ^ 2 + l * wi l X ^ 2 + l ^ 2 * V1 l X ^ 2) (Ioi 0) ∧
    ∫ X in Ioi (0:ℝ), (hi' l X ^ 2 + l * wi l X ^ 2 + l ^ 2 * V1 l X ^ 2) = 2 * wi l 0 - Hd l := by
  obtain ⟨m1, m2, m3⟩ := hB.mem hl
  have e : ∀ X : ℝ, ((wi l 0 : ℂ) + ∫ t in (0:ℝ)..X, (hi' l t : ℂ)) - X * (-1 + ∫ t in (0:ℝ)..X, (V1 l t : ℂ)) = wi l X := by
    intro X
    rw [← gi_cast hl, ← Vi_cast hl]; unfold gi; push_cast; ring
  obtain ⟨h1, h2⟩ := inner_cross hl hB m1 m3 (wi l 0) (-1) (by simp_rw [e]; exact m2)
  simp_rw [e] at h1 h2
  have e2 : ∀ X, (hi' l X : ℂ) * hi' l X + l * (wi l X * wi l X) + l ^ 2 * (V1 l X * V1 l X) =
      ((hi' l X ^ 2 + l * wi l X ^ 2 + l ^ 2 * V1 l X ^ 2 : ℝ) : ℂ) := by intro X; push_cast; ring
  simp_rw [e2] at h1 h2
  have i1 : IntegrableOn (fun X => hi' l X ^ 2 + l * wi l X ^ 2 + l ^ 2 * V1 l X ^ 2) (Ioi 0) := by
    have := h1.re; simp only [RCLike.re_to_complex, Complex.ofReal_re] at this; exact this
  refine ⟨i1, ?_⟩
  rw [integral_complex_ofReal] at h2
  have h3 : ((∫ X in Ioi (0:ℝ), (hi' l X ^ 2 + l * wi l X ^ 2 + l ^ 2 * V1 l X ^ 2) : ℝ) : ℂ) =
      ((wi l 0 + l ^ 2 * V1 l 0 : ℝ) : ℂ) := by rw [h2]; push_cast; ring
  have h4 := Complex.ofReal_injective h3
  rw [h4, ← gi_zero hl]; ring

/-- **Proposition 5.1**, exact form: `J(U) = -H(λ)|A|² + (a nonnegative form in the deviation)` -/
theorem Jin_eq (hl : 0 < l) {K : ℝ} (hB : IB K l) {A : ℂ} (U : InPair A) :
    IntegrableOn (fun X => ‖U.g X - A * (1 + hi' l X)‖ ^ 2 + l * ‖U.Φ X - X * U.v X - A * wi l X‖ ^ 2 +
      l ^ 2 * ‖U.q X - A * V1 l X‖ ^ 2) (Ioi 0) ∧
    Jin l A U = -(Hd l * ‖A‖ ^ 2) + ∫ X in Ioi (0:ℝ), (‖U.g X - A * (1 + hi' l X)‖ ^ 2 +
      l * ‖U.Φ X - X * U.v X - A * wi l X‖ ^ 2 + l ^ 2 * ‖U.q X - A * V1 l X‖ ^ 2) := by
  obtain ⟨m1, m2, m3⟩ := hB.mem hl
  obtain ⟨s1, s2⟩ := inner_self hl hB
  -- deviations
  have ma : MemLp (fun X => (U.g X - A) - A * hi' l X) 2 μp := U.hg.sub (m1.const_mul A)
  have mb : MemLp (fun X => U.q X - A * V1 l X) 2 μp := U.hq.sub (m3.const_mul A)
  set a0 : ℂ := U.p - A * wi l 0 with ha0
  have ew : ∀ X, 0 ≤ X → (a0 + ∫ t in (0:ℝ)..X, ((U.g t - A) - A * hi' l t)) - X * (0 + ∫ t in (0:ℝ)..X, (U.q t - A * V1 l t)) =
      U.Φ X - X * U.v X - A * wi l X := by
    intro X hX
    have ig := intInt_of_memLp U.hg le_rfl hX
    have iq := intInt_of_memLp U.hq le_rfl hX
    have i1 := intInt_of_memLp m1 le_rfl hX
    have i3 := intInt_of_memLp m3 le_rfl hX
    have ig' : IntervalIntegrable U.g volume 0 X := by
      have := ig.add (intervalIntegrable_const (c := A)); simpa using this
    rw [intervalIntegral.integral_sub ig (i1.const_mul A), intervalIntegral.integral_sub iq (i3.const_mul A),
      intervalIntegral.integral_sub ig' intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← Vi_cast hl, intervalIntegral.integral_const]
    have := gi_cast hl X
    have e : ∫ t in (0:ℝ)..X, (hi' l t : ℂ) = ((gi l X + Hd l : ℝ) : ℂ) - wi l 0 := by rw [this]; ring
    rw [e, ha0]
    unfold InPair.Φ InPair.v gi
    rw [sub_zero, Complex.real_smul]; push_cast; ring
  have mw : MemLp (fun X => U.Φ X - X * U.v X - A * wi l X) 2 μp := U.hw.sub (m2.const_mul A)
  have hcr := inner_cross hl hB ma mb a0 0 ((memLp_congr_ae (ae_μp fun X hX => ew X hX.le)).2 mw)
  obtain ⟨c1, c2⟩ := hcr
  rw [mul_zero, sub_zero] at c2
  have sq2 : ∀ {f : ℝ → ℂ}, MemLp f 2 μp → IntegrableOn (fun X => ‖f X‖ ^ 2) (Ioi 0) := fun hf =>
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have i0 : IntegrableOn (fun X => ‖U.g X - A * (1 + hi' l X)‖ ^ 2 + l * ‖U.Φ X - X * U.v X - A * wi l X‖ ^ 2 +
      l ^ 2 * ‖U.q X - A * V1 l X‖ ^ 2) (Ioi 0) := by
    refine ((sq2 ma).add ((sq2 mw).const_mul l)).add ((sq2 mb).const_mul (l ^ 2)) |>.congr ?_
    refine Eventually.of_forall fun X => ?_
    simp only [Pi.add_apply]
    rw [show U.g X - A - A * hi' l X = U.g X - A * (1 + hi' l X) by ring]
  refine ⟨i0, ?_⟩
  have c3 := (c1.const_mul (conj A)).re
  have c4 : ∫ X in Ioi (0:ℝ), (conj A * ((hi' l X : ℂ) * ((U.g X - A) - A * hi' l X) + l * (wi l X * ((a0 + ∫ t in (0:ℝ)..X, ((U.g t - A) - A * hi' l t)) -
      X * (0 + ∫ t in (0:ℝ)..X, (U.q t - A * V1 l t)))) + l ^ 2 * (V1 l X * (U.q X - A * V1 l X)))).re = (conj A * a0).re := by
    have := integral_re (c1.const_mul (conj A))
    rw [integral_const_mul, c2] at this
    exact this
  have key : ∀ X > 0, ‖U.g X - A‖ ^ 2 + l * ‖U.Φ X - X * U.v X‖ ^ 2 + l ^ 2 * ‖U.q X‖ ^ 2 =
      ‖A‖ ^ 2 * (hi' l X ^ 2 + l * wi l X ^ 2 + l ^ 2 * V1 l X ^ 2) +
      2 * (conj A * ((hi' l X : ℂ) * ((U.g X - A) - A * hi' l X) + l * (wi l X * ((a0 + ∫ t in (0:ℝ)..X, ((U.g t - A) - A * hi' l t)) -
      X * (0 + ∫ t in (0:ℝ)..X, (U.q t - A * V1 l t)))) + l ^ 2 * (V1 l X * (U.q X - A * V1 l X)))).re +
      (‖U.g X - A * (1 + hi' l X)‖ ^ 2 + l * ‖U.Φ X - X * U.v X - A * wi l X‖ ^ 2 + l ^ 2 * ‖U.q X - A * V1 l X‖ ^ 2) := by
    intro X hX
    rw [ew X hX.le]
    have ex : ∀ (z : ℂ) (t : ℝ), ‖z‖ ^ 2 = ‖A‖ ^ 2 * t ^ 2 + 2 * (conj A * (t * (z - A * t))).re + ‖z - A * t‖ ^ 2 := by
      intro z t
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    have x1 := ex (U.g X - A) (hi' l X)
    have x2 := ex (U.Φ X - X * U.v X) (wi l X)
    have x3 := ex (U.q X) (V1 l X)
    have e1 : U.g X - A * (1 + hi' l X) = U.g X - A - A * hi' l X := by ring
    rw [e1, x1, x2, x3]
    have e2 : (conj A * ((hi' l X : ℂ) * (U.g X - A - A * hi' l X) + l * (wi l X * (U.Φ X - X * U.v X - A * wi l X)) +
        l ^ 2 * (V1 l X * (U.q X - A * V1 l X)))).re = (conj A * (hi' l X * (U.g X - A - A * hi' l X))).re +
        l * (conj A * (wi l X * (U.Φ X - X * U.v X - A * wi l X))).re + l ^ 2 * (conj A * (V1 l X * (U.q X - A * V1 l X))).re := by
      have : conj A * ((hi' l X : ℂ) * (U.g X - A - A * hi' l X) + l * (wi l X * (U.Φ X - X * U.v X - A * wi l X)) +
        l ^ 2 * (V1 l X * (U.q X - A * V1 l X))) = conj A * (hi' l X * (U.g X - A - A * hi' l X)) +
        (l : ℝ) * (conj A * (wi l X * (U.Φ X - X * U.v X - A * wi l X))) + ((l ^ 2 : ℝ) : ℂ) * (conj A * (V1 l X * (U.q X - A * V1 l X))) := by
        push_cast; ring
      rw [this, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [e2]; ring
  have hint : ∫ X in Ioi (0:ℝ), (‖U.g X - A‖ ^ 2 + l * ‖U.Φ X - X * U.v X‖ ^ 2 + l ^ 2 * ‖U.q X‖ ^ 2) =
      ‖A‖ ^ 2 * (2 * wi l 0 - Hd l) + 2 * (conj A * a0).re + ∫ X in Ioi (0:ℝ), (‖U.g X - A * (1 + hi' l X)‖ ^ 2 +
      l * ‖U.Φ X - X * U.v X - A * wi l X‖ ^ 2 + l ^ 2 * ‖U.q X - A * V1 l X‖ ^ 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun X (hX : X ∈ Ioi (0:ℝ)) => key X hX)]
    refine (integral_add ((s1.const_mul _).add (c3.const_mul 2)) i0).trans ?_
    congr 1
    refine (integral_add (s1.const_mul _) (c3.const_mul 2)).trans ?_
    rw [integral_const_mul, integral_const_mul, s2]
    congr 2
  unfold Jin
  rw [hint]
  have e0 : U.Φ 0 = U.p := by simp [InPair.Φ]
  have e3 : (conj A * a0).re = (conj A * U.p).re - ‖A‖ ^ 2 * wi l 0 := by
    rw [ha0, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]; ring
  rw [e0, e3]; ring

/-- the minimiser -/
def Umin (hl : 0 < l) {K : ℝ} (hB : IB K l) (A : ℂ) : InPair A where
  p := A * wi l 0
  g := fun X => A * (1 + hi' l X)
  q := fun X => A * V1 l X
  hg := by
    have := (hB.mem hl).1.const_mul A
    refine (memLp_congr_ae (Eventually.of_forall fun X => ?_)).1 this
    ring
  hq := (hB.mem hl).2.2.const_mul A
  hw := by
    refine (memLp_congr_ae (Eventually.of_forall fun X => ?_)).1 ((hB.mem hl).2.1.const_mul A)
    have ch : Continuous fun X => (hi' l X : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun X => (hi'_deriv hl X).continuousAt)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← Vi_cast hl,
      intervalIntegral.integral_add intervalIntegrable_const (ch.intervalIntegrable _ _), intervalIntegral.integral_const]
    have := gi_cast hl X
    have e : ∫ t in (0:ℝ)..X, (hi' l t : ℂ) = ((gi l X + Hd l : ℝ) : ℂ) - wi l 0 := by rw [this]; ring
    rw [e]; unfold gi
    rw [sub_zero, Complex.real_smul]; push_cast; ring

/-- **Proposition 5.1**: the minimum of `J` is `-H(λ)|A|²`. -/
theorem Jin_isLeast (hl : 0 < l) (A : ℂ) : IsLeast (range (Jin l A)) (-(Hd l * ‖A‖ ^ 2)) := by
  obtain ⟨K, -, hB⟩ := inner_bounds hl le_rfl
  have hB := hB l le_rfl le_rfl
  constructor
  · refine ⟨Umin hl hB A, ?_⟩
    rw [(Jin_eq hl hB _).2]
    have e : ∀ X > 0, ‖(Umin hl hB A).g X - A * (1 + hi' l X)‖ ^ 2 + l * ‖(Umin hl hB A).Φ X - X * (Umin hl hB A).v X -
        A * wi l X‖ ^ 2 + l ^ 2 * ‖(Umin hl hB A).q X - A * V1 l X‖ ^ 2 = 0 := by
      intro X hX
      have ch : Continuous fun X => (hi' l X : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun X => (hi'_deriv hl X).continuousAt)
      have e1 : (Umin hl hB A).Φ X - X * (Umin hl hB A).v X - A * wi l X = 0 := by
        simp only [InPair.Φ, InPair.v, Umin]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← Vi_cast hl,
          intervalIntegral.integral_add intervalIntegrable_const (ch.intervalIntegrable _ _), intervalIntegral.integral_const]
        have := gi_cast hl X
        have e : ∫ t in (0:ℝ)..X, (hi' l t : ℂ) = ((gi l X + Hd l : ℝ) : ℂ) - wi l 0 := by rw [this]; ring
        rw [e]; unfold gi
        rw [sub_zero, Complex.real_smul]; push_cast; ring
      rw [e1]; simp [Umin]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun X (hX : X ∈ Ioi (0:ℝ)) => e X hX)]; simp
  · rintro _ ⟨U, rfl⟩
    rw [(Jin_eq hl hB U).2]
    have : 0 ≤ ∫ X in Ioi (0:ℝ), (‖U.g X - A * (1 + hi' l X)‖ ^ 2 +
      l * ‖U.Φ X - X * U.v X - A * wi l X‖ ^ 2 + l ^ 2 * ‖U.q X - A * V1 l X‖ ^ 2) :=
      integral_nonneg fun X => by positivity
    linarith

theorem Hd_one : Hd 1 = 0 := by rw [Hd_eq one_pos]; simp [al]

theorem Hd_continuousOn : ContinuousOn Hd (Ioi 0) := by
  have h : ContinuousOn (fun l => -2 * √l * al l / vn l) (Ioi 0) := by
    refine ContinuousOn.div ?_ vn_continuousOn (fun x hx => (vn_pos hx).ne')
    refine (continuousOn_const.mul Real.continuous_sqrt.continuousOn).mul ?_
    intro l hl
    exact (((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hl))).sub continuousAt_const).div_const _).continuousWithinAt
  exact h.congr fun l hl => Hd_eq hl

/-- `H` is strictly decreasing -/
theorem Hd_strictAnti : StrictAntiOn Hd (Ioi 0) := by
  intro l hl l' hl' h
  have hl : 0 < l := hl
  have hl' : 0 < l' := hl'
  obtain ⟨K, -, hB⟩ := inner_bounds hl' le_rfl
  have hB := hB l' le_rfl le_rfl
  obtain ⟨⟨U, hU⟩, -⟩ := Jin_isLeast hl' 1
  obtain ⟨-, h2⟩ := Jin_isLeast hl 1
  have h3 := h2 ⟨Umin hl' hB 1, rfl⟩
  -- the value of `J_{λ'}` and `J_λ` on the minimiser of `J_{λ'}`
  obtain ⟨s1, s2⟩ := inner_self hl' hB
  obtain ⟨m1, m2, m3⟩ := hB.mem hl'
  have ch : Continuous fun X => (hi' l' X : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun X => (hi'_deriv hl' X).continuousAt)
  have ew : ∀ X, (Umin hl' hB 1).Φ X - X * (Umin hl' hB 1).v X = wi l' X := by
    intro X
    simp only [InPair.Φ, InPair.v, Umin]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← Vi_cast hl',
      intervalIntegral.integral_add intervalIntegrable_const (ch.intervalIntegrable _ _), intervalIntegral.integral_const]
    have := gi_cast hl' X
    have e : ∫ t in (0:ℝ)..X, (hi' l' t : ℂ) = ((gi l' X + Hd l' : ℝ) : ℂ) - wi l' 0 := by rw [this]; ring
    rw [e]; unfold gi
    rw [sub_zero, Complex.real_smul]; push_cast; ring
  have e : Jin l 1 (Umin hl' hB 1) = -2 * wi l' 0 + ∫ X in Ioi (0:ℝ), (hi' l' X ^ 2 + l * wi l' X ^ 2 + l ^ 2 * V1 l' X ^ 2) := by
    unfold Jin
    congr 1
    · simp [InPair.Φ, Umin]
    · apply integral_congr_ae
      refine Eventually.of_forall fun X => ?_
      simp only
      rw [ew X]
      have : (Umin hl' hB 1).g X - 1 = (hi' l' X : ℂ) := by simp [Umin]
      rw [this]
      have : (Umin hl' hB 1).q X = (V1 l' X : ℂ) := by simp [Umin]
      rw [this]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e] at h3
  have sqi : ∀ {f : ℝ → ℝ}, MemLp (fun X => (f X : ℂ)) 2 μp → IntegrableOn (fun X => f X ^ 2) (Ioi 0) := fun hf => by
    have := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at this; exact this
  have i1 : IntegrableOn (fun X => hi' l' X ^ 2 + l * wi l' X ^ 2 + l ^ 2 * V1 l' X ^ 2) (Ioi 0) :=
    ((sqi m1).add ((sqi m2).const_mul l)).add ((sqi m3).const_mul (l ^ 2))
  have hv : 0 < ∫ X in Ioi (0:ℝ), V1 l' X ^ 2 := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) (fun h0 => ?_)
    have h4 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (sqi m3)).1 h0.symm
    have h5 : ∫ X in Ioi (0:ℝ), V1 l' X = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h4] with X hX
      exact pow_eq_zero_iff two_ne_zero |>.1 hX
    rw [(V1_integral hl').2] at h5; exact one_ne_zero h5
  have h6 : (∫ X in Ioi (0:ℝ), (hi' l' X ^ 2 + l * wi l' X ^ 2 + l ^ 2 * V1 l' X ^ 2)) +
      (l' ^ 2 - l ^ 2) * ∫ X in Ioi (0:ℝ), V1 l' X ^ 2 ≤
      ∫ X in Ioi (0:ℝ), (hi' l' X ^ 2 + l' * wi l' X ^ 2 + l' ^ 2 * V1 l' X ^ 2) := by
    rw [← integral_const_mul, ← integral_add i1 ((sqi m3).const_mul _)]
    refine integral_mono (i1.add ((sqi m3).const_mul _)) s1 fun X => ?_
    have : l * wi l' X ^ 2 ≤ l' * wi l' X ^ 2 := by gcongr
    simp only; linarith
  rw [s2] at h6
  have h7 : 0 < (l' ^ 2 - l ^ 2) * ∫ X in Ioi (0:ℝ), V1 l' X ^ 2 := mul_pos (by nlinarith) hv
  simp only [norm_one, one_pow, mul_one] at h3
  linarith

/-- `H(0+) = +∞` -/
theorem Hd_tendsto : Tendsto Hd (𝓝[>] 0) atTop := by
  have hπ := Real.pi_pos
  -- `Γ(α+3/2)/Γ(α+1) → Γ(5/4)/Γ(3/4)`, and the prefactor is `λ^{-5/4}(1-λ^{3/2})`
  have e : ∀ᶠ l in 𝓝[>] (0:ℝ), Hd l = l ^ (-(5/4):ℝ) * ((4 / Real.pi) * (1 - l ^ (3/2:ℝ)) *
      (Real.Gamma (al l + 3/2) / Real.Gamma (al l + 1))) := by
    filter_upwards [self_mem_nhdsWithin] with l hl
    have hl : 0 < l := hl
    have ha := al_gt hl
    have g1 : 0 < Real.Gamma (al l + 1) := Real.Gamma_pos_of_pos (by linarith)
    have g2 : 0 < Real.Gamma (al l + 3/2) := Real.Gamma_pos_of_pos (by linarith)
    have h54 : 0 < l ^ (5/4:ℝ) := by positivity
    have h3 : l ^ (7/4:ℝ) = √l * l ^ (5/4:ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hl]; norm_num
    have h4 : 0 < √l := Real.sqrt_pos.2 hl
    have h5 : 1 - l ^ (3/2:ℝ) = -4 * al l := by unfold al; ring
    rw [Hd_eq hl, h5, Real.rpow_neg hl.le]
    unfold vn; rw [h3]
    set G1 := Real.Gamma (al l + 1)
    set G2 := Real.Gamma (al l + 3/2)
    field_simp; ring
  refine Tendsto.congr' (e.mono fun l h => h.symm) ?_
  have c0 : Tendsto (fun l : ℝ => l ^ (3/2:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (3/2) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ca : Tendsto al (𝓝[>] 0) (𝓝 (-(1/4))) := by
    have := (c0.sub_const 1).div_const 4
    norm_num at this ⊢; exact this
  have c1 : Tendsto (fun l => Real.Gamma (al l + 1)) (𝓝[>] 0) (𝓝 (Real.Gamma (3/4))) := by
    refine (gamma_cont (by norm_num)).tendsto.comp ?_
    have := ca.add_const 1; norm_num at this ⊢; exact this
  have c2 : Tendsto (fun l => Real.Gamma (al l + 3/2)) (𝓝[>] 0) (𝓝 (Real.Gamma (5/4))) := by
    refine (gamma_cont (by norm_num)).tendsto.comp ?_
    have := ca.add_const (3/2); norm_num at this ⊢; exact this
  have g1 : 0 < Real.Gamma (3/4) := Real.Gamma_pos_of_pos (by norm_num)
  have g2 : 0 < Real.Gamma (5/4) := Real.Gamma_pos_of_pos (by norm_num)
  refine Tendsto.atTop_mul_pos (C := (4 / Real.pi) * (1 - 0) * (Real.Gamma (5/4) / Real.Gamma (3/4))) (by positivity)
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)) ((tendsto_const_nhds.mul (tendsto_const_nhds.sub c0)).mul (c2.div c1 g1.ne'))

/-- for `μ ≥ 0` there is exactly one `λ ∈ (0,1]` with `H(λ) = μ` -/
theorem lam_exists {μ : ℝ} (hμ : 0 ≤ μ) : ∃! l : ℝ, l ∈ Ioc (0:ℝ) 1 ∧ Hd l = μ := by
  obtain ⟨l0, h1, h2⟩ := ((Hd_tendsto.eventually_ge_atTop μ).and (Ioo_mem_nhdsGT one_pos)).exists
  have h3 : μ ∈ Icc (Hd 1) (Hd l0) := ⟨by rw [Hd_one]; exact hμ, h1⟩
  obtain ⟨l, hl, e⟩ := intermediate_value_Icc' h2.2.le (Hd_continuousOn.mono fun x hx => lt_of_lt_of_le h2.1 hx.1) h3
  refine ⟨l, ⟨⟨lt_of_lt_of_le h2.1 hl.1, hl.2⟩, e⟩, ?_⟩
  rintro l' ⟨h4, h5⟩
  exact Hd_strictAnti.injOn h4.1 (lt_of_lt_of_le h2.1 hl.1) (h5.trans e.symm)

/-- `λ(μ)`: the solution in `(0,1]` of `H(λ) = μ` -/
def lam (μ : ℝ) : ℝ := if h : 0 ≤ μ then (lam_exists h).choose else 1

theorem lam_spec {μ : ℝ} (hμ : 0 ≤ μ) : 0 < lam μ ∧ lam μ ≤ 1 ∧ Hd (lam μ) = μ := by
  have h := (lam_exists hμ).choose_spec.1
  have e : lam μ = (lam_exists hμ).choose := dif_pos hμ
  rw [e]; exact ⟨h.1.1, h.1.2, h.2⟩

end

end Tearing
