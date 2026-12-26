import Tearing.InnerSol
import Tearing.Util

/-! # The varying-flux layer functions and the dispersion function `H` -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

/-- `α = (λ^{3/2} - 1)/4` -/
def al (l : ℝ) : ℝ := (l ^ (3/2:ℝ) - 1) / 4
/-- `Y = X²/(2√λ)` -/
def yy (l X : ℝ) : ℝ := X ^ 2 / (2 * √l)
/-- normalisation `v(∞)` -/
def vn (l : ℝ) : ℝ := Real.pi / 8 * l ^ (7/4:ℝ) * (Real.Gamma (al l + 1) / Real.Gamma (al l + 3/2))
/-- `v'` -/
def V1 (l X : ℝ) : ℝ := M (al l) (yy l X) / vn l
/-- `v` -/
def Vi (l X : ℝ) : ℝ := ∫ t in (0:ℝ)..X, V1 l t
/-- `w = Φ - X v` -/
def wi (l X : ℝ) : ℝ := -√l * M1 (al l) (yy l X) / vn l
/-- `w'` -/
def wi' (l X : ℝ) : ℝ := -X * M2 (al l) (yy l X) / vn l
/-- `h' = Φ' - 1` -/
def hi' (l X : ℝ) : ℝ := wi' l X + Vi l X - 1 + X * V1 l X
/-- the dispersion function `H` of the paper, (1.7) -/
def Hd (l : ℝ) : ℝ := -(16 / (Real.pi * l ^ (5/4:ℝ))) *
  (Real.Gamma ((l ^ (3/2:ℝ) + 5) / 4) / Real.Gamma ((l ^ (3/2:ℝ) - 1) / 4))
/-- `g = Φ - X - H` -/
def gi (l X : ℝ) : ℝ := wi l X + X * Vi l X - X - Hd l

variable {l : ℝ}

theorem al_gt (hl : 0 < l) : -(1/4) < al l := by
  have : 0 < l ^ (3/2:ℝ) := by positivity
  unfold al; linarith
theorem al_gt' (hl : 0 < l) : -1 < al l := by linarith [al_gt hl]

theorem vn_pos (hl : 0 < l) : 0 < vn l := by
  have h := al_gt hl
  have := Real.Gamma_pos_of_pos (show 0 < al l + 1 by linarith)
  have := Real.Gamma_pos_of_pos (show 0 < al l + 3/2 by linarith)
  have := Real.pi_pos
  unfold vn; positivity

theorem yy_deriv (l X : ℝ) : HasDerivAt (yy l) (X / √l) X := by
  have := (hd_sq X).div_const (2 * √l)
  refine this.congr_deriv ?_
  rw [mul_div_mul_left _ _ two_ne_zero]

theorem V1_deriv (hl : 0 < l) (X : ℝ) : HasDerivAt (V1 l) (-(X * wi l X) / l) X := by
  have h := (hd_comp (M_hasDerivAt (al_gt' hl) (yy l X)) (yy_deriv l X)).div_const (vn l)
  refine h.congr_deriv ?_
  have h1 := vn_pos hl
  have h2 : 0 < √l := Real.sqrt_pos.2 hl
  have h3 : √l * √l = l := Real.mul_self_sqrt hl.le
  unfold wi
  have e : -(X * (-√l * M1 (al l) (yy l X) / vn l)) / l = (√l / l) * (X * M1 (al l) (yy l X) / vn l) := by ring
  have e2 : √l / l = 1 / √l := by rw [div_eq_div_iff hl.ne' h2.ne', h3, one_mul]
  rw [e, e2]; ring

theorem wi_deriv (hl : 0 < l) (X : ℝ) : HasDerivAt (wi l) (wi' l X) X := by
  have h := ((hd_comp (M1_hasDerivAt (al_gt' hl) (yy l X)) (yy_deriv l X)).const_mul (-√l)).div_const (vn l)
  refine h.congr_deriv ?_
  have h2 : 0 < √l := Real.sqrt_pos.2 hl
  unfold wi'; field_simp

theorem V1_cont (hl : 0 < l) : Continuous (V1 l) :=
  continuous_iff_continuousAt.2 fun X => (V1_deriv hl X).continuousAt
theorem wi_cont (hl : 0 < l) : Continuous (wi l) :=
  continuous_iff_continuousAt.2 fun X => (wi_deriv hl X).continuousAt
theorem Vi_deriv (hl : 0 < l) (X : ℝ) : HasDerivAt (Vi l) (V1 l X) X :=
  intervalIntegral.integral_hasDerivAt_right ((V1_cont hl).intervalIntegrable _ _)
    (V1_cont hl).aestronglyMeasurable.stronglyMeasurableAtFilter (V1_cont hl).continuousAt
theorem Vi_cont (hl : 0 < l) : Continuous (Vi l) :=
  continuous_iff_continuousAt.2 fun X => (Vi_deriv hl X).continuousAt

theorem wi'_deriv (hl : 0 < l) (X : ℝ) : HasDerivAt (wi' l) (l * wi l X - 2 * V1 l X + X * (X * wi l X) / l) X := by
  have h := (((hasDerivAt_id' X).neg).fun_mul (hd_comp (M2_hasDerivAt (al_gt' hl) (yy l X)) (yy_deriv l X))).div_const (vn l)
  refine h.congr_deriv ?_
  have h1 := vn_pos hl
  have h2 : 0 < √l := Real.sqrt_pos.2 hl
  have h3 : √l * √l = l := Real.mul_self_sqrt hl.le
  have ode := M_ode (al_gt' hl) (yy l X)
  have e1 : 4 * al l + 1 = l * √l := by
    unfold al
    have : l ^ (3/2:ℝ) = l * √l := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hl.le (by norm_num)]; norm_num
    rw [this]; ring
  rw [e1] at ode
  have e2 : 2 * yy l X = X ^ 2 / √l := by unfold yy; field_simp
  unfold wi V1
  set m0 := M (al l) (yy l X)
  set m1 := M1 (al l) (yy l X)
  set m2 := M2 (al l) (yy l X)
  set m3 := M3 (al l) (yy l X)
  have ode' : X ^ 2 / √l * m3 + m2 - (l * √l + X ^ 2 / √l) * m1 - 2 * m0 = 0 := by rw [← e2]; linarith
  have e3 : X * (X * (-√l * m1 / vn l)) / l = -(X ^ 2 / √l) * m1 / vn l := by
    have e2 : √l / l = 1 / √l := by rw [div_eq_div_iff hl.ne' h2.ne', h3, one_mul]
    calc _ = -(X ^ 2 * (√l / l)) * m1 / vn l := by ring
      _ = _ := by rw [e2]; ring
  rw [e3]
  have e4 : -1 * m2 + -X * (m3 * (X / √l)) = -(X ^ 2 / √l) * m3 - m2 := by ring
  change (-1 * m2 + -X * (m3 * (X / √l))) / vn l = _
  rw [e4]
  have : -(X ^ 2 / √l) * m3 - m2 = -(l * √l) * m1 - (X ^ 2 / √l) * m1 - 2 * m0 := by linarith
  rw [this]; field_simp; ring

theorem hi'_deriv (hl : 0 < l) (X : ℝ) : HasDerivAt (hi' l) (l * wi l X) X := by
  have h := (((wi'_deriv hl X).add (Vi_deriv hl X)).sub_const 1).add ((hasDerivAt_id' X).fun_mul (V1_deriv hl X))
  refine h.congr_deriv ?_
  field_simp; ring

theorem gi_deriv (hl : 0 < l) (X : ℝ) : HasDerivAt (gi l) (hi' l X) X := by
  have h := (((wi_deriv hl X).add ((hasDerivAt_id' X).fun_mul (Vi_deriv hl X))).sub (hasDerivAt_id' X)).sub_const (Hd l)
  refine h.congr_deriv ?_
  unfold hi'; ring

theorem Vi_zero (l : ℝ) : Vi l 0 = 0 := by simp [Vi]
theorem hi'_zero (l : ℝ) : hi' l 0 = -1 := by simp [hi', wi', Vi_zero]
theorem yy_zero (l : ℝ) : yy l 0 = 0 := by simp [yy]

theorem Hd_eq (hl : 0 < l) : Hd l = -2 * √l * al l / vn l := by
  have ha := al_gt hl
  have h1 := vn_pos hl
  have g1 : 0 < Real.Gamma (al l + 1) := Real.Gamma_pos_of_pos (by linarith)
  have g2 : 0 < Real.Gamma (al l + 3/2) := Real.Gamma_pos_of_pos (by linarith)
  have hπ := Real.pi_pos
  have e1 : (l ^ (3/2:ℝ) + 5) / 4 = al l + 3/2 := by unfold al; ring
  have e2 : (l ^ (3/2:ℝ) - 1) / 4 = al l := rfl
  have h54 : 0 < l ^ (5/4:ℝ) := by positivity
  have h74 : 0 < l ^ (7/4:ℝ) := by positivity
  have h3 : l ^ (7/4:ℝ) = √l * l ^ (5/4:ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hl]; norm_num
  have h4 : 0 < √l := Real.sqrt_pos.2 hl
  unfold Hd vn
  rw [e1, e2, h3]
  by_cases h0 : al l = 0
  · rw [h0, Real.Gamma_zero]; simp
  · rw [Real.Gamma_add_one h0] at g1 ⊢
    have g3 : Real.Gamma (al l) ≠ 0 := right_ne_zero_of_mul g1.ne'
    field_simp; ring_nf

theorem gi_zero (hl : 0 < l) : wi l 0 - Hd l = l ^ 2 * V1 l 0 := by
  have h1 := vn_pos hl
  have h2 : 0 < √l := Real.sqrt_pos.2 hl
  have h3 : √l * √l = l := Real.mul_self_sqrt hl.le
  have e1 : 4 * al l + 1 = l * √l := by
    unfold al
    have : l ^ (3/2:ℝ) = l * √l := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hl.le (by norm_num)]; norm_num
    rw [this]; ring
  have hi := M_init (al_gt' hl)
  rw [e1] at hi
  rw [Hd_eq hl]
  unfold wi V1
  rw [yy_zero]
  field_simp
  have : -M1 (al l) 0 + 2 * al l = l * √l * M (al l) 0 := by linarith
  calc _ = √l * (-M1 (al l) 0 + 2 * al l) := by ring
    _ = √l * (l * √l * M (al l) 0) := by rw [this]
    _ = l * (√l * √l) * M (al l) 0 := by ring
    _ = _ := by rw [h3]; ring

/-- first integral -/
theorem gi_eq (hl : 0 < l) (X : ℝ) : gi l X = l ^ 2 * V1 l X + X * hi' l X := by
  have hd : ∀ X, HasDerivAt (fun X => l ^ 2 * V1 l X + X * hi' l X - gi l X) 0 X := fun X => by
    have h := (((V1_deriv hl X).const_mul (l ^ 2)).add ((hasDerivAt_id' X).fun_mul (hi'_deriv hl X))).sub (gi_deriv hl X)
    refine h.congr_deriv ?_
    field_simp; ring
  have h1 := is_const_of_deriv_eq_zero (fun X => (hd X).differentiableAt) (fun X => (hd X).deriv) X 0
  have h2 := gi_zero hl
  simp only [gi, zero_mul, add_zero, sub_zero] at h1 ⊢
  linarith

theorem V1_integral (hl : 0 < l) : IntegrableOn (V1 l) (Ioi 0) ∧ ∫ X in Ioi (0:ℝ), V1 l X = 1 := by
  have h1 := vn_pos hl
  have h2 : 0 < √l := Real.sqrt_pos.2 hl
  obtain ⟨i1, i2⟩ := integral_M (al_gt' hl)
  set a := (√(2 * √l))⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e : ∀ X, V1 l X = (vn l)⁻¹ * (fun r => M (al l) (r ^ 2)) (a * X) := by
    intro X
    have : (a * X) ^ 2 = yy l X := by
      rw [mul_pow, ha, inv_pow, Real.sq_sqrt (by positivity)]; unfold yy; field_simp
    simp only [this, V1]; field_simp
  have i3 : IntegrableOn (fun X => (fun r => M (al l) (r ^ 2)) (a * X)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun r => M (al l) (r ^ 2)) 0 ha0).2 (by rwa [mul_zero])
    exact this
  constructor
  · exact (i3.const_mul (vn l)⁻¹).congr (Eventually.of_forall fun X => (e X).symm)
  · simp_rw [e]
    rw [integral_const_mul, integral_comp_mul_left_Ioi (fun r => M (al l) (r ^ 2)) _ ha0, mul_zero, i2, smul_eq_mul]
    have ha' := al_gt hl
    have g1 : 0 < Real.Gamma (al l + 1) := Real.Gamma_pos_of_pos (by linarith)
    have g2 : 0 < Real.Gamma (al l + 3/2) := Real.Gamma_pos_of_pos (by linarith)
    have hπ := Real.pi_pos
    have e1 : 4 * al l + 1 = l ^ (3/2:ℝ) := by unfold al; ring
    have e2 : a⁻¹ = 2 ^ (1/2:ℝ) * l ^ (1/4:ℝ) := by
      rw [ha, inv_inv, Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) h2.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hl.le]
      norm_num
    have e3 : l ^ (7/4:ℝ) = l ^ (1/4:ℝ) * l ^ (3/2:ℝ) := by rw [← Real.rpow_add hl]; norm_num
    have e4 : (2:ℝ) ^ (1/2:ℝ) * 2 ^ (-(7/2):ℝ) = 1 / 8 := by rw [← Real.rpow_add two_pos]; norm_num
    rw [e1, e2]
    unfold vn; rw [e3]
    have h14 : 0 < l ^ (1/4:ℝ) := by positivity
    have h32 : 0 < l ^ (3/2:ℝ) := by positivity
    set G1 := Real.Gamma (al l + 1)
    set G2 := Real.Gamma (al l + 3/2)
    calc _ = ((2:ℝ) ^ (1/2:ℝ) * (2:ℝ) ^ (-(7/2):ℝ)) * 8 := by field_simp
      _ = 1 := by rw [e4]; norm_num

theorem Vi_sub_one (hl : 0 < l) {X : ℝ} (hX : 0 ≤ X) : Vi l X - 1 = -∫ t in Ioi X, V1 l t := by
  obtain ⟨i1, i2⟩ := V1_integral hl
  have := intervalIntegral.integral_interval_add_Ioi i1 (i1.mono_set (Ioi_subset_Ioi hX))
  rw [i2] at this
  unfold Vi; linarith

theorem gamma_cont {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
  (Real.differentiableAt_Gamma fun m h => by
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith).continuousAt

theorem vn_continuousOn : ContinuousOn vn (Ioi 0) := by
  intro l hl
  have hl0 : 0 < l := hl
  have ha := al_gt hl0
  have c1 : ContinuousAt al l := ((Real.continuousAt_rpow_const _ _ (Or.inl hl0.ne')).sub continuousAt_const).div_const _
  have c2 : ContinuousAt (fun l => Real.Gamma (al l + 1)) l :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun l => al l + 1) (gamma_cont (by linarith)) (c1.add continuousAt_const)
  have c3 : ContinuousAt (fun l => Real.Gamma (al l + 3/2)) l :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun l => al l + 3/2) (gamma_cont (by linarith)) (c1.add continuousAt_const)
  exact ((continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hl0.ne'))).mul
    (c2.div c3 (Real.Gamma_pos_of_pos (by linarith)).ne')).continuousWithinAt

/-- uniform bounds of the layer functions on compact sets of `λ` -/
structure IB (K l : ℝ) : Prop where
  w_le : ∀ X, 0 ≤ X → (1 + X ^ 2) ^ 2 * |wi l X| ≤ K
  V1_le : ∀ X, 0 ≤ X → (1 + X ^ 2) * |V1 l X| ≤ K
  Vs_le : ∀ X, 0 ≤ X → (1 + X) * |Vi l X - 1| ≤ K
  h_le : ∀ X, 0 ≤ X → (1 + X) ^ 2 * |hi' l X| ≤ K
  g_le : ∀ X, 0 ≤ X → (1 + X) * |gi l X| ≤ K
  w'_le : ∀ X, 0 ≤ X → |wi' l X| ≤ K

theorem int_tail {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ t, X ≤ t → (1 + t) ^ 2 * |f t| ≤ K) : (1 + X) * |∫ t in Ioi X, f t| ≤ K := by
  have h1 : 0 < 1 + X := by linarith
  have hd : ∀ t ∈ Ici X, HasDerivAt (fun t : ℝ => -K / (1 + t)) (K / (1 + t) ^ 2) t := fun t ht => by
    have ht0 : 0 < 1 + t := by linarith [mem_Ici.1 ht]
    have := ((hasDerivAt_id' t).const_add 1).inv ht0.ne'
    refine (this.const_mul (-K)).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · field_simp
    · exact Eventually.of_forall fun t => rfl
  have ht : Tendsto (fun t : ℝ => -K / (1 + t)) atTop (𝓝 0) :=
    (tendsto_const_nhds).div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  have i1 := integrableOn_Ioi_deriv_of_nonneg' (a := X) (fun t ht => hd t ht)
    (fun t ht => by positivity) ht
  have i2 := integral_Ioi_of_hasDerivAt_of_nonneg' (a := X) (fun t ht => hd t ht)
    (fun t ht => by positivity) ht
  have h2 : |∫ t in Ioi X, f t| ≤ ∫ t in Ioi X, K / (1 + t) ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le i1 ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 ≤ t := hX.trans (le_of_lt ht)
    rw [Real.norm_eq_abs, le_div_iff₀ (by positivity)]; linarith [h t (le_of_lt ht)]
  rw [i2] at h2
  calc _ ≤ (1 + X) * (0 - -K / (1 + X)) := by gcongr
    _ = K := by field_simp; ring

theorem mul_le_mul_right_div {a b d m v n : ℝ} (h : a ≤ 2 * b) (h1 : b ≤ d) (hm : 0 ≤ m) (hv : n ≤ v) (hn : 0 < n)
    (ha : 0 ≤ a) : a * m / v ≤ (2 * d) * m / n := by
  have : a ≤ 2 * d := by linarith
  have h0 : 0 ≤ d := by linarith
  gcongr

theorem inner_bounds {l0 l1 : ℝ} (h0 : 0 < l0) (h01 : l0 ≤ l1) : ∃ K, 1 ≤ K ∧ ∀ l, l0 ≤ l → l ≤ l1 → IB K l := by
  have hl1 : 0 < l1 := h0.trans_le h01
  have ha0 := al_gt' h0
  obtain ⟨Kd, hKd, hd⟩ := M_decay_u (a1 := 1 + l1 ^ (3/2:ℝ)) ha0 (by positivity)
  -- lower bound of the normalisation
  obtain ⟨lm, hlm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h01)
    (vn_continuousOn.mono fun x hx => lt_of_lt_of_le h0 hx.1)
  set n0 := vn lm with hn0
  have hn : 0 < n0 := vn_pos (lt_of_lt_of_le h0 hlm.1)
  set q := 1 + 2 * √l1 with hq
  have hq0 : 1 ≤ q := by have := Real.sqrt_nonneg l1; linarith
  set Kw := √l1 * Kd / n0 * q ^ 2 with hKw
  set Kv := Kd / n0 * q with hKv
  set Kp := q * Kd / n0 with hKp
  have hKw0 : 0 ≤ Kw := by positivity
  have hKv0 : 0 ≤ Kv := by positivity
  have hKp0 : 0 ≤ Kp := by positivity
  refine ⟨1 + Kw + 2 * Kv + 2 * Kp + 8 * l1 * Kw + (l1 ^ 2 * 2 * Kv + 8 * l1 * Kw), ?_, fun l hl hl' => ?_⟩
  · have : 0 ≤ 8 * l1 * Kw := by positivity
    have : 0 ≤ l1 ^ 2 * 2 * Kv := by positivity
    linarith
  have hlp : 0 < l := h0.trans_le hl
  have hvn : n0 ≤ vn l := hmin ⟨hl, hl'⟩
  have hvp := vn_pos hlp
  have hsl : 0 < √l := Real.sqrt_pos.2 hlp
  have hsl' : √l ≤ √l1 := Real.sqrt_le_sqrt hl'
  have ha1 : al l0 ≤ al l := by
    unfold al; have := Real.rpow_le_rpow h0.le hl (show (0:ℝ) ≤ 3/2 by norm_num); linarith
  have ha2 : |al l| ≤ 1 + l1 ^ (3/2:ℝ) := by
    have h1 := Real.rpow_le_rpow hlp.le hl' (show (0:ℝ) ≤ 3/2 by norm_num)
    have h2 : 0 < l ^ (3/2:ℝ) := by positivity
    unfold al; rw [abs_le]; constructor <;> linarith
  have hd := hd (al l) ha1 ha2
  have hyy : ∀ X, 0 ≤ yy l X := fun X => by unfold yy; positivity
  have hy : ∀ X, 1 + X ^ 2 ≤ q * (1 + yy l X) := by
    intro X
    have h1 : X ^ 2 = 2 * √l * yy l X := by unfold yy; field_simp
    have h2 := mul_le_mul_of_nonneg_right hsl' (hyy X)
    have h3 := hyy X
    have h4 := Real.sqrt_nonneg l1
    rw [hq, h1]; nlinarith
  have bw : ∀ X, 0 ≤ X → (1 + X ^ 2) ^ 2 * |wi l X| ≤ Kw := by
    intro X _
    have h1 := (hd (yy l X) (hyy X)).2.1
    have e : |wi l X| = √l * |M1 (al l) (yy l X)| / vn l := by
      unfold wi; rw [abs_div, abs_mul, abs_neg, abs_of_pos hsl, abs_of_pos hvp]
    rw [e]
    have h2 := abs_nonneg (M1 (al l) (yy l X))
    have h3 := hyy X
    calc _ ≤ (q * (1 + yy l X)) ^ 2 * (√l1 * |M1 (al l) (yy l X)| / n0) := by gcongr; exact hy X
      _ = √l1 / n0 * q ^ 2 * ((1 + yy l X) ^ 2 * |M1 (al l) (yy l X)|) := by ring
      _ ≤ √l1 / n0 * q ^ 2 * Kd := by gcongr
      _ = _ := by rw [hKw]; ring
  have bv : ∀ X, 0 ≤ X → (1 + X ^ 2) * |V1 l X| ≤ Kv := by
    intro X _
    have h1 := (hd (yy l X) (hyy X)).1
    have e : |V1 l X| = |M (al l) (yy l X)| / vn l := by unfold V1; rw [abs_div, abs_of_pos hvp]
    rw [e]
    have h2 := abs_nonneg (M (al l) (yy l X))
    have h3 := hyy X
    calc _ ≤ (q * (1 + yy l X)) * (|M (al l) (yy l X)| / n0) := by gcongr; exact hy X
      _ = q / n0 * ((1 + yy l X) * |M (al l) (yy l X)|) := by ring
      _ ≤ q / n0 * Kd := by gcongr
      _ = _ := by rw [hKv]; ring
  have bw' : ∀ X, 0 ≤ X → (1 + X) * |wi' l X| ≤ 2 * Kp := by
    intro X hX
    have h1 := (hd (yy l X) (hyy X)).2.2
    have e : |wi' l X| = X * |M2 (al l) (yy l X)| / vn l := by
      unfold wi'; rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hX, abs_of_pos hvp]
    rw [e]
    have h2 := abs_nonneg (M2 (al l) (yy l X))
    have h3 := hyy X
    have h4 : (1 + X) * X ≤ 2 * (1 + X ^ 2) := by nlinarith [sq_nonneg (X - 1)]
    calc _ = ((1 + X) * X) * |M2 (al l) (yy l X)| / vn l := by ring
      _ ≤ (2 * (q * (1 + yy l X))) * |M2 (al l) (yy l X)| / n0 := mul_le_mul_right_div h4 (hy X) h2 hvn hn (by positivity)
      _ = 2 * q / n0 * ((1 + yy l X) * |M2 (al l) (yy l X)|) := by ring
      _ ≤ 2 * q / n0 * Kd := by gcongr
      _ = _ := by rw [hKp]; ring
  have p2 : ∀ X : ℝ, (1 + X) ^ 2 ≤ 2 * (1 + X ^ 2) := fun X => by nlinarith [sq_nonneg (X - 1)]
  have bvs : ∀ X, 0 ≤ X → (1 + X) * |Vi l X - 1| ≤ 2 * Kv := by
    intro X hX
    rw [Vi_sub_one hlp hX, abs_neg]
    refine int_tail (by positivity) hX (fun X hX' => ?_)
    replace hX := hX.trans hX'
    calc _ ≤ 2 * (1 + X ^ 2) * |V1 l X| := by gcongr; exact p2 X
      _ ≤ _ := by linarith [bv X hX]
  -- `h'` through the tail integral
  have wint' : IntegrableOn (wi l) (Ioi 0) := integrableOn_of_decay (wi_cont hlp) (K := Kw) fun r hr => by
    refine le_trans ?_ (bw r hr)
    gcongr; nlinarith [sq_nonneg r]
  have ht : Tendsto (hi' l) atTop (𝓝 0) := by
    have h1 : ∀ X, 0 ≤ X → |hi' l X| ≤ (2 * Kp + 2 * Kv + Kv * 2) / (1 + X) := by
      intro X hX
      have hX1 : 0 < 1 + X := by linarith
      rw [le_div_iff₀ hX1]
      have e : |hi' l X| ≤ |wi' l X| + |Vi l X - 1| + |X * V1 l X| := by
        unfold hi'
        rw [show wi' l X + Vi l X - 1 + X * V1 l X = wi' l X + (Vi l X - 1) + X * V1 l X by ring]
        exact abs_add_three _ _ _
      have h5 : (1 + X) * |X * V1 l X| ≤ Kv * 2 := by
        rw [abs_mul, abs_of_nonneg hX]
        calc _ = ((1 + X) * X) * |V1 l X| := by ring
          _ ≤ (2 * (1 + X ^ 2)) * |V1 l X| :=
              mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (X - 1)]) (abs_nonneg _)
          _ ≤ _ := by linarith [bv X hX]
      nlinarith [bw' X hX, bvs X hX, abs_nonneg (hi' l X)]
    refine squeeze_zero_norm' (a := fun X => (2 * Kp + 2 * Kv + Kv * 2) / (1 + X)) ?_
      ((tendsto_const_nhds).div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id))
    filter_upwards [eventually_ge_atTop 0] with X hX using h1 X hX
  have hint : ∀ X, 0 ≤ X → hi' l X = -∫ t in Ioi X, l * wi l t := by
    intro X hX
    have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := X) (fun t _ => hi'_deriv hlp t)
      (IntegrableOn.mono_set (wint'.const_mul l) (Ioi_subset_Ioi hX)) ht
    rw [this]; ring
  have bh : ∀ X, 0 ≤ X → (1 + X) ^ 2 * |hi' l X| ≤ 8 * l1 * Kw := by
    intro X hX
    have hX1 : 0 < 1 + X := by linarith
    have h1 : (1 + X) * |hi' l X| ≤ 8 * l1 * Kw / (1 + X) := by
      rw [hint X hX, abs_neg]
      have h2 := int_tail (f := fun t => (1 + X) * (l * wi l t)) (K := 8 * l1 * Kw) (by positivity) hX ?_
      · rw [integral_const_mul, abs_mul, abs_of_pos hX1] at h2
        rw [le_div_iff₀ hX1]; linarith
      · intro m m2
        have m0 : 0 ≤ m := hX.trans m2
        have h5 := bw m m0
        have h6 := abs_nonneg (wi l m)
        rw [abs_mul, abs_mul, abs_of_pos hX1, abs_of_pos hlp]
        have h7 : (1 + m) ^ 2 * (1 + X) ≤ 8 * (1 + m ^ 2) ^ 2 := by
          calc _ ≤ (1 + m) ^ 2 * (1 + m) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
            _ ≤ (2 * (1 + m ^ 2)) * (2 * (1 + m ^ 2)) := mul_le_mul (p2 m) (p2 m) (by positivity) (by positivity)
            _ ≤ _ := by nlinarith [sq_nonneg (1 + m ^ 2)]
        calc _ = ((1 + m) ^ 2 * (1 + X)) * (l * |wi l m|) := by ring
          _ ≤ (8 * (1 + m ^ 2) ^ 2) * (l1 * |wi l m|) := by gcongr
          _ = 8 * l1 * ((1 + m ^ 2) ^ 2 * |wi l m|) := by ring
          _ ≤ _ := by gcongr
    rw [le_div_iff₀ hX1] at h1
    linarith
  have t1 : 0 ≤ 8 * l1 * Kw := by positivity
  have t2 : 0 ≤ l1 ^ 2 * 2 * Kv := by positivity
  refine ⟨fun X hX => ?_, fun X hX => ?_, fun X hX => ?_, fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩
  · linarith [bw X hX]
  · linarith [bv X hX]
  · linarith [bvs X hX]
  · linarith [bh X hX]
  · have h1 : (1 + X) * |gi l X| ≤ l1 ^ 2 * 2 * Kv + 8 * l1 * Kw := by
      rw [gi_eq hlp]
      have e : |l ^ 2 * V1 l X + X * hi' l X| ≤ l ^ 2 * |V1 l X| + X * |hi' l X| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hX, abs_of_nonneg (sq_nonneg l)]
      have a1 := abs_nonneg (V1 l X); have a2 := abs_nonneg (hi' l X)
      calc _ ≤ (1 + X) * (l ^ 2 * |V1 l X| + X * |hi' l X|) := by gcongr
        _ = l ^ 2 * ((1 + X) * |V1 l X|) + ((1 + X) * X) * |hi' l X| := by ring
        _ ≤ l1 ^ 2 * ((2 * (1 + X ^ 2)) * |V1 l X|) + (1 + X) ^ 2 * |hi' l X| := by
            have c1 : 1 + X ≤ 2 * (1 + X ^ 2) := by nlinarith [sq_nonneg (X - 1), sq_nonneg X]
            have c2 : (1 + X) * X ≤ (1 + X) ^ 2 := by nlinarith
            have c3 : l ^ 2 ≤ l1 ^ 2 := by gcongr
            exact add_le_add (mul_le_mul c3 (mul_le_mul_of_nonneg_right c1 a1) (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_right c2 a2)
        _ ≤ l1 ^ 2 * (2 * Kv) + 8 * l1 * Kw := by
            have := bv X hX
            have := bh X hX
            have c3 : 2 * (1 + X ^ 2) * |V1 l X| ≤ 2 * Kv := by linarith
            have c4 := mul_le_mul_of_nonneg_left c3 (sq_nonneg l1)
            linarith
        _ = _ := by ring
    linarith
  · have h1 := bw' X hX
    have h2 := abs_nonneg (wi' l X)
    have h3 : |wi' l X| ≤ 2 * Kp := by nlinarith
    linarith

end

end Tearing
