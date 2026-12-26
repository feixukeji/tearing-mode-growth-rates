import Tearing.OuterD
import Tearing.LayerC
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Weighted integrals, complex multipliers and the function `ρ = b x / F` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem wint_base {p : ℝ} {n : ℕ} (hp : -1 < p) (hn : p + 1 < 2 * n) :
    IntegrableOn (fun t : ℝ => t ^ p / (1 + t ^ 2) ^ n) (Ioi 0) := by
  have h0 : IntegrableOn (fun t : ℝ => t ^ p / (1 + t ^ 2) ^ n) (Ioc 0 1) := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ p) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' hp)
    refine Integrable.mono' h1 (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    have h2 : 0 ≤ t ^ p := Real.rpow_nonneg ht.1.le _
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self h2 (one_le_pow₀ (by nlinarith [sq_nonneg t]))
  have h1 : IntegrableOn (fun t : ℝ => t ^ p / (1 + t ^ 2) ^ n) (Ioi 1) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := p - 2 * n) (by linarith) one_pos)
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    have h2 : 0 ≤ t ^ p := Real.rpow_nonneg ht0.le _
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_sub ht0]
    have h3 : t ^ (2 * (n:ℝ)) = (t ^ 2) ^ n := by
      rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
    rw [h3]
    gcongr; linarith
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  exact h0.union h1

/-- `∫₀^∞ x^p (1+a x²)^{-n} dx ≤ K a^{-(p+1)/2}` -/
theorem wint {p : ℝ} {n : ℕ} (hp : -1 < p) (hn : p + 1 < 2 * n) : ∃ K, 0 < K ∧ ∀ a : ℝ, 0 < a →
    IntegrableOn (fun x : ℝ => x ^ p / (1 + a * x ^ 2) ^ n) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), x ^ p / (1 + a * x ^ 2) ^ n ≤ K * a ^ (-(p + 1) / 2) := by
  have h := wint_base hp hn
  set J := ∫ t in Ioi (0:ℝ), t ^ p / (1 + t ^ 2) ^ n with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have := Real.rpow_nonneg (le_of_lt ht) p; positivity
  refine ⟨J + 1, by linarith, fun a ha => ?_⟩
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have e : ∀ x ∈ Ioi (0:ℝ), x ^ p / (1 + a * x ^ 2) ^ n =
      a ^ (-p / 2) * ((√a * x) ^ p / (1 + (√a * x) ^ 2) ^ n) := by
    intro x hx
    rw [Real.mul_rpow hs.le (le_of_lt hx), mul_pow, Real.sq_sqrt ha.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ha.le]
    have : a ^ (-p / 2) * a ^ (1 / 2 * p) = 1 := by
      rw [← Real.rpow_add ha]; ring_nf; exact Real.rpow_zero a
    rw [← mul_div_assoc, ← mul_assoc, this, one_mul]
  have i1 : IntegrableOn (fun x => (√a * x) ^ p / (1 + (√a * x) ^ 2) ^ n) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => t ^ p / (1 + t ^ 2) ^ n) 0 hs).2
      (by rwa [mul_zero])
    exact this
  have e2 : ∫ x in Ioi (0:ℝ), (√a * x) ^ p / (1 + (√a * x) ^ 2) ^ n = (√a)⁻¹ * J := by
    have := integral_comp_mul_left_Ioi (fun t : ℝ => t ^ p / (1 + t ^ 2) ^ n) 0 hs
    rw [mul_zero, smul_eq_mul] at this; exact this
  constructor
  · exact (IntegrableOn.congr_fun (i1.const_mul (a ^ (-p / 2))) (fun x hx => (e x hx).symm)
      measurableSet_Ioi)
  · rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, e2]
    have h3 : a ^ (-p / 2) * (√a)⁻¹ = a ^ (-(p + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]; congr 1; ring
    calc _ = J * (a ^ (-p / 2) * (√a)⁻¹) := by ring
      _ = J * a ^ (-(p + 1) / 2) := by rw [h3]
      _ ≤ _ := by gcongr; linarith

/-! ### complex multipliers -/

/-- `m` is a bounded complex `C¹` function on the half-line, with bounded derivative `m'`. -/
structure C1c (m m' : ℝ → ℂ) : Prop where
  cont : Continuous m
  cont' : Continuous m'
  bdd : ∃ K, ∀ x > 0, ‖m x‖ ≤ K
  bdd' : ∃ K, ∀ x > 0, ‖m' x‖ ≤ K
  der : ∀ x > 0, HasDerivAt m (m' x) x

theorem memLp_mulC {m : ℝ → ℂ} (hm : Continuous m) {K : ℝ} (hK : ∀ x > 0, ‖m x‖ ≤ K) {g : ℝ → ℂ}
    (hg : MemLp g 2 μp) : MemLp (fun x => m x * g x) 2 μp := by
  refine MemLp.of_le_mul (c := K) hg (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  refine ae_μp fun x hx => ?_
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK x hx) (norm_nonneg _)

theorem C1c.eq_int {m m' : ℝ → ℂ} (h : C1c m m') {x : ℝ} (hx : 0 ≤ x) :
    m x = m 0 + ∫ t in (0:ℝ)..x, m' t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx h.cont.continuousOn
    (fun t ht => h.der t ht.1) (h.cont'.intervalIntegrable _ _)]; ring

/-- the product `m u` in `H¹` -/
def mulHC {m m' : ℝ → ℂ} (h : C1c m m') (u : H1) : H1 :=
  H1.mk (fun x => m x * H1.f u x) (fun x => m' x * H1.f u x + m x * H1.d u x)
    (memLp_mulC h.cont h.bdd.choose_spec (H1.f_memLp u))
    ((memLp_mulC h.cont' h.bdd'.choose_spec (H1.f_memLp u)).add
      (memLp_mulC h.cont h.bdd.choose_spec (L2.memLp _)))
    (fun x hx => by
      have h1 := prim_mul (u := m') (v := H1.d u) hx.le (h.cont'.intervalIntegrable _ _)
        (L2.intInt _ le_rfl hx.le) (m 0) (H1.f u 0)
      rw [← h.eq_int hx.le, ← H1.f_eq_int u hx.le] at h1
      rw [h1]
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx.le] at ht
      simp only
      rw [← h.eq_int ht.1, ← H1.f_eq_int u ht.1])

theorem mulHC_f {m m' : ℝ → ℂ} (h : C1c m m') (u : H1) {x : ℝ} (hx : 0 ≤ x) :
    H1.f (mulHC h u) x = m x * H1.f u x :=
  H1.mk_f (h.cont.mul (H1.f_continuous u)).continuousOn hx

theorem mulHC_d {m m' : ℝ → ℂ} (h : C1c m m') (u : H1) :
    (H1.d (mulHC h u) : ℝ → ℂ) =ᵐ[μp] fun x => m' x * H1.f u x + m x * H1.d u x :=
  H1.mk_d

/-! ### `ρ = b x / F` -/

variable {c C : ℝ} (P : Prof c C)

/-- `ρ = b x / F(x)`, `ρ(0) = 1` -/
def Prof.rho (x : ℝ) : ℝ := if x ≤ 0 then 1 else P.b * x / P.F x
/-- derivative of `ρ` -/
def Prof.rho' (x : ℝ) : ℝ := if x ≤ 0 then 0 else P.b * (P.F x - x * P.F1 x) / P.F x ^ 2

/-- constant for `ρ` -/
def Kr (c C : ℝ) : ℝ := 4 * (1 + C) ^ 4 / c ^ 3

theorem Kr_pos (P : Prof c C) : 0 < Kr c C := by
  have := P.C_pos; have := P.c_pos; unfold Kr; positivity
theorem Kr_ge (P : Prof c C) : 1 ≤ Kr c C := by
  have h1 := P.C_ge; have h2 := P.c_pos; have h3 := P.c_le
  unfold Kr; rw [le_div_iff₀ (by positivity)]
  have : c ^ 3 ≤ 1 := pow_le_one₀ h2.le h3
  have : 1 ≤ (1 + C) ^ 4 := one_le_pow₀ (by linarith)
  linarith

theorem Prof.rho_of_pos {x : ℝ} (hx : 0 < x) : P.rho x = P.b * x / P.F x := if_neg (not_le.2 hx)
theorem Prof.rho'_of_pos {x : ℝ} (hx : 0 < x) :
    P.rho' x = P.b * (P.F x - x * P.F1 x) / P.F x ^ 2 := if_neg (not_le.2 hx)
theorem Prof.F_rho {x : ℝ} (hx : 0 ≤ x) : P.F x * P.rho x = P.b * x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, P.F0]; simp
  · rw [P.rho_of_pos h]; field_simp [(P.F_pos h).ne']

theorem Prof.rho_sub (x : ℝ) (hx : 0 ≤ x) :
    |P.rho x - 1| ≤ Kr c C * x ^ 2 ∧ |P.rho x - 1| ≤ Kr c C * x := by
  have hc := P.c_pos; have hC := P.C_ge; have hc1 := P.c_le
  have hKp := Kr_pos P
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp [Prof.rho]
  have hF := P.F_pos h
  have e : P.rho x - 1 = -(P.F x - P.b * x) / P.F x := by
    rw [P.rho_of_pos h]; field_simp; ring
  have hK2 : C ^ 2 / c ≤ Kr c C := by
    unfold Kr
    rw [div_le_div_iff₀ hc (by positivity)]
    have h3 : c ^ 3 ≤ c := by nlinarith [mul_pos hc hc]
    have h4 : C ^ 2 ≤ (1 + C) ^ 4 := by
      calc C ^ 2 ≤ (1 + C) ^ 2 := by gcongr; linarith
        _ ≤ (1 + C) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : 0 ≤ C ^ 2 := sq_nonneg _
    calc C ^ 2 * c ^ 3 ≤ C ^ 2 * c := by gcongr
      _ ≤ 4 * (1 + C) ^ 4 * c := by nlinarith
  have hK3 : 2 * C / c ≤ Kr c C := by
    refine le_trans ?_ (show 4 * (1 + C) ^ 4 / c ^ 3 ≤ Kr c C from le_rfl)
    rw [div_le_div_iff₀ hc (by positivity)]
    have h3 : c ^ 3 ≤ c := by nlinarith [mul_pos hc hc]
    have h4 : C ≤ (1 + C) ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith : 1 ≤ 1 + C) (by norm_num))
    calc 2 * C * c ^ 3 ≤ 2 * C * c := by gcongr
      _ ≤ 4 * (1 + C) ^ 4 * c := by nlinarith
  rw [e, abs_div, abs_neg, abs_of_pos hF]
  rcases le_total x 1 with h1 | h1
  · have hF2 := P.F_ge x hx
    rw [min_eq_left h1] at hF2
    have key : |P.F x - P.b * x| / P.F x ≤ Kr c C * x ^ 2 := by
      rw [div_le_iff₀ hF]
      calc _ ≤ C ^ 2 * x ^ 3 := P.F_sub_le hx
        _ = C ^ 2 / c * x ^ 2 * (c * x) := by field_simp
        _ ≤ Kr c C * x ^ 2 * P.F x := by gcongr
    refine ⟨key, key.trans ?_⟩
    have := Kr_pos P
    gcongr; nlinarith
  · have hF2 := P.F_ge x hx
    rw [min_eq_right h1, mul_one] at hF2
    have key : |P.F x - P.b * x| / P.F x ≤ Kr c C * x := by
      rw [div_le_iff₀ hF]
      have a1 : |P.F x - P.b * x| ≤ 2 * C * x := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos hF, abs_of_pos (mul_pos P.b_pos h)]
        have b1 := P.F_le_mul hx
        have b2 : P.b * x ≤ C * x := by gcongr; exact P.b_le
        linarith
      calc _ ≤ 2 * C * x := a1
        _ = 2 * C / c * x * c := by field_simp
        _ ≤ Kr c C * x * P.F x := by gcongr
    refine ⟨key.trans ?_, key⟩
    have := Kr_pos P
    gcongr; nlinarith

theorem Prof.rho'_le (x : ℝ) (hx : 0 ≤ x) : |P.rho' x| ≤ Kr c C * x ∧ |P.rho' x| ≤ Kr c C := by
  have hc := P.c_pos; have hC := P.C_ge; have hc1 := P.c_le; have hK := Kr_pos P
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp [Prof.rho', hK.le]
  have hF := P.F_pos h
  rw [P.rho'_of_pos h, abs_div, abs_mul, abs_of_pos P.b_pos, abs_of_pos (by positivity : 0 < P.F x ^ 2)]
  have hC3 : 2 * C ^ 3 / c ^ 2 ≤ Kr c C := by
    unfold Kr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : C ^ 3 ≤ (1 + C) ^ 4 := by
      calc C ^ 3 ≤ (1 + C) ^ 3 := by gcongr; linarith
        _ ≤ (1 + C) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h5 : c ^ 3 ≤ c ^ 2 := pow_le_pow_of_le_one hc.le hc1 (by norm_num)
    have : 0 ≤ C ^ 3 := by positivity
    calc 2 * C ^ 3 * c ^ 3 ≤ 2 * C ^ 3 * c ^ 2 := by gcongr
      _ ≤ 4 * (1 + C) ^ 4 * c ^ 2 := by gcongr; nlinarith
  have hC4 : C * (C + C / c) / c ^ 2 ≤ Kr c C := by
    unfold Kr
    have e1 : C * (C + C / c) / c ^ 2 = C ^ 2 * (c + 1) / c ^ 3 := by field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc C ^ 2 * (c + 1) ≤ (1 + C) ^ 2 * 2 := by gcongr <;> linarith
      _ ≤ (1 + C) ^ 4 * 4 := by
          gcongr
          · linarith
          · norm_num
          · norm_num
      _ = 4 * (1 + C) ^ 4 := by ring
  rcases le_total x 1 with h1 | h1
  · have hF2 := P.F_ge x hx
    rw [min_eq_left h1] at hF2
    have key : P.b * |P.F x - x * P.F1 x| / P.F x ^ 2 ≤ Kr c C * x := by
      rw [div_le_iff₀ (by positivity)]
      have a1 : |P.F x - x * P.F1 x| ≤ 2 * C ^ 2 * x ^ 3 := by
        have : P.F x - x * P.F1 x = (P.F x - P.b * x) - x * (P.F1 x - P.b) := by ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hx]
        have b1 := P.F_sub_le hx
        have b2 := mul_le_mul_of_nonneg_left (P.F1_sub_le hx) hx
        linarith
      calc _ ≤ C * (2 * C ^ 2 * x ^ 3) := by gcongr; exact P.b_le
        _ = 2 * C ^ 3 / c ^ 2 * x * (c * x) ^ 2 := by field_simp
        _ ≤ Kr c C * x * P.F x ^ 2 := by gcongr
    exact ⟨key, key.trans (by nlinarith)⟩
  · have hF2 := P.F_ge x hx
    rw [min_eq_right h1, mul_one] at hF2
    have key : P.b * |P.F x - x * P.F1 x| / P.F x ^ 2 ≤ Kr c C := by
      rw [div_le_iff₀ (by positivity)]
      have a1 : |P.F x - x * P.F1 x| ≤ C + C / c := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_pos hF]; exact P.F_le x hx
        · rw [abs_mul, abs_of_nonneg hx]
          have b1 := P.F1_dec x hx
          have b2 : x * Real.exp (-(c * x)) ≤ 1 / c := by
            rw [le_div_iff₀ hc]
            have b3 := Real.add_one_le_exp (c * x)
            have b4 : Real.exp (-(c * x)) * Real.exp (c * x) = 1 := by rw [← Real.exp_add]; simp
            have b5 := Real.exp_pos (-(c * x))
            nlinarith
          calc x * |P.F1 x| ≤ x * (C * Real.exp (-(c * x))) := by gcongr
            _ = C * (x * Real.exp (-(c * x))) := by ring
            _ ≤ C * (1 / c) := by gcongr
            _ = _ := by ring
      calc _ ≤ C * (C + C / c) := by gcongr; exact P.b_le
        _ = C * (C + C / c) / c ^ 2 * c ^ 2 := by field_simp
        _ ≤ Kr c C * P.F x ^ 2 := by gcongr
    exact ⟨key.trans (by nlinarith), key⟩

theorem cont_of_sub {f : ℝ → ℝ} {v K : ℝ} (h0 : ∀ x ≤ 0, f x = v)
    (h1 : ∀ x, 0 ≤ x → |f x - v| ≤ K * x) (h2 : ∀ x > 0, ContinuousAt f x) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | hx | hx
  · refine (continuousAt_const (y := v)).congr ?_
    filter_upwards [gt_mem_nhds hx] with y hy using (h0 y (le_of_lt hy)).symm
  · subst hx
    rw [ContinuousAt, h0 0 le_rfl, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun y => |K| * |y|) (fun _ => norm_nonneg _) (fun y => ?_) ?_
    · rcases le_total y 0 with hy | hy
      · rw [h0 y hy, sub_self, norm_zero]; positivity
      · rw [Real.norm_eq_abs]
        refine (h1 y hy).trans ?_
        rw [abs_of_nonneg hy]; gcongr; exact le_abs_self _
    · have : Continuous fun y : ℝ => |K| * |y| := by fun_prop
      simpa using this.tendsto 0
  · exact h2 x hx

theorem Prof.rho_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt P.rho (P.rho' x) x := by
  have hF := P.F_pos hx
  have h1 := ((hasDerivAt_id' x).const_mul P.b).fun_div (P.hF x hx) hF.ne'
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [P.rho'_of_pos hx]; ring
  · filter_upwards [lt_mem_nhds hx] with y hy using P.rho_of_pos hy

theorem Prof.rho_cont : Continuous P.rho :=
  cont_of_sub (v := 1) (fun x hx => if_pos hx) (fun x hx => (P.rho_sub x hx).2)
    fun x hx => (P.rho_deriv hx).continuousAt

theorem Prof.rho'_cont : Continuous P.rho' := by
  refine cont_of_sub (v := 0) (K := Kr c C) (fun x hx => if_pos hx)
    (fun x hx => by rw [sub_zero]; exact (P.rho'_le x hx).1) fun x hx => ?_
  have hF := (P.F_pos hx).ne'
  have h2 : P.F x ^ 2 ≠ 0 := pow_ne_zero 2 hF
  have h1 : ContinuousAt (fun x => P.b * (P.F x - x * P.F1 x) / P.F x ^ 2) x :=
    ((continuousAt_const.mul (P.F_cont.continuousAt.sub (continuousAt_id.mul P.F1_cont.continuousAt)))).div
      (P.F_cont.continuousAt.pow 2) h2
  refine h1.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy using (P.rho'_of_pos hy).symm

/-- `|b x ρ - F| ≤ K x²` -/
theorem Prof.bxrho_sub {x : ℝ} (hx : 0 ≤ x) : |P.b * x * P.rho x - P.F x| ≤ 2 * C * (C + Kr c C) * x ^ 2 := by
  have hC := P.C_ge
  have hb := P.b_pos
  have h1 : |P.F x - P.b * x| ≤ 2 * C ^ 2 * x ^ 2 := by
    rcases le_total x 1 with h | h
    · refine (P.F_sub_le hx).trans ?_
      have : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one hx h (by norm_num)
      nlinarith [sq_nonneg C, mul_nonneg (sq_nonneg C) (sq_nonneg x)]
    · have h2 : |P.F x - P.b * x| ≤ 2 * C * x := by
        have b1 := P.F_le_mul hx
        have b2 : P.b * x ≤ C * x := by gcongr; exact P.b_le
        have b3 := P.F_nonneg hx
        have b4 : 0 ≤ P.b * x := by positivity
        rw [abs_le]; constructor <;> linarith
      refine h2.trans ?_
      have : x ≤ x ^ 2 := by nlinarith
      have h3 : C ≤ C ^ 2 := by nlinarith
      calc 2 * C * x ≤ 2 * C ^ 2 * x ^ 2 := by gcongr
        _ = _ := rfl
  have e : P.b * x * P.rho x - P.F x = P.b * x * (P.rho x - 1) - (P.F x - P.b * x) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ P.b * x)]
  have h2 := (P.rho_sub x hx).2
  have := Kr_pos P
  calc _ ≤ C * x * (Kr c C * x) + 2 * C ^ 2 * x ^ 2 := by gcongr; exact P.b_le
    _ ≤ _ := by have : 0 ≤ C * Kr c C * x ^ 2 := by positivity
                nlinarith

end

end Tearing
