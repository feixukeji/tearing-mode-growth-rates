import Tearing.OuterK
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Asymptotics of the outer solution as `k → 0` -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

variable {c C : ℝ} (P : Prof c C) {k : ℝ}

/-- `m = e^{kx} e_k` -/
def Prof.mm (k x : ℝ) : ℝ := Real.exp (k * x) * P.er k x
/-- `m'` -/
def Prof.mm1 (k x : ℝ) : ℝ := Real.exp (k * x) * (P.er1 k x + k * P.er k x)

theorem Prof.mm_cont (k : ℝ) : Continuous (P.mm k) := (by fun_prop : Continuous fun x : ℝ =>
  Real.exp (k * x)).mul (P.er_cont k)
theorem Prof.mm1_cont (k : ℝ) : Continuous (P.mm1 k) := (by fun_prop : Continuous fun x : ℝ =>
  Real.exp (k * x)).mul ((P.er1_cont k).add (continuous_const.mul (P.er_cont k)))
theorem Prof.mm_zero (hk : 0 < k) : P.mm k 0 = 1 := by simp [Prof.mm, P.er_zero hk]
theorem Prof.mm1_zero (hk : 0 < k) : P.mm1 k 0 = P.D k + k := by
  simp [Prof.mm1, P.er_zero hk, P.er1_zero]
theorem Prof.mm_pos (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) : 0 < P.mm k x :=
  mul_pos (Real.exp_pos _) (P.er_pos hk hx)

theorem Prof.mm_deriv (hk : 0 < k) {x : ℝ} (hx : 0 < x) : HasDerivAt (P.mm k) (P.mm1 k x) x := by
  have h1 : HasDerivAt (fun x => Real.exp (k * x)) (Real.exp (k * x) * k) x := by
    simpa using ((hasDerivAt_id' x).const_mul k).exp
  refine (h1.fun_mul (P.er_deriv hk hx)).congr_deriv ?_
  unfold Prof.mm1; ring

theorem Prof.er_bdd (hk : 0 < k) : ∃ M, 0 ≤ M ∧ ∀ x, 0 ≤ x → |P.er k x| ≤ M :=
  ⟨‖P.e k‖, norm_nonneg _, fun x hx => by
    have := H1.f_norm_le (P.e k) x
    rwa [P.f_e hk hx, Complex.norm_real, Real.norm_eq_abs] at this⟩

theorem Prof.er_tendsto (k : ℝ) : Tendsto (P.er k) atTop (𝓝 0) := by
  have := (Complex.continuous_re.tendsto _).comp (H1.f_tendsto (P.e k)); rw [Complex.zero_re] at this; exact this
theorem Prof.er1_tendsto (k : ℝ) : Tendsto (P.er1 k) atTop (𝓝 0) := by
  have := (Complex.continuous_re.tendsto _).comp (H1.f_tendsto (P.e1 k)); rw [Complex.zero_re] at this; exact this

theorem Prof.mm1_eq (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    P.mm1 k x = ∫ t in Ioi x, Real.exp (-(2 * k * (t - x))) * P.V t * P.mm k t := by
  obtain ⟨M, hM0, hM⟩ := P.er_bdd hk
  have hi : IntegrableOn (fun t => Real.exp (-(k * t)) * (P.V t * P.er k t)) (Ioi x) := by
    refine Integrable.mul_bdd (c := C * M) (exp_int k hk x).1
      (P.V_cont.mul (P.er_cont k)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' := hx.trans (le_of_lt ht)
    rw [norm_mul]
    exact mul_le_mul (P.V_le ht') (hM t ht') (norm_nonneg _) P.C_pos.le
  have hd : ∀ t ∈ Ioi x, HasDerivAt (fun t => -(Real.exp (-(k * t)) * (P.er1 k t + k * P.er k t)))
      (Real.exp (-(k * t)) * (P.V t * P.er k t)) t := by
    intro t ht
    have ht' : 0 < t := lt_of_le_of_lt hx ht
    refine (((hd_negmul k t).exp.fun_mul ((P.er1_deriv hk ht').fun_add
      ((P.er_deriv hk ht').const_mul k))).fun_neg).congr_deriv ?_
    ring
  have hlim : Tendsto (fun t => -(Real.exp (-(k * t)) * (P.er1 k t + k * P.er k t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(k * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk))
    have := (h1.mul ((P.er1_tendsto k).add ((P.er_tendsto k).const_mul k))).neg
    simpa using this
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := x) (Continuous.continuousWithinAt (by
    exact ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(k * t))).mul
      ((P.er1_cont k).add (continuous_const.mul (P.er_cont k)))).neg)) hd hi hlim
  have e : ∀ t, Real.exp (-(2 * k * (t - x))) * P.V t * P.mm k t =
      Real.exp (2 * k * x) * (Real.exp (-(k * t)) * (P.V t * P.er k t)) := by
    intro t; unfold Prof.mm
    have : Real.exp (-(2 * k * (t - x))) * Real.exp (k * t) =
        Real.exp (2 * k * x) * Real.exp (-(k * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination (P.V t * P.er k t) * this
  simp_rw [e]
  rw [integral_const_mul, h]
  unfold Prof.mm1
  have : Real.exp (2 * k * x) * Real.exp (-(k * x)) = Real.exp (k * x) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (-(P.er1 k x + k * P.er k x)) * this

/-- integral bound for `m'` under an exponential a priori bound -/
theorem Prof.mm1_step (hk : 0 < k) {M a : ℝ} (hM : 0 ≤ M) (ha0 : 0 ≤ a) (hak : a ≤ k)
    (h : ∀ x, 0 ≤ x → |P.mm k x| ≤ M * Real.exp (a * x)) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t => C * Real.exp (-(c * t)) * |P.mm k t| * Real.exp (-(a * t))) (Ioi x) ∧
    |P.mm1 k x| ≤ C * M / c * Real.exp ((a - c) * x) := by
  have hC := P.C_pos
  have hc := P.c_pos
  have j := exp_int c hc x
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (j.1.const_mul (C * M)) (Continuous.aestronglyMeasurable (by
      have := P.mm_cont k; fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' := hx.trans (le_of_lt ht)
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ C * Real.exp (-(c * t)) * (M * Real.exp (a * t)) * Real.exp (-(a * t)) := by
          gcongr; exact h t ht'
      _ = C * M * Real.exp (-(c * t)) * (Real.exp (a * t) * Real.exp (-(a * t))) := by ring
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · rw [P.mm1_eq hk hx, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have : ∫ t in Ioi x, ‖Real.exp (-(2 * k * (t - x))) * P.V t * P.mm k t‖ ≤
        ∫ t in Ioi x, C * M * Real.exp (a * x) * Real.exp (-(c * t)) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (j.1.const_mul _)
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht0 : x < t := ht
      have ht' := hx.trans (le_of_lt ht)
      simp only
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc _ ≤ Real.exp (-(2 * k * (t - x))) * (C * Real.exp (-(c * t))) * (M * Real.exp (a * t)) := by
            gcongr
            · exact P.V_dec t ht'
            · exact h t ht'
        _ = C * M * Real.exp (-(c * t)) * Real.exp (-(2 * k * (t - x)) + a * t) := by
            rw [Real.exp_add]; ring
        _ ≤ C * M * Real.exp (-(c * t)) * Real.exp (a * x) := by
            gcongr; nlinarith
        _ = _ := by ring
    refine this.trans (le_of_eq ?_)
    rw [integral_const_mul, j.2, sub_mul, sub_eq_add_neg, Real.exp_add]; ring

theorem Prof.mm_eq_int (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    P.mm k x = 1 + ∫ t in (0:ℝ)..x, P.mm1 k t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx (P.mm_cont k).continuousOn
    (fun t ht => P.mm_deriv hk ht.1) ((P.mm1_cont k).intervalIntegrable _ _), P.mm_zero hk]; ring

theorem Prof.mm_bdd (hk : 0 < k) : ∃ M, 0 ≤ M ∧ ∀ x, 0 ≤ x → |P.mm k x| ≤ M := by
  have hC := P.C_pos
  have hc := P.c_pos
  have key : ∀ n : ℕ, ∃ M, 0 ≤ M ∧ ∀ x, 0 ≤ x →
      |P.mm k x| ≤ M * Real.exp (max (k - n * (c / 2)) 0 * x) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨M, hM0, hM⟩ := P.er_bdd hk
      refine ⟨M, hM0, fun x hx => ?_⟩
      have : max (k - ((0:ℕ):ℝ) * (c / 2)) 0 = k := by simp [hk.le]
      rw [this]
      unfold Prof.mm
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM x hx) (Real.exp_pos _).le
    | succ n ih =>
      obtain ⟨M, hM0, hM⟩ := ih
      set a := max (k - n * (c / 2)) 0 with ha
      set a' := max (k - ((n + 1 : ℕ) : ℝ) * (c / 2)) 0 with ha'
      have ha0 : 0 ≤ a := le_max_right _ _
      have hak : a ≤ k := max_le (by have : 0 ≤ (n:ℝ) * (c/2) := by positivity
                                     linarith) hk.le
      have haa : a - c / 2 ≤ a' := by
        rw [sub_le_iff_le_add]
        apply max_le
        · have : k - ((n + 1 : ℕ) : ℝ) * (c / 2) ≤ a' := le_max_left _ _
          push_cast at this; linarith
        · have := le_max_right (k - ((n + 1 : ℕ) : ℝ) * (c / 2)) 0
          linarith
      have ha'0 : 0 ≤ a' := le_max_right _ _
      refine ⟨1 + C * M / c * (2 / c), by positivity, fun x hx => ?_⟩
      rw [P.mm_eq_int hk hx]
      have hb : ∀ t ∈ Icc 0 x, |P.mm1 k t| ≤ C * M / c * Real.exp (a' * x) * Real.exp (-(c / 2 * t)) := by
        intro t ht
        refine (P.mm1_step hk hM0 ha0 hak hM ht.1).2.trans ?_
        rw [mul_assoc, ← Real.exp_add]
        gcongr
        nlinarith [mul_le_mul_of_nonneg_right haa ht.1, mul_le_mul_of_nonneg_left ht.2 ha'0]
      have h2 : |∫ t in (0:ℝ)..x, P.mm1 k t| ≤ C * M / c * Real.exp (a' * x) * (2 / c) := by
        rw [intervalIntegral.integral_of_le hx, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have j := exp_int (c/2) (by positivity) 0
        have i1 : IntegrableOn (fun t => C * M / c * Real.exp (a' * x) * Real.exp (-(c / 2 * t))) (Ioi 0) :=
          j.1.const_mul _
        calc ∫ t in Ioc 0 x, ‖P.mm1 k t‖ ≤ ∫ t in Ioc 0 x,
              C * M / c * Real.exp (a' * x) * Real.exp (-(c / 2 * t)) := by
              apply setIntegral_mono_on
                ((P.mm1_cont k).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                (i1.mono_set Ioc_sub) measurableSet_Ioc
              exact fun t ht => hb t (Ioc_subset_Icc_self ht)
          _ ≤ ∫ t in Ioi 0, C * M / c * Real.exp (a' * x) * Real.exp (-(c / 2 * t)) :=
              setIntegral_mono_set i1 (Eventually.of_forall fun t => by positivity)
                (sub_ae Ioc_sub)
          _ = _ := by rw [integral_const_mul, j.2]; simp
      have h3 : 1 ≤ Real.exp (a' * x) := Real.one_le_exp (by positivity)
      calc _ ≤ |(1:ℝ)| + |∫ t in (0:ℝ)..x, P.mm1 k t| := abs_add_le _ _
        _ ≤ Real.exp (a' * x) + C * M / c * Real.exp (a' * x) * (2 / c) := by
            rw [abs_one]; linarith
        _ = _ := by ring
  obtain ⟨n, hn⟩ := exists_nat_ge (k / (c / 2))
  obtain ⟨M, hM0, hM⟩ := key n
  refine ⟨M, hM0, fun x hx => ?_⟩
  have : max (k - n * (c / 2)) 0 = 0 := by
    apply max_eq_right
    rw [div_le_iff₀ (by positivity)] at hn; linarith
  have h := hM x hx
  rwa [this, zero_mul, Real.exp_zero, mul_one] at h

theorem Prof.mm1_le (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t => C * Real.exp (-(c * t)) * |P.mm k t|) (Ioi x) ∧
    |P.mm1 k x| ≤ ∫ t in Ioi x, C * Real.exp (-(c * t)) * |P.mm k t| := by
  obtain ⟨M, hM0, hM⟩ := P.mm_bdd hk
  have hC := P.C_pos
  have i1 := (P.mm1_step hk hM0 le_rfl hk.le (fun x hx => by simpa using hM x hx) hx).1
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at i1
  refine ⟨i1, ?_⟩
  rw [P.mm1_eq hk hx, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) i1
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : x < t := ht
  have ht' := hx.trans (le_of_lt ht)
  simp only
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : Real.exp (-(2 * k * (t - x))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  calc _ ≤ 1 * (C * Real.exp (-(c * t))) * |P.mm k t| := by gcongr; exact P.V_dec t ht'
    _ = _ := by ring

/-- `m(∞)` -/
def Prof.minf (k : ℝ) : ℝ := limUnder atTop (P.mm k)

theorem Prof.mm1_integrable (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) : IntegrableOn (P.mm1 k) (Ioi x) := by
  obtain ⟨M, hM0, hM⟩ := P.mm_bdd hk
  have hc := P.c_pos
  refine Integrable.mono' ((exp_int c P.c_pos x).1.const_mul (C * M / c))
    (P.mm1_cont k).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have := (P.mm1_step hk hM0 le_rfl hk.le (fun x hx => by simpa using hM x hx)
    (hx.trans (le_of_lt ht))).2
  rwa [zero_sub, neg_mul] at this

theorem Prof.mm_tendsto (hk : 0 < k) : Tendsto (P.mm k) atTop (𝓝 (P.minf k)) :=
  tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun _ hx => P.mm_deriv hk hx) (P.mm1_integrable hk le_rfl)

theorem Prof.mm1_int (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioi x, P.mm1 k t = P.minf k - P.mm k x :=
  integral_Ioi_of_hasDerivAt_of_tendsto (P.mm_cont k).continuousWithinAt
    (fun _ ht => P.mm_deriv hk (lt_of_le_of_lt hx ht)) (P.mm1_integrable hk hx) (P.mm_tendsto hk)

theorem Prof.mm_bounds (hk : 0 < k) : ∀ x, 0 ≤ x → |P.mm k x| ≤ KG c C * (|P.minf k|) ∧
      |P.mm1 k x| ≤ KG c C * (|P.minf k|) * Real.exp (-(c / 2 * x)) ∧
      |P.mm k x - P.minf k| ≤ KG c C * (|P.minf k|) * Real.exp (-(c / 2 * x)) := by
  obtain ⟨M, hM0, hM⟩ := P.mm_bdd hk
  have := gronwall_bw P.c_pos P.c_le P.C_ge (P.mm_cont k) (P.mm1_cont k) (ginf := P.minf k)
    (S1 := 0) le_rfl ⟨M, hM⟩ (fun x hx => by
      rw [zero_mul, zero_add]; exact (P.mm1_le hk hx).2) (fun x hx _ => by
      rw [abs_sub_comm, ← P.mm1_int hk hx, ← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _)
  simpa only [add_zero] using this

theorem KG_pos (P : Prof c C) : 0 < KG c C := by
  have := P.C_pos; have := P.c_pos; unfold KG; positivity

theorem KG_ge (P : Prof c C) : 1 ≤ KG c C := by
  have h1 := P.C_pos; have h2 := P.c_pos
  have h3 : 1 ≤ Real.exp (4 * (C + 1) / c) := Real.one_le_exp (by positivity)
  have h4 : 1 ≤ (1 + 1 / c) ^ 2 := by
    have : 0 < 1 / c := by positivity
    exact one_le_pow₀ (by linarith)
  unfold KG
  have h5 : 1 ≤ (1 + C) * (1 + 1 / c) ^ 2 * 100 := by nlinarith
  nlinarith

theorem Prof.minf_pos (hk : 0 < k) : 0 < P.minf k := by
  have h1 : 0 ≤ P.minf k := ge_of_tendsto (P.mm_tendsto hk)
    (by filter_upwards [eventually_ge_atTop 0] with x hx using (P.mm_pos hk hx).le)
  have h2 := (P.mm_bounds hk 0 le_rfl).1
  rw [P.mm_zero hk, abs_one] at h2
  rcases h1.eq_or_lt with h | h
  · rw [← h, abs_zero, mul_zero] at h2; linarith
  · exact h

/-! ### comparison with `F/B` -/

theorem Prof.F1_eq (P : Prof c C) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t => P.V t * P.F t) (Ioi x) ∧ P.F1 x = ∫ t in Ioi x, P.V t * P.F t := by
  have hC := P.C_pos
  have i1 : IntegrableOn (fun t => P.V t * P.F t) (Ioi x) := by
    refine Integrable.mono' ((exp_int c P.c_pos x).1.const_mul (C * C))
      (P.V_cont.mul P.F_cont).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' := hx.trans (le_of_lt ht)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (P.F_nonneg ht')]
    calc _ ≤ C * Real.exp (-(c * t)) * C := by
          exact mul_le_mul (P.V_dec t ht') (P.F_le t ht') (P.F_nonneg ht') (by positivity)
      _ = _ := by ring
  refine ⟨i1, ?_⟩
  have := integral_Ioi_of_hasDerivAt_of_tendsto (P.F1_cont.neg.continuousWithinAt (s := Ici x) (x := x))
    (f' := fun t => P.V t * P.F t)
    (fun t ht => ((P.hF1 t (lt_of_le_of_lt hx ht)).fun_neg).congr_deriv (neg_neg _)) i1 P.F1_tendsto.neg
  rw [this]; simp

/-- constant in the comparison -/
def KD (c C : ℝ) : ℝ := KG c C * (8 * C * KG c C / c ^ 2)

/-- `m/m_∞ = F/B + O(k e^{-cx/2})` in `C¹`, uniformly. -/
theorem Prof.mm_compare (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    |P.mm k x / P.minf k - P.F x / P.B| ≤ KD c C * k * Real.exp (-(c / 2 * x)) ∧
    |P.mm1 k x / P.minf k - P.F1 x / P.B| ≤ KD c C * k * Real.exp (-(c / 2 * x)) := by
  have hC := P.C_pos
  have hc := P.c_pos
  have hm := P.minf_pos hk
  have hB := P.B_pos
  have hKG := KG_pos P
  set S1 := 8 * C * KG c C / c ^ 2 * k with hS1
  have hmb : ∀ x, 0 ≤ x → |P.mm k x / P.minf k| ≤ KG c C := by
    intro x hx
    rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
    have := (P.mm_bounds hk x hx).1
    rwa [abs_of_pos hm] at this
  have cg : Continuous fun x => P.mm k x / P.minf k - P.F x / P.B :=
    ((P.mm_cont k).div_const _).sub (P.F_cont.div_const _)
  have cg1 : Continuous fun x => P.mm1 k x / P.minf k - P.F1 x / P.B :=
    ((P.mm1_cont k).div_const _).sub (P.F1_cont.div_const _)
  have h1 : ∀ x, 0 ≤ x → |P.mm1 k x / P.minf k - P.F1 x / P.B| ≤ S1 * Real.exp (-(c / 2 * x)) +
      ∫ t in Ioi x, C * Real.exp (-(c * t)) * |P.mm k t / P.minf k - P.F t / P.B| := by
    intro x hx
    obtain ⟨iF, eF⟩ := P.F1_eq hx
    have i1 : IntegrableOn (fun t => Real.exp (-(2 * k * (t - x))) * P.V t * P.mm k t) (Ioi x) := by
      refine Integrable.mono' (P.mm1_le hk hx).1 (Continuous.aestronglyMeasurable (by
        have := P.mm_cont k; have := P.V_cont; fun_prop)) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht0 : x < t := ht
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : Real.exp (-(2 * k * (t - x))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      calc _ ≤ 1 * (C * Real.exp (-(c * t))) * |P.mm k t| := by
            gcongr; exact P.V_dec t (hx.trans ht0.le)
        _ = _ := by ring
    have e : P.mm1 k x / P.minf k - P.F1 x / P.B = ∫ t in Ioi x,
        (Real.exp (-(2 * k * (t - x))) * P.V t * P.mm k t / P.minf k - P.V t * P.F t / P.B) := by
      rw [integral_sub (i1.div_const _) (iF.div_const _), integral_div, integral_div,
        ← P.mm1_eq hk hx, ← eF]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have j := exp_int (c/2) (by positivity) x
    have i2 : IntegrableOn (fun t => C * Real.exp (-(c * t)) * |P.mm k t / P.minf k - P.F t / P.B|)
        (Ioi x) := by
      refine Integrable.mono' ((exp_int c hc x).1.const_mul (C * (KG c C + C / P.B)))
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht' := hx.trans (le_of_lt ht)
      rw [Real.norm_of_nonneg (by positivity)]
      have h3 : |P.mm k t / P.minf k - P.F t / P.B| ≤ KG c C + C / P.B := by
        refine (abs_sub _ _).trans (add_le_add (hmb t ht') ?_)
        rw [abs_div, abs_of_pos hB, abs_of_nonneg (P.F_nonneg ht')]
        have := P.F_le t ht'
        gcongr
      calc _ ≤ C * Real.exp (-(c * t)) * (KG c C + C / P.B) := by gcongr
        _ = _ := by ring
    have : ∫ t in Ioi x, ‖Real.exp (-(2 * k * (t - x))) * P.V t * P.mm k t / P.minf k -
        P.V t * P.F t / P.B‖ ≤ ∫ t in Ioi x, (4 * C * KG c C / c * k * Real.exp (-(c / 2 * t)) +
          C * Real.exp (-(c * t)) * |P.mm k t / P.minf k - P.F t / P.B|) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((j.1.const_mul _).add i2)
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht0 : x < t := ht
      have ht' := hx.trans (le_of_lt ht)
      simp only [Pi.add_apply]
      have e2 : Real.exp (-(2 * k * (t - x))) * P.V t * P.mm k t / P.minf k - P.V t * P.F t / P.B =
          P.V t * ((Real.exp (-(2 * k * (t - x))) - 1) * (P.mm k t / P.minf k)) +
            P.V t * (P.mm k t / P.minf k - P.F t / P.B) := by ring
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have hV := P.V_dec t ht'
      have h4 : |Real.exp (-(2 * k * (t - x))) - 1| ≤ 2 * k * t := by
        have a1 := Real.add_one_le_exp (-(2 * k * (t - x)))
        have a2 : Real.exp (-(2 * k * (t - x))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        rw [abs_of_nonpos (by linarith)]
        nlinarith
      have h5 : t * Real.exp (-(c * t)) ≤ 2 / c * Real.exp (-(c / 2 * t)) := by
        have a1 := Real.add_one_le_exp (c / 2 * t)
        have a2 : Real.exp (-(c * t)) = Real.exp (-(c / 2 * t)) * Real.exp (-(c / 2 * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        have a3 : Real.exp (-(c / 2 * t)) * Real.exp (c / 2 * t) = 1 := by
          rw [← Real.exp_add]; simp
        have a4 : t * Real.exp (-(c / 2 * t)) ≤ 2 / c := by
          rw [le_div_iff₀ hc]
          have := Real.exp_pos (-(c / 2 * t))
          nlinarith
        rw [a2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right a4 (Real.exp_pos _).le
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right hV (abs_nonneg _))
      calc |P.V t| * (|Real.exp (-(2 * k * (t - x))) - 1| * |P.mm k t / P.minf k|)
          ≤ C * Real.exp (-(c * t)) * (2 * k * t * KG c C) := by
            gcongr; exact hmb t ht'
        _ = 2 * C * KG c C * k * (t * Real.exp (-(c * t))) := by ring
        _ ≤ 2 * C * KG c C * k * (2 / c * Real.exp (-(c / 2 * t))) := by gcongr
        _ = _ := by ring
    refine this.trans (le_of_eq ?_)
    rw [integral_add (j.1.const_mul _) i2, integral_const_mul, j.2, hS1]
    congr 1; field_simp; ring
  have h2 : ∀ x, 0 ≤ x → IntegrableOn (fun x => P.mm1 k x / P.minf k - P.F1 x / P.B) (Ioi x) →
      |(P.mm k x / P.minf k - P.F x / P.B) - 0| ≤
        ∫ t in Ioi x, |P.mm1 k t / P.minf k - P.F1 t / P.B| := by
    intro x hx hi
    have hl : Tendsto (fun x => P.mm k x / P.minf k - P.F x / P.B) atTop (𝓝 0) := by
      have := ((P.mm_tendsto hk).div_const (P.minf k)).sub (P.F_tendsto.div_const P.B)
      rwa [div_self hm.ne', div_self hB.ne', sub_self] at this
    have := integral_Ioi_of_hasDerivAt_of_tendsto (cg.continuousWithinAt (s := Ici x) (x := x))
      (f' := fun t => P.mm1 k t / P.minf k - P.F1 t / P.B)
      (fun t ht => ((P.mm_deriv hk (lt_of_le_of_lt hx ht)).div_const _).fun_sub
        ((P.hF t (lt_of_le_of_lt hx ht)).div_const _)) hi hl
    rw [zero_sub] at this
    rw [sub_zero, ← abs_neg, ← this, ← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have := gronwall_bw P.c_pos P.c_le P.C_ge cg cg1 (ginf := 0) (S1 := S1) (by positivity)
    ⟨KG c C + C / P.B, fun x hx => by
      refine (abs_sub _ _).trans (add_le_add (hmb x hx) ?_)
      rw [abs_div, abs_of_pos hB, abs_of_nonneg (P.F_nonneg hx)]
      have := P.F_le x hx
      gcongr⟩ h1 h2 x hx
  rw [abs_zero, zero_add, sub_zero] at this
  have e : KG c C * S1 = KD c C * k := by unfold KD; rw [hS1]; ring
  rw [e] at this
  exact ⟨this.2.2, this.2.1⟩

end

end Tearing
