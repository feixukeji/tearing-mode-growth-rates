import Tearing.Vop
import Tearing.VLd
import Tearing.CFA

/-! # The viscous trial pair: functions -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-! ### multipliers with merely piecewise continuous derivative -/

structure C1m (m m' : ℝ → ℂ) : Prop where
  cont : Continuous m
  cont' : ContinuousOn m' (Ioi 0)
  bdd : ∃ K, ∀ x > 0, ‖m x‖ ≤ K
  bdd' : ∃ K, ∀ x > 0, ‖m' x‖ ≤ K
  der : ∀ x > 0, HasDerivAt m (m' x) x

theorem memLp_mulM {m : ℝ → ℂ} (hm : ContinuousOn m (Ioi 0)) {K : ℝ} (hK : ∀ x > 0, ‖m x‖ ≤ K) {g : ℝ → ℂ}
    (hg : MemLp g 2 μp) : MemLp (fun x => m x * g x) 2 μp := by
  refine MemLp.of_le_mul (c := K) hg ((hm.aestronglyMeasurable measurableSet_Ioi).mul hg.aestronglyMeasurable) ?_
  refine ae_μp fun x hx => ?_
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK x hx) (norm_nonneg _)

theorem C1m.int {m m' : ℝ → ℂ} (h : C1m m m') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable m' volume a b := by
  obtain ⟨K, hK⟩ := h.bdd'
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable m' volume a b := fun a b ha hab => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hs : Ioc a b ⊆ Ioi 0 := fun x hx => lt_of_le_of_lt ha hx.1
    refine (integrableOn_const (C := K) (by simp)).mono' ((h.cont'.mono hs).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hK x (hs hx)
  rcases le_total a b with hab | hab
  · exact key a b ha hab
  · exact (key b a hb hab).symm

theorem C1m.eq_int {m m' : ℝ → ℂ} (h : C1m m m') {x : ℝ} (hx : 0 ≤ x) :
    m x = m 0 + ∫ t in (0:ℝ)..x, m' t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx h.cont.continuousOn
    (fun t ht => h.der t ht.1) (h.int le_rfl hx)]; ring

/-- the product `m u` in `H¹` -/
def mulHM {m m' : ℝ → ℂ} (h : C1m m m') (u : H1) : H1 :=
  H1.mk (fun x => m x * H1.f u x) (fun x => m' x * H1.f u x + m x * H1.d u x)
    (memLp_mulM h.cont.continuousOn h.bdd.choose_spec (H1.f_memLp u))
    ((memLp_mulM h.cont' h.bdd'.choose_spec (H1.f_memLp u)).add
      (memLp_mulM h.cont.continuousOn h.bdd.choose_spec (L2.memLp _)))
    (fun x hx => by
      have h1 := prim_mul (u := m') (v := H1.d u) hx.le (h.int le_rfl hx.le)
        (L2.intInt _ le_rfl hx.le) (m 0) (H1.f u 0)
      rw [← h.eq_int hx.le, ← H1.f_eq_int u hx.le] at h1
      rw [h1]
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx.le] at ht
      simp only
      rw [← h.eq_int ht.1, ← H1.f_eq_int u ht.1])

theorem mulHM_f {m m' : ℝ → ℂ} (h : C1m m m') (u : H1) {x : ℝ} (hx : 0 ≤ x) :
    H1.f (mulHM h u) x = m x * H1.f u x :=
  H1.mk_f (h.cont.mul (H1.f_continuous u)).continuousOn hx

theorem mulHM_d {m m' : ℝ → ℂ} (h : C1m m m') (u : H1) :
    (H1.d (mulHM h u) : ℝ → ℂ) =ᵐ[μp] fun x => m' x * H1.f u x + m x * H1.d u x :=
  H1.mk_d

/-! ### second derivative of `ρ` -/

variable {c C : ℝ} (P : Prof c C)

/-- `ρ''` -/
def Prof.rho2 (x : ℝ) : ℝ := P.b * (x * P.V x) / P.F x - 2 * P.F1 x * P.rho' x / P.F x

theorem Prof.rho'_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt P.rho' (P.rho2 x) x := by
  have hF := (P.F_pos hx).ne'
  have h1 := (((P.hF x hx).sub ((hasDerivAt_id' x).mul (P.hF1 x hx))).const_mul P.b).fun_div ((P.hF x hx).pow 2) (pow_ne_zero 2 hF)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Prof.rho2, P.rho'_of_pos hx]; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; field_simp; ring
  · filter_upwards [lt_mem_nhds hx] with y hy using P.rho'_of_pos hy

theorem Prof.rho2_cont : ContinuousOn P.rho2 (Ioi 0) := by
  have h1 := P.V_cont; have h2 := P.F_cont; have h3 := P.F1_cont; have h4 := P.rho'_cont
  unfold Prof.rho2
  have g1 : Continuous fun x => P.b * (x * P.V x) := continuous_const.mul (continuous_id.mul h1)
  have g2 : Continuous fun x => 2 * P.F1 x * P.rho' x := (continuous_const.mul h3).mul h4
  exact (g1.continuousOn.div h2.continuousOn fun x hx => (P.F_pos hx).ne').sub
    (g2.continuousOn.div h2.continuousOn fun x hx => (P.F_pos hx).ne')

theorem Prof.rho2_le {x : ℝ} (hx : 0 < x) : |P.rho2 x| ≤ C ^ 2 / c * (1 + 1 / c) + 2 * C * Kr c C / c := by
  have hF := P.F_pos hx; have hb := P.b_pos; have hbC := P.b_le; have hC := P.C_pos; have hc := P.c_pos
  have hK := Kr_pos P
  have hF1 := P.F_ge x hx.le
  have hV := P.V_dec x hx.le
  obtain ⟨r1, r2⟩ := P.rho'_le x hx.le
  have hF1a := P.F1_le hx.le
  have hex : x * Real.exp (-(c * x)) ≤ 1 / c := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hc]
    linarith [Real.add_one_le_exp (c * x)]
  have a1 : |P.b * (x * P.V x) / P.F x| ≤ C ^ 2 / c * (1 + 1 / c) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hF, abs_of_pos hx, abs_of_pos hb, div_le_iff₀ hF]
    rcases le_total x 1 with h | h
    · rw [min_eq_left h] at hF1
      have hV2 := P.V_le hx.le
      calc _ ≤ C * (x * C) := by gcongr
        _ = C ^ 2 / c * (1 + 0) * (c * x) := by field_simp; ring
        _ ≤ _ := by gcongr; positivity
    · rw [min_eq_right h, mul_one] at hF1
      calc _ ≤ C * (x * (C * Real.exp (-(c * x)))) := by gcongr
        _ = C ^ 2 * (x * Real.exp (-(c * x))) := by ring
        _ ≤ C ^ 2 * (1 / c) := by gcongr
        _ = C ^ 2 / c * (0 + 1 / c) * c := by field_simp; ring
        _ ≤ _ := by gcongr; norm_num
  have a2 : |2 * P.F1 x * P.rho' x / P.F x| ≤ 2 * C * Kr c C / c := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hF, abs_two, div_le_iff₀ hF]
    rcases le_total x 1 with h | h
    · rw [min_eq_left h] at hF1
      calc _ ≤ 2 * C * (Kr c C * x) := by gcongr
        _ = 2 * C * Kr c C / c * (c * x) := by field_simp
        _ ≤ _ := by gcongr
    · rw [min_eq_right h, mul_one] at hF1
      calc _ ≤ 2 * C * Kr c C := by gcongr
        _ = 2 * C * Kr c C / c * c := by field_simp
        _ ≤ _ := by gcongr
  exact (abs_sub _ _).trans (add_le_add a1 a2)

/-! ### scaled layer functions -/

/-- `1/(1 + x/δ)` -/
def gd (δ x : ℝ) : ℝ := 1 / (1 + x / δ)
theorem gd_pos {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) : 0 < gd δ x := by unfold gd; positivity
theorem gd_le {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) : gd δ x ≤ 1 := by
  unfold gd; rw [div_le_one (by positivity)]; have : 0 ≤ x / δ := by positivity
  linarith
theorem x_gd {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) : x * gd δ x ≤ δ := by
  unfold gd; rw [mul_one_div, div_le_iff₀ (by positivity), mul_add, mul_one, mul_div_cancel₀ _ hδ.ne']; linarith

theorem gd_sq_int {δ : ℝ} (hδ : 0 < δ) : IntegrableOn (fun x => gd δ x ^ 2) (Ioi 0) ∧ ∫ x in Ioi (0:ℝ), gd δ x ^ 2 = δ := by
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt (fun x => -δ * gd δ x) (gd δ x ^ 2) x := fun x hx => by
    have hx : 0 ≤ x := hx
    have h0 : (1 + x / δ) ≠ 0 := by positivity
    have h1 := ((((hasDerivAt_id' x).div_const δ).const_add 1).fun_inv h0).const_mul (-δ)
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [gd])
    unfold gd; field_simp
  have ht : Tendsto (fun x => -δ * gd δ x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 + x / δ) atTop atTop := tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hδ)
    have := (h1.inv_tendsto_atTop).const_mul (-δ)
    rw [mul_zero] at this
    refine this.congr fun x => by simp [gd]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun x _ => sq_nonneg _) ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x _ => sq_nonneg _) ht]
  simp [gd]

theorem gd_contOn {δ : ℝ} (hδ : 0 < δ) : ContinuousOn (gd δ) (Ioi 0) := by
  unfold gd
  have g : Continuous fun x : ℝ => 1 + x / δ := continuous_const.add (continuous_id.div_const δ)
  refine ContinuousOn.div continuousOn_const g.continuousOn fun x hx => ?_
  have h1 : 0 < x := hx
  have h2 : 0 < 1 + x / δ := by positivity
  exact h2.ne'

theorem gd_memLp {δ : ℝ} (hδ : 0 < δ) : MemLp (fun x => (gd δ x : ℂ)) 2 μp := by
  rw [memLp_two_iff_integrable_sq_norm]
  · refine (gd_sq_int hδ).1.congr (ae_of_all _ fun x => ?_)
    simp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · exact (Complex.continuous_ofReal.comp_continuousOn (gd_contOn hδ)).aestronglyMeasurable measurableSet_Ioi

/-- as an element of `L²` -/
def gdL {δ : ℝ} (hδ : 0 < δ) : L2 := (gd_memLp hδ).toLp _
theorem gdL_ae {δ : ℝ} (hδ : 0 < δ) : (gdL hδ : ℝ → ℂ) =ᵐ[μp] fun x => (gd δ x : ℂ) := (gd_memLp hδ).coeFn_toLp
theorem gdL_norm {δ : ℝ} (hδ : 0 < δ) : ‖gdL hδ‖ = √δ := by
  have h1 : ‖gdL hδ‖ ^ 2 = δ := by
    rw [L2.norm_sq]
    refine Eq.trans ?_ (gd_sq_int hδ).2
    apply integral_congr_ae
    filter_upwards [gdL_ae hδ] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 := congrArg Real.sqrt h1
  rwa [Real.sqrt_sq (norm_nonneg _)] at h2

/-- `L²` bound of functions with layer and outer parts -/
theorem L2_lay {δ : ℝ} (hδ : 0 < δ) {f e : L2} {a1 a2 : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (h : ∀ᵐ x ∂μp, ‖f x‖ ≤ a1 * gd δ x + a2 * ‖e x‖) : ‖f‖ ≤ a1 * √δ + a2 * ‖e‖ := by
  have := L2.norm_le3 (f := f) (p1 := gdL hδ) (p2 := e) (p3 := 0) h1 h2 le_rfl (by
    filter_upwards [h, gdL_ae hδ, ae_μp_pos] with x a b hx
    rw [b, Complex.norm_real, Real.norm_of_nonneg (gd_pos hδ hx.le).le]; simpa using a)
  simpa [gdL_norm] using this

theorem lay_dec {g : ℝ → ℝ} {n : ℕ} {K : ℝ} (h : ∀ x, 0 ≤ x → |g x| ≤ K / (1 + x) ^ n) {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    |g (x / δ)| ≤ K * gd δ x ^ n := by
  refine (h _ (by positivity)).trans (le_of_eq ?_)
  unfold gd; rw [div_pow, one_pow, mul_one_div]

theorem lay_deriv {g g' : ℝ → ℝ} (h : ∀ x, HasDerivAt g (g' x) x) (δ x : ℝ) : HasDerivAt (fun x => g (x / δ)) (g' (x / δ) / δ) x := by
  have := (h (x / δ)).comp x ((hasDerivAt_id' x).div_const δ)
  exact this.congr_deriv (by ring)

end

end Tearing
