import Tearing.VA1
import Tearing.HFun
import Tearing.Weights

/-! # The varying-flux trial pair -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-! ### `H¹` functions from real `C¹` functions with exponential bounds -/

theorem memLp_exp2 {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {a1 a2 B1 B2 : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (h : ∀ x > 0, |f x| ≤ B1 * Real.exp (-(a1 * x)) + B2 * Real.exp (-(a2 * x))) :
    MemLp (fun x => (f x : ℂ)) 2 μp ∧ ∀ g : L2, g =ᵐ[μp] (fun x => (f x : ℂ)) → ‖g‖ ≤ B1 / √a1 + B2 / √a2 := by
  have hm : AEStronglyMeasurable (fun x => (f x : ℂ)) μp :=
    (Complex.continuous_ofReal.comp_continuousOn hf).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨i1, e1⟩ := exp_int (2 * a1) (by positivity) 0
  obtain ⟨i2, e2⟩ := exp_int (2 * a2) (by positivity) 0
  have hsq : ∀ x > 0, ‖(f x : ℂ)‖ ^ 2 ≤ 2 * B1 ^ 2 * Real.exp (-(2 * a1 * x)) + 2 * B2 ^ 2 * Real.exp (-(2 * a2 * x)) := by
    intro x hx
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |f x| ^ 2 ≤ (B1 * Real.exp (-(a1 * x)) + B2 * Real.exp (-(a2 * x))) ^ 2 := by gcongr; exact h x hx
      _ ≤ 2 * (B1 * Real.exp (-(a1 * x))) ^ 2 + 2 * (B2 * Real.exp (-(a2 * x))) ^ 2 := by
          nlinarith [sq_nonneg (B1 * Real.exp (-(a1 * x)) - B2 * Real.exp (-(a2 * x)))]
      _ = _ := by
          have q : ∀ a : ℝ, Real.exp (-(2 * a * x)) = Real.exp (-(a * x)) ^ 2 := fun a => by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [q a1, q a2]; ring
  have hint : IntegrableOn (fun x => 2 * B1 ^ 2 * Real.exp (-(2 * a1 * x)) + 2 * B2 ^ 2 * Real.exp (-(2 * a2 * x))) (Ioi 0) :=
    (i1.const_mul _).add (i2.const_mul _)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 (Integrable.mono' hint (hm.norm.pow 2) (ae_μp fun x hx => ?_)), fun g hg => ?_⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq x hx
  · refine L2_norm_le_of (by positivity) (G := fun x => 2 * B1 ^ 2 * Real.exp (-(2 * a1 * x)) + 2 * B2 ^ 2 * Real.exp (-(2 * a2 * x))) ?_ hint ?_
    · filter_upwards [hg, ae_μp_pos] with x a hx; rw [a]; exact hsq x hx
    · rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, e1, e2]
      have : (B1 / √a1 + B2 / √a2) ^ 2 = B1 ^ 2 / a1 + B2 ^ 2 / a2 + 2 * (B1 / √a1 * (B2 / √a2)) := by
        rw [add_sq, div_pow, div_pow, Real.sq_sqrt ha1.le, Real.sq_sqrt ha2.le]; ring
      rw [this]
      have h3 : 0 ≤ 2 * (B1 / √a1 * (B2 / √a2)) := by positivity
      simp only [mul_zero, neg_zero, Real.exp_zero]
      have h4 : 2 * B1 ^ 2 * (1 / (2 * a1)) + 2 * B2 ^ 2 * (1 / (2 * a2)) = B1 ^ 2 / a1 + B2 ^ 2 / a2 := by field_simp
      rw [h4]; linarith

/-- the `H¹` function with values `f` and derivative `f'` -/
def H1.ofR (f f' : ℝ → ℝ) (hc : ContinuousOn f (Ici 0)) (hd : ∀ x > 0, HasDerivAt f (f' x) x)
    (hf : MemLp (fun x => (f x : ℂ)) 2 μp) (hf' : MemLp (fun x => (f' x : ℂ)) 2 μp) : H1 :=
  H1.mk (fun x => f x) (fun x => f' x) hf hf' (fun x hx => by
    have h1 : IntervalIntegrable (fun x => (f' x : ℂ)) volume 0 x := intInt_of_memLp hf' le_rfl hx.le
    have h2 : IntervalIntegrable f' volume 0 x := by
      have := h1.norm
      constructor
      · have := h1.1.re; simpa using this
      · have := h1.2.re; simpa using this
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
      (hc.mono Icc_subset_Ici_self) (fun t ht => hd t ht.1) h2]
    push_cast; ring)

theorem H1.ofR_f {f f' : ℝ → ℝ} {hc : ContinuousOn f (Ici 0)} {hd : ∀ x > 0, HasDerivAt f (f' x) x}
    {hf : MemLp (fun x => (f x : ℂ)) 2 μp} {hf' : MemLp (fun x => (f' x : ℂ)) 2 μp} {x : ℝ} (hx : 0 ≤ x) :
    H1.f (H1.ofR f f' hc hd hf hf') x = f x :=
  H1.mk_f (Complex.continuous_ofReal.comp_continuousOn hc) hx

theorem H1.ofR_d {f f' : ℝ → ℝ} {hc : ContinuousOn f (Ici 0)} {hd : ∀ x > 0, HasDerivAt f (f' x) x}
    {hf : MemLp (fun x => (f x : ℂ)) 2 μp} {hf' : MemLp (fun x => (f' x : ℂ)) 2 μp} :
    (H1.d (H1.ofR f f' hc hd hf hf') : ℝ → ℂ) =ᵐ[μp] fun x => (f' x : ℂ) := H1.mk_d

/-! ### the cut-off `E(x) = (1+x)e^{-x}` -/

def Ec (x : ℝ) : ℝ := (1 + x) * Real.exp (-x)
def Ec1 (x : ℝ) : ℝ := -x * Real.exp (-x)
def Ec2 (x : ℝ) : ℝ := (x - 1) * Real.exp (-x)
theorem expn_deriv (x : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
  simpa using (hasDerivAt_id' x).neg.exp
theorem Ec_deriv (x : ℝ) : HasDerivAt Ec (Ec1 x) x := by
  refine (((hasDerivAt_id' x).const_add 1).fun_mul (expn_deriv x)).congr_deriv ?_
  unfold Ec1; ring
theorem Ec1_deriv (x : ℝ) : HasDerivAt Ec1 (Ec2 x) x := by
  refine (((hasDerivAt_id' x).fun_neg).fun_mul (expn_deriv x)).congr_deriv ?_
  unfold Ec2; ring
theorem Ec_cont : Continuous Ec := by unfold Ec; fun_prop
theorem Ec1_cont : Continuous Ec1 := by unfold Ec1; fun_prop
theorem Ec2_cont : Continuous Ec2 := by unfold Ec2; fun_prop
theorem Ec_zero : Ec 0 = 1 := by simp [Ec]
theorem Ec1_zero : Ec1 0 = 0 := by simp [Ec1]
/-- `(1+x)² e^{-x} ≤ 16 e^{-x/2}` -/
theorem lin_exp {x : ℝ} (hx : 0 ≤ x) : (1 + x) ^ 2 * Real.exp (-x) ≤ 16 * Real.exp (-(1 / 2 * x)) := by
  have h1 := Real.add_one_le_exp (x / 4)
  have h2 : 1 + x ≤ 4 * Real.exp (x / 4) := by linarith
  calc _ ≤ (4 * Real.exp (x / 4)) ^ 2 * Real.exp (-x) := by gcongr
    _ = 16 * (Real.exp (x / 4) * Real.exp (x / 4) * Real.exp (-x)) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

theorem Ec_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Ec x := by unfold Ec; positivity
theorem Ec_le_one {x : ℝ} (hx : 0 ≤ x) : Ec x ≤ 1 := by
  unfold Ec; rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp x]
/-- bounds of all the exponentials with polynomial factors -/
theorem Ec_bds {x : ℝ} (hx : 0 ≤ x) : (1 + x) * |Ec x| ≤ 16 * Real.exp (-(1 / 2 * x)) ∧
    (1 + x) * |Ec1 x| ≤ 16 * Real.exp (-(1 / 2 * x)) ∧ (1 + x) * |Ec2 x| ≤ 16 * Real.exp (-(1 / 2 * x)) := by
  have h := lin_exp hx
  have he := Real.exp_pos (-x)
  refine ⟨?_, ?_, ?_⟩ <;> refine le_trans ?_ h
  · rw [abs_of_nonneg (Ec_nonneg hx)]; unfold Ec; apply le_of_eq; ring
  · unfold Ec1; rw [abs_mul, abs_neg, abs_of_nonneg hx, abs_of_pos he]
    have : (1 + x) * (x * Real.exp (-x)) = ((1 + x) * x) * Real.exp (-x) := by ring
    rw [this]; gcongr; nlinarith
  · unfold Ec2; rw [abs_mul, abs_of_pos he, ← mul_assoc]
    have : |x - 1| ≤ 1 + x := by rw [abs_le]; constructor <;> linarith
    gcongr; nlinarith

/-! ### the outer part of the displacement: `y₁ = ((e-E)/D - xE)/F` -/

def nO (P : Prof c C) (k x : ℝ) : ℝ := (P.er k x - Ec x) / P.D k - x * Ec x
def nO1 (P : Prof c C) (k x : ℝ) : ℝ := (P.er1 k x - Ec1 x) / P.D k - (Ec x + x * Ec1 x)
def nO2 (P : Prof c C) (k x : ℝ) : ℝ := ((k ^ 2 - P.V x) * P.er k x - Ec2 x) / P.D k - (2 * Ec1 x + x * Ec2 x)
def y1 (P : Prof c C) (k x : ℝ) : ℝ := nO P k x / P.F x
def y1' (P : Prof c C) (k x : ℝ) : ℝ := nO1 P k x / P.F x - nO P k x * P.F1 x / P.F x ^ 2

theorem nO_deriv (P : Prof c C) {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) : HasDerivAt (nO P k) (nO1 P k x) x := by
  refine ((((P.er_deriv hk hx).fun_sub (Ec_deriv x)).div_const _).fun_sub ((hasDerivAt_id' x).fun_mul (Ec_deriv x))).congr_deriv ?_
  unfold nO1; ring
theorem nO1_deriv (P : Prof c C) {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) : HasDerivAt (nO1 P k) (nO2 P k x) x := by
  refine ((((P.er1_deriv hk hx).fun_sub (Ec1_deriv x)).div_const _).fun_sub ((Ec_deriv x).fun_add ((hasDerivAt_id' x).fun_mul (Ec1_deriv x)))).congr_deriv ?_
  unfold nO2; ring
theorem nO_cont (P : Prof c C) (k : ℝ) : Continuous (nO P k) :=
  (((P.er_cont k).sub Ec_cont).div_const _).sub (continuous_id.mul Ec_cont)
theorem nO1_cont (P : Prof c C) (k : ℝ) : Continuous (nO1 P k) :=
  (((P.er1_cont k).sub Ec1_cont).div_const _).sub (Ec_cont.add (continuous_id.mul Ec1_cont))

/-- a `C¹` function vanishing at `0` with derivative bounded by `B` -/
theorem mvt0 {f f' : ℝ → ℝ} (hf : Continuous f) (hd : ∀ x > 0, HasDerivAt f (f' x) x) (h0 : f 0 = 0) {B x : ℝ}
    (hx : 0 ≤ x) (hB : ∀ t, 0 < t → t < x → |f' t| ≤ B) : |f x| ≤ B * x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, h0]; simp
  · obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope f f' h hf.continuousOn (fun t ht => hd t ht.1)
    rw [h0, sub_zero, sub_zero, eq_div_iff h.ne'] at e
    rw [← e, abs_mul, abs_of_pos h]
    exact mul_le_mul_of_nonneg_right (hB t ht.1 ht.2) h.le

theorem nO_bounds (hc : 0 < c) (hC : 1 ≤ C) (Ko : ℝ) (hKo : 1 ≤ Ko) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ 1 →
    OF P Ko k → (∀ x, 0 ≤ x → x ≤ 1 → |nO P k x| ≤ K * x ^ 2 ∧ |nO1 P k x| ≤ K * x) ∧
    (∀ x, 0 ≤ x → |nO P k x| ≤ K * Real.exp (-(k / 2 * x))) ∧
    (∀ x, 0 ≤ x → |nO1 P k x| ≤ K * Real.exp (-(c / 2 * x)) + K * k * Real.exp (-(k * x))) := by
  have hC0 : 0 < C := by linarith
  have hKo0 : 0 < Ko := by linarith
  set K := (1 + C) * Ko + 100 * (Ko + 1) with hK
  refine ⟨K, by nlinarith, fun P k hk hk1 h => ?_⟩
  have hD := h.D_pos
  have hDi : 1 / P.D k ≤ Ko := h.D_inv.trans (mul_le_of_le_one_right hKo0.le hk1)
  have hc1 := P.c_le
  have n0 : nO P k 0 = 0 := by unfold nO; rw [P.er_zero hk, Ec_zero]; simp
  have n10 : nO1 P k 0 = 0 := by unfold nO1; rw [P.er1_zero, Ec_zero, Ec1_zero]; field_simp; simp
  have hE : ∀ x, 0 ≤ x → |Ec x| ≤ 16 * Real.exp (-(1 / 2 * x)) ∧ |Ec1 x| ≤ 16 * Real.exp (-(1 / 2 * x)) ∧
      |Ec2 x| ≤ 16 * Real.exp (-(1 / 2 * x)) ∧ x * |Ec x| ≤ 16 * Real.exp (-(1 / 2 * x)) ∧
      x * |Ec1 x| ≤ 16 * Real.exp (-(1 / 2 * x)) ∧ x * |Ec2 x| ≤ 16 * Real.exp (-(1 / 2 * x)) := by
    intro x hx
    obtain ⟨a1, a2, a3⟩ := Ec_bds hx
    have b1 := abs_nonneg (Ec x); have b2 := abs_nonneg (Ec1 x); have b3 := abs_nonneg (Ec2 x)
    have := mul_nonneg hx b1; have := mul_nonneg hx b2; have := mul_nonneg hx b3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hdiv : ∀ {u v : ℝ}, |v| ≤ u → |v / P.D k| ≤ Ko * u := by
    intro u v hv
    rw [abs_div, abs_of_pos hD, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul hDi hv (abs_nonneg _) hKo0.le
  have e1 : ∀ y : ℝ, 0 ≤ y → Real.exp (-y) ≤ 1 := fun y hy => Real.exp_le_one_iff.2 (by linarith)
  -- second derivative
  have b2 : ∀ x, 0 < x → |nO2 P k x| ≤ K := by
    intro x hx
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hE x hx.le
    have ex := e1 (1 / 2 * x) (by positivity)
    have d1 : |(k ^ 2 - P.V x) * (P.er k x / P.D k)| ≤ (1 + C) * Ko := by
      rw [abs_mul]
      have q1 : |k ^ 2 - P.V x| ≤ 1 + C := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg k)]
        have := P.V_le hx.le; nlinarith
      have q2 := h.e_le x hx.le
      have q3 := e1 (k * x) (by positivity)
      gcongr; exact q2.trans (mul_le_of_le_one_right hKo0.le q3)
    have d2 := hdiv a3
    have : nO2 P k x = (k ^ 2 - P.V x) * (P.er k x / P.D k) - Ec2 x / P.D k - (2 * Ec1 x + x * Ec2 x) := by
      unfold nO2; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    have d3 := (abs_sub ((k ^ 2 - P.V x) * (P.er k x / P.D k)) (Ec2 x / P.D k))
    have d4 : |2 * Ec1 x + x * Ec2 x| ≤ 48 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_two, abs_of_pos hx]; linarith
    have d5 : Ko * (16 * Real.exp (-(1 / 2 * x))) ≤ Ko * 16 := by gcongr; linarith
    linarith
  have m1 : ∀ x, 0 ≤ x → |nO1 P k x| ≤ K * x := fun x hx =>
    mvt0 (nO1_cont P k) (fun x hx => nO1_deriv P hk hx) n10 hx fun t ht _ => b2 t ht
  have hK0 : 0 ≤ K := by nlinarith
  have m0 : ∀ x, 0 ≤ x → |nO P k x| ≤ K * x ^ 2 := fun x hx => by
    have := mvt0 (B := K * x) (nO_cont P k) (fun x hx => nO_deriv P hk hx) n0 hx fun t ht htx => (m1 t ht.le).trans (by gcongr)
    calc _ ≤ K * x * x := this
      _ = _ := by ring
  refine ⟨fun x hx _ => ⟨m0 x hx, m1 x hx⟩, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hE x hx
    have ex : Real.exp (-(1 / 2 * x)) ≤ Real.exp (-(k / 2 * x)) := Real.exp_le_exp.2 (by nlinarith)
    have ex2 : Real.exp (-(k * x)) ≤ Real.exp (-(k / 2 * x)) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hk.le hx])
    have : nO P k x = P.er k x / P.D k - Ec x / P.D k - x * Ec x := by unfold nO; ring
    rw [this]
    have d1 := h.e_le x hx
    have d2 := hdiv a1
    have ep := Real.exp_pos (-(k / 2 * x))
    calc _ ≤ |P.er k x / P.D k| + |Ec x / P.D k| + |x * Ec x| := (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ Ko * Real.exp (-(k * x)) + Ko * (16 * Real.exp (-(1 / 2 * x))) + 16 * Real.exp (-(1 / 2 * x)) := by
          rw [abs_mul x, abs_of_nonneg hx]; linarith
      _ ≤ Ko * Real.exp (-(k / 2 * x)) + Ko * (16 * Real.exp (-(k / 2 * x))) + 16 * Real.exp (-(k / 2 * x)) := by gcongr
      _ = (17 * Ko + 16) * Real.exp (-(k / 2 * x)) := by ring
      _ ≤ _ := by gcongr; nlinarith
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hE x hx
    have ex : Real.exp (-(1 / 2 * x)) ≤ Real.exp (-(c / 2 * x)) := Real.exp_le_exp.2 (by nlinarith)
    have : nO1 P k x = P.er1 k x / P.D k - Ec1 x / P.D k - (Ec x + x * Ec1 x) := by unfold nO1; ring
    rw [this]
    have d1 := h.e1_le x hx
    have d2 := hdiv a2
    have ep := Real.exp_pos (-(c / 2 * x)); have ep2 := Real.exp_pos (-(k * x))
    have ek := e1 (k * x) (by positivity)
    have d3 : |Ec x + x * Ec1 x| ≤ 32 * Real.exp (-(1 / 2 * x)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul x, abs_of_nonneg hx]; linarith
    calc _ ≤ |P.er1 k x / P.D k| + |Ec1 x / P.D k| + |Ec x + x * Ec1 x| := (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ Ko * (Real.exp (-(k * x)) * (Real.exp (-(c / 2 * x)) + k)) + Ko * (16 * Real.exp (-(1 / 2 * x))) +
          32 * Real.exp (-(1 / 2 * x)) := by linarith
      _ = Ko * (Real.exp (-(k * x)) * Real.exp (-(c / 2 * x))) + Ko * k * Real.exp (-(k * x)) +
          Ko * (16 * Real.exp (-(1 / 2 * x))) + 32 * Real.exp (-(1 / 2 * x)) := by ring
      _ ≤ Ko * (1 * Real.exp (-(c / 2 * x))) + Ko * k * Real.exp (-(k * x)) + Ko * (16 * Real.exp (-(c / 2 * x))) +
          32 * Real.exp (-(c / 2 * x)) := by gcongr
      _ = (17 * Ko + 32) * Real.exp (-(c / 2 * x)) + Ko * k * Real.exp (-(k * x)) := by ring
      _ ≤ _ := by gcongr <;> nlinarith

/-- bounds of `y₁` -/
theorem y1_bounds (hc : 0 < c) (hC : 1 ≤ C) (Ko : ℝ) (hKo : 1 ≤ Ko) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ 1 →
    OF P Ko k → (∀ x, 0 ≤ x → |y1 P k x| ≤ K * x ∧ |y1 P k x| ≤ K * Real.exp (-(k / 2 * x))) ∧
    (∀ x > 0, |y1' P k x| ≤ K * Real.exp (-(c / 2 * x)) + K * k * Real.exp (-(k * x))) := by
  obtain ⟨K1, hK1, h1⟩ := nO_bounds hc hC Ko hKo
  have hC0 : 0 < C := by linarith
  have hee : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  set K := (K1 / c + K1 * C / c ^ 2) * Real.exp 1 + 1 with hK
  have hK10 : 0 < K1 := by linarith
  have t1 : K1 / c ≤ (K1 / c + K1 * C / c ^ 2) * Real.exp 1 := by
    have a1 : 0 ≤ K1 / c := by positivity
    have a2 : 0 ≤ K1 * C / c ^ 2 := by positivity
    nlinarith
  have t2 : K1 / c + K1 * C / c ^ 2 ≤ (K1 / c + K1 * C / c ^ 2) * Real.exp 1 := le_mul_of_one_le_right (by positivity) hee
  refine ⟨K, by have : 0 ≤ (K1 / c + K1 * C / c ^ 2) * Real.exp 1 := by positivity
                linarith, fun P k hk hk1 h => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h1 P k hk hk1 h
  have hc1 := P.c_le
  have hKpos : 0 ≤ K := by linarith [t1, (by positivity : 0 ≤ K1 / c)]
  have lowE : ∀ {a x : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ x → x ≤ 1 → 1 ≤ Real.exp 1 * Real.exp (-(a * x)) := by
    intro a x h1 h2 h3 h4
    rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases hx.eq_or_lt with h0 | h0
    · rw [← h0]; unfold y1; rw [P.F0]; simp; exact hKpos
    have hF := P.F_pos h0
    have hFge := P.F_ge x hx
    unfold y1
    rw [abs_div, abs_of_pos hF]
    rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_left hx1] at hFge
      have b1 : |nO P k x| / P.F x ≤ K1 / c * x := by
        calc _ ≤ K1 * x ^ 2 / (c * x) := by gcongr; exact (a1 x hx hx1).1
          _ = _ := by field_simp
      refine ⟨b1.trans (by gcongr; linarith), ?_⟩
      have b2 := lowE (a := k / 2) (by positivity) (by linarith) hx hx1
      calc _ ≤ K1 / c * 1 := b1.trans (by gcongr)
        _ ≤ K1 / c * (Real.exp 1 * Real.exp (-(k / 2 * x))) := by gcongr
        _ = (K1 / c * Real.exp 1) * Real.exp (-(k / 2 * x)) := by ring
        _ ≤ _ := by
            gcongr
            have : 0 ≤ K1 * C / c ^ 2 * Real.exp 1 := by positivity
            rw [hK, add_mul]; linarith
    · rw [min_eq_right hx1, mul_one] at hFge
      have b1 : |nO P k x| / P.F x ≤ K1 / c * Real.exp (-(k / 2 * x)) := by
        calc _ ≤ K1 * Real.exp (-(k / 2 * x)) / c := by gcongr; exact a2 x hx
          _ = _ := by ring
      refine ⟨b1.trans ?_, b1.trans (by gcongr; linarith)⟩
      have : Real.exp (-(k / 2 * x)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hk.le hx; linarith)
      calc _ ≤ K1 / c * x := by gcongr; linarith
        _ ≤ _ := by gcongr; linarith
  · have hF := P.F_pos hx
    have hFge := P.F_ge x hx.le
    have e0 : |y1' P k x| ≤ |nO1 P k x| / P.F x + |nO P k x| * |P.F1 x| / P.F x ^ 2 := by
      unfold y1'
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_div, abs_mul, abs_of_pos hF, abs_of_pos (pow_pos hF 2)]
    have ep := Real.exp_pos (-(c / 2 * x)); have ep2 := Real.exp_pos (-(k * x))
    have hKk : 0 ≤ K * k * Real.exp (-(k * x)) := by
      have : 0 ≤ K := by linarith [t1, (by positivity : 0 ≤ K1 / c)]
      positivity
    rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_left hx1] at hFge
      have b1 : |y1' P k x| ≤ K1 / c + K1 * C / c ^ 2 := by
        refine e0.trans ?_
        have c1 : |nO1 P k x| / P.F x ≤ K1 / c := by
          calc _ ≤ K1 * x / (c * x) := by gcongr; exact (a1 x hx.le hx1).2
            _ = _ := by field_simp
        have c2 : |nO P k x| * |P.F1 x| / P.F x ^ 2 ≤ K1 * C / c ^ 2 := by
          calc _ ≤ (K1 * x ^ 2) * C / (c * x) ^ 2 := by gcongr; exacts [(a1 x hx.le hx1).1, P.F1_le hx.le]
            _ = _ := by field_simp
        linarith
      have b2 := lowE (a := c / 2) (by positivity) (by linarith) hx.le hx1
      have : K1 / c + K1 * C / c ^ 2 ≤ K * Real.exp (-(c / 2 * x)) := by
        calc _ ≤ (K1 / c + K1 * C / c ^ 2) * (Real.exp 1 * Real.exp (-(c / 2 * x))) := le_mul_of_one_le_right (by positivity) b2
          _ = ((K1 / c + K1 * C / c ^ 2) * Real.exp 1) * Real.exp (-(c / 2 * x)) := by ring
          _ ≤ _ := by gcongr; linarith
      linarith
    · rw [min_eq_right hx1, mul_one] at hFge
      have c1 : |nO1 P k x| / P.F x ≤ K1 / c * Real.exp (-(c / 2 * x)) + K1 / c * k * Real.exp (-(k * x)) := by
        calc _ ≤ (K1 * Real.exp (-(c / 2 * x)) + K1 * k * Real.exp (-(k * x))) / c := by gcongr; exact a3 x hx.le
          _ = _ := by ring
      have c2 : |nO P k x| * |P.F1 x| / P.F x ^ 2 ≤ K1 * C / c ^ 2 * Real.exp (-(c / 2 * x)) := by
        have d1 : |nO P k x| ≤ K1 := (a2 x hx.le).trans (mul_le_of_le_one_right hK10.le (Real.exp_le_one_iff.2 (by have := mul_nonneg hk.le hx.le; linarith)))
        have d2 : |P.F1 x| ≤ C * Real.exp (-(c / 2 * x)) := (P.F1_dec x hx.le).trans (by
          gcongr; linarith)
        calc _ ≤ K1 * (C * Real.exp (-(c / 2 * x))) / c ^ 2 := by gcongr
          _ = _ := by ring
      have c3 : K1 / c * k * Real.exp (-(k * x)) ≤ K * k * Real.exp (-(k * x)) := by gcongr; linarith
      have c4 : (K1 / c + K1 * C / c ^ 2) * Real.exp (-(c / 2 * x)) ≤ K * Real.exp (-(c / 2 * x)) := by gcongr; linarith
      linarith

end

end Tearing
