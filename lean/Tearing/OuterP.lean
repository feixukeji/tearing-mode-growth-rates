import Tearing.Space

/-! # Positivity and bounds of the outer solution -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C)

/-- `e_k` as a real function -/
def Prof.er (k x : ℝ) : ℝ := (H1.f (P.e k) x).re
/-- `e_k'` as a real function -/
def Prof.er1 (k x : ℝ) : ℝ := (H1.f (P.e1 k) x).re

variable {k : ℝ}

theorem Prof.f_e (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) : H1.f (P.e k) x = (P.er k x : ℂ) := by
  apply Complex.ext
  · simp [Prof.er]
  · simp [(P.outer hk).re x hx]
theorem Prof.f_e1 (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) : H1.f (P.e1 k) x = (P.er1 k x : ℂ) := by
  apply Complex.ext
  · simp [Prof.er1]
  · simp [(P.outer hk).re1 x hx]
theorem Prof.d_e (hk : 0 < k) : (H1.d (P.e k) : ℝ → ℂ) =ᵐ[μp] fun x => (P.er1 k x : ℂ) := by
  rw [← (P.outer hk).h1]
  filter_upwards [H1.ae_eq (P.e1 k), ae_μp_pos] with x a b
  rw [a, P.f_e1 hk b.le]
theorem Prof.er_cont (k : ℝ) : Continuous (P.er k) :=
  Complex.continuous_re.comp (H1.f_continuous _)
theorem Prof.er1_cont (k : ℝ) : Continuous (P.er1 k) :=
  Complex.continuous_re.comp (H1.f_continuous _)
theorem Prof.er_zero (hk : 0 < k) : P.er k 0 = 1 := by simp [Prof.er, (P.outer hk).e0]
theorem Prof.er1_zero (k : ℝ) : P.er1 k 0 = P.D k := rfl

theorem Prof.er_deriv (hk : 0 < k) {x : ℝ} (hx : 0 < x) : HasDerivAt (P.er k) (P.er1 k x) x := by
  have h := H1.hasDerivAt (P.outer hk).h1 hx
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h)

theorem Prof.er1_deriv (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (P.er1 k) ((k ^ 2 - P.V x) * P.er k x) x := by
  have hg : Continuous (fun x => ((k:ℂ) ^ 2 - P.V x) * H1.f (P.e k) x) :=
    (continuous_const.sub (Complex.continuous_ofReal.comp P.V_cont)).mul (H1.f_continuous _)
  have h := H1.hasDerivAt_of_cont (u := P.e1 k) hg (by
    have h2 := (P.outer hk).h2
    have : (H1.d (P.e1 k) : ℝ → ℂ) = (((k:ℂ) ^ 2 • H1.toL2 (P.e k) - mulL P.V (H1.toL2 (P.e k)) : L2) :
      ℝ → ℂ) := by rw [h2]
    rw [this]
    filter_upwards [Lp.coeFn_sub ((k:ℂ) ^ 2 • H1.toL2 (P.e k)) (mulL P.V (H1.toL2 (P.e k))),
      Lp.coeFn_smul ((k:ℂ) ^ 2) (H1.toL2 (P.e k)), mulL_ae P.bddV (H1.toL2 (P.e k)),
      H1.ae_eq (P.e k)] with x a1 a2 a3 a4
    rw [a1, Pi.sub_apply, a2, Pi.smul_apply, a3, a4, smul_eq_mul]; ring) hx
  have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  refine h3.congr_deriv ?_
  rw [Complex.reCLM_apply, P.f_e hk hx.le]
  have : ((k:ℂ) ^ 2 - P.V x) * (P.er k x : ℂ) = (((k ^ 2 - P.V x) * P.er k x : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

/-- the only solution vanishing to second order at a point is zero to the left of it -/
theorem Prof.er_no_double_zero (hk : 0 < k) {x1 : ℝ} (hx1 : 0 < x1) (h0 : P.er k x1 = 0)
    (h1 : P.er1 k x1 = 0) : False := by
  set L := 1 + k ^ 2 + C with hL
  have hC := P.C_pos
  let h : ℝ → ℝ := fun x => (P.er k x ^ 2 + P.er1 k x ^ 2) * Real.exp (L * x)
  have hd : ∀ x ∈ Ioo 0 x1, HasDerivAt h ((2 * P.er k x * P.er1 k x +
      2 * P.er1 k x * ((k ^ 2 - P.V x) * P.er k x)) * Real.exp (L * x) +
      (P.er k x ^ 2 + P.er1 k x ^ 2) * (Real.exp (L * x) * L)) x := by
    intro x hx
    have a := P.er_deriv hk hx.1
    have b := P.er1_deriv hk hx.1
    have e1 : HasDerivAt (fun x => Real.exp (L * x)) (Real.exp (L * x) * L) x := by
      have := ((hasDerivAt_id' x).const_mul L).exp
      simpa using this
    refine (((a.fun_pow 2).fun_add (b.fun_pow 2)).fun_mul e1).congr_deriv ?_
    norm_num
  have hm : MonotoneOn h (Icc 0 x1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x1)
    · exact (((P.er_cont k).pow 2).add ((P.er1_cont k).pow 2)).mul (by fun_prop) |>.continuousOn
    · rw [interior_Icc]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro x hx
      rw [(hd x hx).deriv]
      have hV := abs_le.1 (P.V_le hx.1.le)
      have hE := Real.exp_pos (L * x)
      have : 0 ≤ 2 * P.er k x * P.er1 k x + 2 * P.er1 k x * ((k ^ 2 - P.V x) * P.er k x) +
          (P.er k x ^ 2 + P.er1 k x ^ 2) * L := by
        generalize P.er k x = u, P.er1 k x = v at *
        have h2 : |1 + k ^ 2 - P.V x| ≤ L := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg k, hV.1, hV.2]
        have h3 : |2 * u * v| ≤ u ^ 2 + v ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u + v), sq_nonneg (u - v)]
        have h4 : |2 * u * v * (1 + k ^ 2 - P.V x)| ≤ (u ^ 2 + v ^ 2) * L := by
          rw [abs_mul]; exact mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
        have := (abs_le.1 h4).1
        nlinarith
      nlinarith
  have := hm (left_mem_Icc.2 hx1.le) (right_mem_Icc.2 hx1.le) hx1.le
  simp only [h, h0, h1, P.er_zero hk] at this
  norm_num at this
  nlinarith [sq_nonneg (P.er1 k 0)]

/-- `e_k` cut off to the left of `x1` -/
theorem Prof.trunc_exists (hk : 0 < k) {x1 : ℝ} (hx1 : 0 < x1) (h0 : P.er k x1 = 0) :
    ∃ v : H10, (∀ x, 0 ≤ x → H1.f (v:H1) x = if x1 ≤ x then (P.er k x : ℂ) else 0) ∧
      (H1.d (v:H1) : ℝ → ℂ) =ᵐ[μp] fun x => if x1 ≤ x then (P.er1 k x : ℂ) else 0 := by
  let g : ℝ → ℂ := (Ici x1).indicator (H1.d (P.e k))
  let v : ℝ → ℂ := (Ici x1).indicator (H1.f (P.e k))
  have hg : MemLp g 2 μp := (L2.memLp _).indicator measurableSet_Ici.nullMeasurableSet
  have hv : MemLp v 2 μp := (H1.f_memLp _).indicator measurableSet_Ici.nullMeasurableSet
  have v0 : v 0 = 0 := indicator_of_notMem (by simpa using hx1) _
  have hfx1 : H1.f (P.e k) x1 = 0 := by rw [P.f_e hk hx1.le, h0]; simp
  have hprim : ∀ x, 0 ≤ x → v x = v 0 + ∫ t in (0:ℝ)..x, g t := by
    intro x hx
    rw [v0, zero_add]
    rcases lt_or_ge x x1 with h | h
    · have e1 : ∫ t in (0:ℝ)..x, g t = 0 := by
        rw [intervalIntegral.integral_of_le hx]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        exact indicator_of_notMem (by simpa using ht.2.trans_lt h) _
      rw [e1]; exact indicator_of_notMem (by simpa using h) _
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := x1)
        (intInt_of_memLp hg le_rfl hx1.le) (intInt_of_memLp hg hx1.le hx)]
      have e1 : ∫ t in (0:ℝ)..x1, g t = 0 := by
        rw [intervalIntegral.integral_of_le hx1.le, integral_Ioc_eq_integral_Ioo]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        exact indicator_of_notMem (by simpa using ht.2) _
      have e2 : ∫ t in x1..x, g t = ∫ t in x1..x, H1.d (P.e k) t := by
        rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
          indicator_of_mem (show t ∈ Ici x1 from ht.1.le) _
      rw [e1, e2, ← H1.f_sub_eq _ hx1.le hx, hfx1, zero_add, sub_zero]
      exact indicator_of_mem (show x ∈ Ici x1 from h) _
  have hcont : ContinuousOn v (Ici 0) := by
    have : ∀ x ∈ Ici (0:ℝ), v x = prim g x := fun x hx => by
      rw [hprim x hx, v0, zero_add, prim_of_nonneg _ hx]
    exact (prim_continuous hg).continuousOn.congr this
  let u : H1 := H1.mk v g hv hg fun x hx => hprim x hx.le
  have hu : ∀ x, 0 ≤ x → H1.f u x = v x := fun x hx => H1.mk_f hcont hx
  refine ⟨⟨u, by rw [mem_H10, hu 0 le_rfl, v0]⟩, fun x hx => ?_, ?_⟩
  · rw [hu x hx]
    by_cases h : x1 ≤ x
    · rw [if_pos h, ← P.f_e hk hx]; exact indicator_of_mem (show x ∈ Ici x1 from h) _
    · rw [if_neg h]; exact indicator_of_notMem (show x ∉ Ici x1 from h) _
  · have h1 : (H1.d u : ℝ → ℂ) =ᵐ[μp] g := H1.mk_d
    filter_upwards [h1, P.d_e hk] with x a b
    rw [a]
    by_cases h : x1 ≤ x
    · rw [if_pos h, ← b]; exact indicator_of_mem (show x ∈ Ici x1 from h) _
    · rw [if_neg h]; exact indicator_of_notMem (show x ∉ Ici x1 from h) _

/-- **Lemma 2.1 (b)**: `e_k > 0`. -/
theorem Prof.er_pos (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) : 0 < P.er k x := by
  by_contra hneg
  push Not at hneg
  have h1 : (0:ℝ) ∈ Icc (P.er k x) (P.er k 0) := ⟨hneg, by rw [P.er_zero hk]; exact zero_le_one⟩
  obtain ⟨x1, hx1, hz⟩ := intermediate_value_Icc' hx (P.er_cont k).continuousOn h1
  have hx1p : 0 < x1 := by
    rcases hx1.1.eq_or_lt with h | h
    · exfalso; rw [← h] at hz; rw [P.er_zero hk] at hz; exact one_ne_zero hz
    · exact h
  obtain ⟨v, hv, hdv⟩ := P.trunc_exists hk hx1p hz
  have e1 : Qs P k (P.e k) v = 0 := by
    rw [Qs_e P hk, show H1.f (v:H1) 0 = 0 from v.2]; simp
  have e2 : Qs P k (P.e k) v = Qs P k v v := by
    have a1 : ⟪H1.d (v:H1), H1.d (P.e k)⟫ = ⟪H1.d (v:H1), H1.d (v:H1)⟫ := by
      rw [L2.inner_eq, L2.inner_eq]; apply integral_congr_ae
      filter_upwards [hdv, P.d_e hk] with y a b
      rw [a, b]; split_ifs <;> simp
    have a2 : ⟪H1.toL2 (v:H1), H1.toL2 (P.e k)⟫ = ⟪H1.toL2 (v:H1), H1.toL2 (v:H1)⟫ := by
      rw [L2.inner_eq, L2.inner_eq]; apply integral_congr_ae
      filter_upwards [H1.ae_eq (v:H1), H1.ae_eq (P.e k), ae_μp_pos] with y a b h
      rw [a, b, hv y h.le, P.f_e hk h.le]; split_ifs <;> simp
    have a3 : ⟪H1.toL2 (v:H1), mulL P.V (H1.toL2 (P.e k))⟫ =
        ⟪H1.toL2 (v:H1), mulL P.V (H1.toL2 (v:H1))⟫ := by
      rw [mulL_add_inner P.bddV, mulL_add_inner P.bddV]; apply integral_congr_ae
      filter_upwards [H1.ae_eq (v:H1), H1.ae_eq (P.e k), ae_μp_pos] with y a b h
      rw [a, b, hv y h.le, P.f_e hk h.le]; split_ifs <;> simp
    simp only [Qs, ipk, a1, a2, a3]
  rw [e1, Qs_self] at e2
  have e3 : Qr P k v = 0 := by exact_mod_cast e2.symm
  have e4 := Qr_ge P k v
  rw [e3] at e4
  have e5 : ‖H1.toL2 (v:H1)‖ ^ 2 ≤ 0 := by
    have : 0 < k ^ 2 := by positivity
    nlinarith [sq_nonneg ‖H1.toL2 (v:H1)‖]
  have e6 : H1.toL2 (v:H1) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm e5 (sq_nonneg _)))
  have e7 : (v:H1) = 0 := H1.toL2_injective (by rw [e6]; simp)
  have e8 : ∀ y, x1 < y → P.er k y = 0 := by
    intro y hy
    have := hv y (hx1p.trans hy).le
    rw [e7, if_pos hy.le] at this
    simpa using this.symm
  have e9 : P.er1 k x1 = 0 := by
    have : Tendsto (P.er1 k) (𝓝[>] x1) (𝓝 (P.er1 k x1)) :=
      ((P.er1_cont k).tendsto x1).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique this (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h1 := P.er_deriv hk (hx1p.trans hy)
    have h2 : HasDerivAt (P.er k) 0 y := by
      refine (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (show x1 < y from hy)] with w hw using e8 w hw
    exact h2.unique h1
  exact P.er_no_double_zero hk hx1p hz e9

/-- Wronskian with `F`: `(e' F - e F')' = k² e F`. -/
theorem Prof.wronskian (hk : 0 < k) {X : ℝ} (hX : 0 ≤ X) :
    P.er1 k X * P.F X - P.er k X * P.F1 X + P.b = k ^ 2 * ∫ x in (0:ℝ)..X, P.er k x * P.F x := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hX
    (f := fun x => P.er1 k x * P.F x - P.er k x * P.F1 x)
    (f' := fun x => k ^ 2 * (P.er k x * P.F x))
    (((P.er1_cont k).mul P.F_cont).sub ((P.er_cont k).mul P.F1_cont)).continuousOn
    (fun x hx => by
      refine (((P.er1_deriv hk hx.1).fun_mul (P.hF x hx.1)).fun_sub
        ((P.er_deriv hk hx.1).fun_mul (P.hF1 x hx.1))).congr_deriv ?_
      ring)
    ((continuous_const.mul ((P.er_cont k).mul P.F_cont)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at this
  rw [this, P.F0, P.er_zero hk, P.F1_0]; ring

end

end Tearing
