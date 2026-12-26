import Tearing.Hardy
import Tearing.PcCF
import Tearing.CFA

/-! # Norms for the varying-flux regime (Lemma 4.1 and (6.2)-(6.3)) -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- the part of the flux that vanishes at the neutral line: `χ = ψ - ψ(0) e₁` -/
def chi (P : Prof c C) (U : HH) : H10 :=
  ⟨HH.p1 U - HH.p0 U • P.e 1, by
    rw [mem_H10, H1.f_sub, H1.f_smul, (P.outer one_pos).e0, HH.p0_apply]; ring⟩

/-- the amplitude of the outer field: `χ(1)` -/
def iA (P : Prof c C) : HH →L[ℂ] ℂ :=
  (H1.ev 1).comp (HH.p1 - (HH.p0).smulRight (P.e 1))

theorem iA_apply (P : Prof c C) (U : HH) : iA P U = H1.f (chi P U : H1) 1 := rfl

/-- the energy norm squared `Q(χ) + ∫ m|w|² + κ‖ξ‖_k²` -/
def NV2 (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ : ℝ) (U : HH) : ℝ :=
  Qr P k (chi P U) + wq m (wL P U) + κ * nk2 k (HH.x U)
def NV (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ : ℝ) (U : HH) : ℝ := √(NV2 P k m κ U)

/-- the parameters of the varying-flux regime: `σ = λ/δ²`, `κ = (λ b δ)²`; the damping weight satisfies
`σ/2 ≤ m` near the neutral line and `|m-σ| ≤ M₀(1+σx^{3/4})`. -/
structure VP (P : Prof c C) (l0 l1 M0 d1 : ℝ) (k δ l σ κ : ℝ) (m : ℝ → ℝ) : Prop where
  hk : 0 < k
  hk1 : k ≤ 1
  hδ : 0 < δ
  hδ1 : δ ≤ d1
  hl : l0 ≤ l
  hl1 : l ≤ l1
  hσ : σ = l / δ ^ 2
  hκ : κ = (l * P.b * δ) ^ 2
  hm : BddM m
  hm0 : ∀ x > 0, 0 ≤ m x
  hms : ∀ x > 0, |m x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))

variable {P : Prof c C} {l0 l1 M0 d1 k δ l σ κ : ℝ} {m : ℝ → ℝ}

theorem NV_parts (hk : 0 < k) (hm0 : ∀ x > 0, 0 ≤ m x) (hκ : 0 ≤ κ) (U : HH) :
    0 ≤ NV P k m κ U ∧ NV P k m κ U ^ 2 = NV2 P k m κ U ∧ √(Qr P k (chi P U)) ≤ NV P k m κ U ∧
      0 ≤ Qr P k (chi P U) ∧ Qr P k (chi P U) ≤ NV2 P k m κ U ∧ wq m (wL P U) ≤ NV2 P k m κ U ∧
      κ * nk2 k (HH.x U) ≤ NV2 P k m κ U := by
  have h1 : 0 ≤ Qr P k (chi P U) := by
    have := Qr_ge P k (chi P U)
    exact (by positivity : (0:ℝ) ≤ k ^ 2 * ‖H1.toL2 (chi P U : H1)‖ ^ 2).trans this
  have h2 := wq_nonneg hm0 (wL P U)
  have h3 := mul_nonneg hκ (nk2_nonneg k (HH.x U))
  have h4 : 0 ≤ NV2 P k m κ U := by unfold NV2; linarith
  refine ⟨Real.sqrt_nonneg _, Real.sq_sqrt h4, Real.sqrt_le_sqrt ?_, h1, ?_, ?_, ?_⟩ <;> unfold NV2 <;> linarith

/-- integrals against the exponential weight -/
theorem exp_lin {a : ℝ} (ha : 0 < a) : ∃ J, 0 < J ∧ IntegrableOn (fun x => (1 + x) ^ 2 * Real.exp (-(a * x))) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), (1 + x) ^ 2 * Real.exp (-(a * x)) ≤ J := by
  have h1 := (exp_int a ha 0).1
  have h2 : IntegrableOn (fun x : ℝ => x ^ (2:ℝ) * Real.exp (-(a * x))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := a) (by norm_num) one_pos ha
    refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; ring_nf
  have h3 : IntegrableOn (fun x => (1 + x) ^ 2 * Real.exp (-(a * x))) (Ioi 0) := by
    refine Integrable.mono' ((h1.add h2).const_mul 2) (by fun_prop) (ae_μp fun x hx => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    rw [Real.rpow_two, ← one_add_mul, ← mul_assoc]
    gcongr; nlinarith [sq_nonneg (x - 1)]
  exact ⟨max 1 _, lt_of_lt_of_le one_pos (le_max_left _ _), h3, le_max_right _ _⟩

theorem sqrt_le_one_add {x : ℝ} (hx : 0 ≤ x) : √x ≤ 1 + x := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

/-- `|χ| ≤ K(1+x)(√Q(χ) + |A|)` and the finer version near `0` -/
theorem chi_point (P : Prof c C) (k : ℝ) (U : HH) {x : ℝ} (hx : 0 ≤ x) :
    ‖H1.f (chi P U : H1) x‖ ≤ Kp c C * (√x * √(Qr P k (chi P U)) + min x 1 * ‖iA P U‖) :=
  H10_pointwise1 P (k := k) (chi P U) hx

theorem Kp_pos (P : Prof c C) : 0 < Kp c C := by
  have := P.c_pos; have := P.C_pos; unfold Kp; positivity

theorem chi_point' (P : Prof c C) (k : ℝ) (U : HH) {x : ℝ} (hx : 0 ≤ x) :
    ‖H1.f (chi P U : H1) x‖ ≤ Kp c C * (1 + x) * (√(Qr P k (chi P U)) + ‖iA P U‖) := by
  have hK := Kp_pos P
  refine (chi_point P k U hx).trans ?_
  have h1 := sqrt_le_one_add hx
  have h2 : min x 1 ≤ 1 + x := (min_le_right _ _).trans (by linarith)
  have h3 := Real.sqrt_nonneg (Qr P k (chi P U))
  have h4 := norm_nonneg (iA P U)
  calc _ ≤ Kp c C * ((1 + x) * √(Qr P k (chi P U)) + (1 + x) * ‖iA P U‖) := by gcongr
    _ = _ := by ring

theorem p1_chi (P : Prof c C) (U : HH) : HH.p1 U = (chi P U : H1) + HH.p0 U • P.e 1 := by
  change _ = (HH.p1 U - HH.p0 U • P.e 1) + _; abel

theorem EB.mono' {k E E' : ℝ} (h : EB P k E) (hE : E ≤ E') : EB P k E' :=
  ⟨h.E1.trans hE, fun x hx => (h.e_le x hx).trans hE, fun x hx => (h.e1_le x hx).trans hE, h.d_le.trans hE, h.L2_le.trans hE⟩

theorem wL_ae (P : Prof c C) (U : HH) : ∀ᵐ x ∂μp, wL P U x = H1.f (HH.p1 U) x - P.F x * H1.f (HH.x U) x := by
  rw [wL_apply]; unfold wv
  filter_upwards [Lp.coeFn_sub (H1.toL2 (HH.p1 U)) (mulL P.F (H1.toL2 (HH.x U))),
    mulL_ae P.bddF (H1.toL2 (HH.x U)), H1.ae_eq (HH.p1 U), H1.ae_eq (HH.x U)] with x a1 a2 a3 a4
  rw [a1, Pi.sub_apply, a2, a3, a4]

/-- uniform facts on the fixed function `e₁` -/
theorem e1_facts (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 1 ≤ K ∧ ∀ P : Prof c C,
    (∀ x, 0 ≤ x → ‖H1.f (P.e 1) x‖ ≤ K * Real.exp (-x)) ∧ ‖H1.toL2 (P.e 1)‖ ≤ K ∧ |P.D 1| ≤ K ∧
      EB P 1 K := by
  obtain ⟨K1, hK1, h1⟩ := outer_bounds hc hC 1 one_pos
  obtain ⟨K2, hK2, h2⟩ := EB_of hc hC 1 one_pos
  refine ⟨max K1 K2, hK1.trans (le_max_left _ _), fun P => ?_⟩
  obtain ⟨e1, -, e3⟩ := h2 P 1 one_pos le_rfl
  rw [div_one] at e1 e3
  have e1' := EB.mono' e1 (le_max_right K1 K2)
  refine ⟨fun x hx => ?_, ?_, e3.trans (le_max_right _ _), e1'⟩
  · have := (h1 P 1 one_pos le_rfl).e_le x hx
    rw [P.f_e one_pos hx, Complex.norm_real, Real.norm_eq_abs]
    rw [div_one, one_mul] at this
    refine this.trans ?_
    gcongr; exact le_max_left _ _
  · have := e1'.L2_le; rwa [Real.sqrt_one, one_mul] at this

/-- `Q(ψ)` against `Q(χ)` -/
theorem Q_chi (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ) (U : HH), 0 < k → k ≤ 1 →
    |Qr P k (HH.p1 U) - Qr P k (chi P U)| ≤
      K * (‖HH.p0 U‖ * (√(Qr P k (chi P U)) + ‖iA P U‖) + ‖HH.p0 U‖ ^ 2) := by
  obtain ⟨K1, hK1, h1⟩ := e1_facts hc hC
  obtain ⟨J, hJ, iJ, lJ⟩ := exp_lin one_pos
  have hKp : 0 < Kp c C := by unfold Kp; positivity
  refine ⟨2 * (K1 * Kp c C * J) + (K1 + K1 ^ 2), by nlinarith [mul_pos (mul_pos (one_pos.trans_le hK1) hKp) hJ], fun P k U hk hk1 => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := h1 P
  set χ : H1 := (chi P U : H1) with hχ
  set p := HH.p0 U with hp
  set S := √(Qr P k (chi P U)) + ‖iA P U‖ with hS
  have hS0 : 0 ≤ S := add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hk2 : |k ^ 2 - 1 ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have hχ0 : H1.f χ 0 = 0 := (chi P U).2
  -- cross term
  have c1 : Qs P k χ (P.e 1) = ((k ^ 2 - 1 ^ 2 : ℝ) : ℂ) * ⟪H1.toL2 (P.e 1), H1.toL2 χ⟫ := by
    rw [Qs_change P 1 k, ← Qs_conj, Qs_e P one_pos, hχ0]; simp
  have c2 : ‖Qs P k χ (P.e 1)‖ ≤ K1 * Kp c C * J * S := by
    rw [c1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hk2).trans ?_
    rw [L2.inner_eq]
    have e : (∫ x in Ioi (0:ℝ), (H1.toL2 χ : ℝ → ℂ) x * conj ((H1.toL2 (P.e 1) : ℝ → ℂ) x)) =
        ∫ x in Ioi (0:ℝ), H1.f χ x * conj (H1.f (P.e 1) x) := by
      apply integral_congr_ae
      filter_upwards [H1.ae_eq (P.e 1), H1.ae_eq χ] with x a b; rw [a, b]
    rw [e]
    refine int_bound (g := fun x => K1 * Kp c C * S * ((1 + x) ^ 2 * Real.exp (-(1 * x)))) (fun x hx => ?_)
      (iJ.const_mul _) ?_
    · rw [norm_mul, RCLike.norm_conj, one_mul, mul_comm]
      calc _ ≤ (K1 * Real.exp (-x)) * (Kp c C * (1 + x) * S) :=
            mul_le_mul (a1 x hx.le) (chi_point' P k U hx.le) (norm_nonneg _) (by positivity)
        _ ≤ (K1 * Real.exp (-x)) * (Kp c C * (1 + x) ^ 2 * S) := by gcongr; nlinarith
        _ = _ := by ring
    · rw [integral_const_mul]
      calc _ ≤ K1 * Kp c C * S * J := by gcongr
        _ = _ := by ring
  have c3 : |Qr P k (P.e 1)| ≤ K1 + K1 ^ 2 := by
    have e1 : ((Qr P k (P.e 1) : ℝ) : ℂ) = ((-P.D 1 + (k ^ 2 - 1 ^ 2) * ‖H1.toL2 (P.e 1)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Qs_self, Qs_change P 1 k, Qs_e P one_pos, (P.outer one_pos).e0, inner_self_eq_norm_sq_to_K]
      push_cast; simp
    rw [Complex.ofReal_injective e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖H1.toL2 (P.e 1)‖)]
    have : |k ^ 2 - 1 ^ 2| * ‖H1.toL2 (P.e 1)‖ ^ 2 ≤ 1 * K1 ^ 2 := by gcongr
    linarith
  have e : Qr P k (HH.p1 U) = Qr P k χ + 2 * (conj p * Qs P k χ (P.e 1)).re + ‖p‖ ^ 2 * Qr P k (P.e 1) := by
    have e1 : ((Qr P k (HH.p1 U) : ℝ) : ℂ) = Qr P k χ + (conj p * Qs P k χ (P.e 1) + conj (conj p * Qs P k χ (P.e 1))) +
        ((‖p‖ ^ 2 : ℝ) : ℂ) * Qr P k (P.e 1) := by
      rw [← Qs_self, p1_chi P U, ← hχ, ← hp]
      simp only [Qs_add_left, Qs_add_right, Qs_smul_left, Qs_smul_right]
      rw [Qs_self, Qs_self, ← Qs_conj P k χ (P.e 1), map_mul, Complex.conj_conj]
      have : ((‖p‖ ^ 2 : ℝ) : ℂ) = conj p * p := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rw [this]; ring
    rw [Complex.add_conj] at e1
    exact_mod_cast e1
  rw [e]
  have c4 : |(conj p * Qs P k χ (P.e 1)).re| ≤ ‖p‖ * (K1 * Kp c C * J * S) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]; gcongr
  have hp0 := norm_nonneg p
  rw [show Qr P k χ + 2 * (conj p * Qs P k χ (P.e 1)).re + ‖p‖ ^ 2 * Qr P k (P.e 1) - Qr P k χ =
    2 * (conj p * Qs P k χ (P.e 1)).re + ‖p‖ ^ 2 * Qr P k (P.e 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖p‖)]
  have c5 : ‖p‖ ^ 2 * |Qr P k (P.e 1)| ≤ ‖p‖ ^ 2 * (K1 + K1 ^ 2) := by gcongr
  have t1 : 0 ≤ (K1 + K1 ^ 2) * (‖p‖ * S) := by positivity
  have t2 : 0 ≤ 2 * (K1 * Kp c C * J) * ‖p‖ ^ 2 := by positivity
  nlinarith

/-- `‖Vψ‖ ≤ K(|p| + √Q(χ) + |A|)` -/
theorem Vψ_V (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ) (U : HH), 0 < k → k ≤ 1 →
    ‖Vψ P U‖ ≤ K * (‖HH.p0 U‖ + √(Qr P k (chi P U)) + ‖iA P U‖) := by
  obtain ⟨K1, hK1, h1⟩ := e1_facts hc hC
  obtain ⟨J, hJ, iJ, lJ⟩ := exp_lin (a := 2 * c) (by positivity)
  have hKp : 0 < Kp c C := by unfold Kp; positivity
  have hC0 : 0 < C := by linarith
  set K2 := C * (K1 + Kp c C) with hK2
  refine ⟨1 + K2 * √J, by have := Real.sqrt_nonneg J; nlinarith [mul_nonneg (by positivity : 0 ≤ K2) this], fun P k U hk hk1 => ?_⟩
  obtain ⟨a1, -, -, -⟩ := h1 P
  set S := ‖HH.p0 U‖ + √(Qr P k (chi P U)) + ‖iA P U‖ with hS
  have hq := Real.sqrt_nonneg (Qr P k (chi P U))
  have hS0 : 0 ≤ S := by positivity
  have hb : ‖Vψ P U‖ ≤ K2 * √J * S := by
    refine L2_norm_le_of (G := fun x => (K2 * S) ^ 2 * ((1 + x) ^ 2 * Real.exp (-(2 * c * x)))) (by positivity) ?_
      (iJ.const_mul _) ?_
    · filter_upwards [mulL_ae P.bddV (H1.toL2 (HH.p1 U)), H1.ae_eq (HH.p1 U), ae_μp_pos] with x a b hx
      have hx0 : 0 ≤ x := le_of_lt hx
      have e : Vψ P U x = P.V x * H1.f (HH.p1 U) x := by rw [Vψ, a, b]
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have b1 : ‖H1.f (HH.p1 U) x‖ ≤ (K1 + Kp c C) * (1 + x) * S := by
        rw [p1_chi P U, H1.f_add, H1.f_smul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        have b2 := chi_point' P k U hx0
        have b3 := a1 x hx0
        have b4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have p0 := norm_nonneg (HH.p0 U); have pA := norm_nonneg (iA P U)
        calc _ ≤ Kp c C * (1 + x) * (√(Qr P k (chi P U)) + ‖iA P U‖) + ‖HH.p0 U‖ * (K1 * 1) := by gcongr; exact b3.trans (by gcongr)
          _ ≤ Kp c C * (1 + x) * S + S * (K1 * (1 + x)) := by
              gcongr <;> linarith
          _ = _ := by ring
      have b5 := P.V_dec x hx0
      calc (|P.V x| * ‖H1.f (HH.p1 U) x‖) ^ 2 ≤ (C * Real.exp (-(c * x)) * ((K1 + Kp c C) * (1 + x) * S)) ^ 2 := by gcongr
        _ = (K2 * S) ^ 2 * ((1 + x) ^ 2 * (Real.exp (-(c * x)) * Real.exp (-(c * x)))) := by rw [hK2]; ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    · rw [integral_const_mul]
      calc _ ≤ (K2 * S) ^ 2 * J := by gcongr
        _ = _ := by rw [mul_pow (K2 * √J), mul_pow K2 √J, Real.sq_sqrt hJ.le]; ring
  calc _ ≤ K2 * √J * S := hb
    _ ≤ (1 + K2 * √J) * S := by nlinarith

set_option maxHeartbeats 1600000 in
/-- (6.2): the bound of the flux at the neutral line -/
theorem p_bound (hc : 0 < c) (hC : 1 ≤ C) {l0 l1 M0 : ℝ} (hl0 : 0 < l0) (hM0 : 0 ≤ M0) : ∃ K d1, 1 ≤ K ∧ 0 < d1 ∧ d1 ≤ 1 ∧
    ∀ (P : Prof c C) (k δ l σ κ : ℝ) (m : ℝ → ℝ), VP P l0 l1 M0 d1 k δ l σ κ m → ∀ U : HH,
      ‖HH.p0 U‖ ^ 2 ≤ K * δ * (NV2 P k m κ U + δ * ‖iA P U‖ ^ 2) := by
  obtain ⟨K1, hK1, h1⟩ := e1_facts hc hC
  have hKp : 0 < Kp c C := by unfold Kp; positivity
  have hC0 : 0 < C := by linarith
  set d1 : ℝ := min (1 / (2 * K1)) (min (l0 / (4 * (M0 + 1))) ((1 / (4 * (M0 + 1))) ^ 2)) with hd1
  have hd0 : 0 < d1 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hd11 : d1 ≤ 1 := (min_le_left _ _).trans (by rw [div_le_one (by positivity)]; linarith)
  set K := 16 * (2 / l0 + C ^ 2 / (l0 * c) ^ 2 + 2 * Kp c C ^ 2) with hK
  refine ⟨max 1 K, d1, le_max_left _ _, hd0, hd11, fun P k δ l σ κ m h U => ?_⟩
  obtain ⟨a1, -, -, aE⟩ := h1 P
  have hb := P.b_pos
  have hl : 0 < l := hl0.trans_le h.hl
  have hδ := h.hδ
  have hδ1 : δ ≤ 1 := h.hδ1.trans hd11
  have hσ0 : 0 < σ := by rw [h.hσ]; positivity
  have hκ0 : 0 < κ := by rw [h.hκ]; positivity
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := NV_parts (P := P) (κ := κ) h.hk h.hm0 hκ0.le U
  set N2 := NV2 P k m κ U with hN2
  set A := ‖iA P U‖ with hA
  -- lower bound of the weight
  have hmσ : ∀ x, 0 < x → x ≤ δ → σ / 2 ≤ m x := by
    intro x hx hxδ
    have b1 := (abs_le.1 (h.hms x hx)).1
    have b2 : x ^ (3/4:ℝ) ≤ 1 / (4 * (M0 + 1)) := by
      have c1 : x ^ (3/4:ℝ) ≤ x ^ (1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hx (hxδ.trans hδ1) (by norm_num)
      refine c1.trans ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
      exact (hxδ.trans h.hδ1).trans ((min_le_right _ _).trans (min_le_right _ _))
    have b3 : M0 * (σ * x ^ (3/4:ℝ)) ≤ σ / 4 := by
      calc _ ≤ (M0 + 1) * (σ * (1 / (4 * (M0 + 1)))) := by gcongr; linarith
        _ = _ := by field_simp
    have b4 : M0 ≤ σ / 4 := by
      rw [h.hσ]
      have c1 : δ ^ 2 ≤ l0 / (4 * (M0 + 1)) := by
        have : δ ^ 2 ≤ δ := by nlinarith
        exact this.trans (h.hδ1.trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [le_div_iff₀ (by positivity)] at c1
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
      have := h.hl; nlinarith
    nlinarith
  -- pointwise on `(0,δ)`
  have hpt : ∀ᵐ x ∂μp, x ≤ δ → ‖HH.p0 U‖ ^ 2 ≤ 16 * (2 / σ * (m x * ‖wL P U x‖ ^ 2) + C ^ 2 * x ^ 3 * nk2 k (HH.x U) +
      (2 * Kp c C ^ 2) * (x * N2 + x ^ 2 * A ^ 2)) := by
    filter_upwards [wL_ae P U, ae_μp_pos] with x a hx hxδ
    have hx0 : 0 ≤ x := le_of_lt hx
    have e0 : wL P U x = H1.f (HH.p1 U) x - P.F x * H1.f (HH.x U) x := a
    have e1 : HH.p0 U * H1.f (P.e 1) x = wL P U x + P.F x * H1.f (HH.x U) x - H1.f (chi P U : H1) x := by
      rw [e0, p1_chi P U, H1.f_add, H1.f_smul]; ring
    have e2 : 1 / 2 ≤ ‖H1.f (P.e 1) x‖ := by
      have := aE.e_sub one_pos hx0
      rw [P.f_e one_pos hx0, Complex.norm_real, Real.norm_eq_abs]
      have c1 : K1 * x ≤ 1 / 2 := by
        calc _ ≤ K1 * (1 / (2 * K1)) := by gcongr; exact hxδ.trans (h.hδ1.trans (min_le_left _ _))
          _ = _ := by field_simp
      have := (abs_le.1 this).1
      exact le_trans (by linarith) (le_abs_self _)
    have f1 : ‖wL P U x‖ ^ 2 ≤ 2 / σ * (m x * ‖wL P U x‖ ^ 2) := by
      have := hmσ x hx hxδ
      have c2 : 1 ≤ 2 / σ * m x := by rw [div_mul_eq_mul_div, le_div_iff₀ hσ0]; linarith
      nlinarith [sq_nonneg ‖wL P U x‖]
    have f2 : ‖(P.F x : ℂ) * H1.f (HH.x U) x‖ ^ 2 ≤ C ^ 2 * x ^ 3 * nk2 k (HH.x U) := by
      have c1 := H10_le_sqrt k ⟨HH.x U, HH.x_mem U⟩ hx0
      have c2 := P.F_le_mul hx0
      have c3 := P.F_nonneg hx0
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg c3, ← nk_sq]
      calc _ ≤ ((C * x) * (√x * nk k (HH.x U))) ^ 2 := by gcongr
        _ = C ^ 2 * x ^ 2 * (√x ^ 2) * nk k (HH.x U) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hx0]; ring
    have f3 : ‖H1.f (chi P U : H1) x‖ ^ 2 ≤ 2 * Kp c C ^ 2 * (x * N2 + x ^ 2 * A ^ 2) := by
      have c1 := chi_point P k U hx0
      have c2 : min x 1 ≤ x := min_le_left _ _
      have c3 := Real.sqrt_nonneg (Qr P k (chi P U))
      calc _ ≤ (Kp c C * (√x * √(Qr P k (chi P U)) + x * A)) ^ 2 := by
            gcongr; exact c1.trans (by gcongr)
        _ ≤ Kp c C ^ 2 * (2 * (√x ^ 2 * √(Qr P k (chi P U)) ^ 2 + x ^ 2 * A ^ 2)) := by
            rw [mul_pow]; gcongr
            nlinarith [sq_nonneg (√x * √(Qr P k (chi P U)) - x * A)]
        _ = 2 * Kp c C ^ 2 * (x * Qr P k (chi P U) + x ^ 2 * A ^ 2) := by
            rw [Real.sq_sqrt hx0, Real.sq_sqrt n3]; ring
        _ ≤ _ := by gcongr
    have g1 : ‖HH.p0 U‖ * (1 / 2) ≤ ‖wL P U x‖ + ‖(P.F x : ℂ) * H1.f (HH.x U) x‖ + ‖H1.f (chi P U : H1) x‖ := by
      calc _ ≤ ‖HH.p0 U‖ * ‖H1.f (P.e 1) x‖ := by gcongr
        _ = ‖wL P U x + P.F x * H1.f (HH.x U) x - H1.f (chi P U : H1) x‖ := by rw [← norm_mul, e1]
        _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    have g2 := norm_nonneg (HH.p0 U)
    set a1 := ‖wL P U x‖
    set a2 := ‖(P.F x : ℂ) * H1.f (HH.x U) x‖
    set a3 := ‖H1.f (chi P U : H1) x‖
    have g3 : ‖HH.p0 U‖ ^ 2 ≤ 4 * (a1 + a2 + a3) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) g1 2; linarith [this, mul_pow ‖HH.p0 U‖ (1/2) 2]
    have g4 : (a1 + a2 + a3) ^ 2 ≤ 3 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
      nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
    nlinarith
  -- integrate over `(0,δ)`
  have i1 := wq_int h.hm (wL P U)
  set K3 : ℝ := 16 * (C ^ 2 * δ ^ 3 * nk2 k (HH.x U) + 2 * Kp c C ^ 2 * (δ * N2 + δ ^ 2 * A ^ 2)) with hK3
  have hN20 : 0 ≤ N2 := n1 ▸ sq_nonneg _
  have hn2 := nk2_nonneg k (HH.x U)
  have hint : ∫ x in Ioc (0:ℝ) δ, ‖HH.p0 U‖ ^ 2 ≤ ∫ x in Ioc (0:ℝ) δ, (32 / σ * (m x * ‖wL P U x‖ ^ 2) + K3) := by
    refine integral_mono_ae (integrableOn_const (by simp)) (((i1.mono_measure (Measure.restrict_mono Ioc_sub le_rfl)).const_mul _).add (integrableOn_const (by simp))) ?_
    have h5 := ae_mono (Measure.restrict_mono (Ioc_sub (x := δ)) le_rfl) hpt
    filter_upwards [h5, ae_restrict_mem measurableSet_Ioc] with x hx hxm
    refine (hx hxm.2).trans ?_
    have hx0 : 0 ≤ x := hxm.1.le
    have hxd := hxm.2
    have c1 : C ^ 2 * x ^ 3 * nk2 k (HH.x U) ≤ C ^ 2 * δ ^ 3 * nk2 k (HH.x U) := by gcongr
    have c2 : 2 * Kp c C ^ 2 * (x * N2 + x ^ 2 * A ^ 2) ≤ 2 * Kp c C ^ 2 * (δ * N2 + δ ^ 2 * A ^ 2) := by gcongr
    have c3 : 16 * (2 / σ * (m x * ‖wL P U x‖ ^ 2)) = 32 / σ * (m x * ‖wL P U x‖ ^ 2) := by ring
    simp only [hK3]; linarith
  rw [integral_add ((i1.mono_measure (Measure.restrict_mono Ioc_sub le_rfl)).const_mul _) (integrableOn_const (by simp)),
    integral_const_mul] at hint
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter, Real.volume_real_Ioc_of_le hδ.le,
    sub_zero, smul_eq_mul] at hint
  have i2 : ∫ x in Ioc (0:ℝ) δ, m x * ‖wL P U x‖ ^ 2 ≤ N2 := by
    refine le_trans ?_ n5
    exact setIntegral_mono_set i1 (ae_μp fun x hx => mul_nonneg (h.hm0 x hx) (sq_nonneg _)) (sub_ae Ioc_sub)
  have hκn : nk2 k (HH.x U) ≤ N2 / (l0 * c * δ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ n6
    rw [h.hκ, mul_comm]
    have := h.hl; have := P.b_ge
    gcongr
  have fin : δ * ‖HH.p0 U‖ ^ 2 ≤ δ * (K * δ * (N2 + δ * A ^ 2)) := by
    refine hint.trans ?_
    have d1' : 32 / σ * ∫ x in Ioc (0:ℝ) δ, m x * ‖wL P U x‖ ^ 2 ≤ 32 / l0 * δ ^ 2 * N2 := by
      calc _ ≤ 32 / σ * N2 := by gcongr
        _ = 32 / l * δ ^ 2 * N2 := by rw [h.hσ]; field_simp
        _ ≤ _ := by gcongr; exact h.hl
    have d2 : C ^ 2 * δ ^ 3 * nk2 k (HH.x U) ≤ C ^ 2 / (l0 * c) ^ 2 * δ * N2 := by
      calc _ ≤ C ^ 2 * δ ^ 3 * (N2 / (l0 * c * δ) ^ 2) := by gcongr
        _ = _ := by field_simp
    have d3 : δ * K3 ≤ 16 * (C ^ 2 / (l0 * c) ^ 2 * δ ^ 2 * N2 + 2 * Kp c C ^ 2 * (δ ^ 2 * N2 + δ ^ 3 * A ^ 2)) := by
      rw [hK3]
      have := mul_le_mul_of_nonneg_left d2 hδ.le
      nlinarith
    have d4 : 0 ≤ (2 / l0 + C ^ 2 / (l0 * c) ^ 2) * (δ ^ 3 * A ^ 2) := by positivity
    have d5 : δ * (K * δ * (N2 + δ * A ^ 2)) = 16 * ((2 / l0 + C ^ 2 / (l0 * c) ^ 2 + 2 * Kp c C ^ 2) * (δ ^ 2 * N2) +
        (2 / l0 + C ^ 2 / (l0 * c) ^ 2) * (δ ^ 3 * A ^ 2) + 2 * Kp c C ^ 2 * (δ ^ 3 * A ^ 2)) := by rw [hK]; ring
    have d6 : 32 / l0 * δ ^ 2 * N2 = 16 * (2 / l0 * (δ ^ 2 * N2)) := by ring
    rw [d5]; nlinarith
  have := le_of_mul_le_mul_left fin hδ
  refine this.trans ?_
  gcongr; exact le_max_right _ _

end

end Tearing
