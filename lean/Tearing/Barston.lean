import Tearing.Hardy
import Tearing.Space

/-! # Barston's criterion (Proposition 2.4) -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `∫ m |w|²` -/
def wq (m : ℝ → ℝ) (w : L2) : ℝ := ∫ x in Ioi (0:ℝ), m x * ‖w x‖ ^ 2

theorem wq_int {m : ℝ → ℝ} (hm : BddM m) (w : L2) : Integrable (fun x => m x * ‖w x‖ ^ 2) μp := by
  obtain ⟨M, hM⟩ := hm.bdd
  exact (L2.memLp w).norm.integrable_sq.bdd_mul (c := M) hm.meas
    ((ae_μp_pos).mono fun x hx => hM x hx)

theorem inner_mulL_self {m : ℝ → ℝ} (hm : BddM m) (w : L2) : ⟪w, mulL m w⟫ = (wq m w : ℂ) := by
  rw [L2.inner_eq, wq, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [mulL_ae hm w] with x a
  rw [a, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

theorem wq_nonneg {m : ℝ → ℝ} (h : ∀ x > 0, 0 ≤ m x) (w : L2) : 0 ≤ wq m w :=
  setIntegral_nonneg measurableSet_Ioi fun x hx => mul_nonneg (h x hx) (sq_nonneg _)

theorem wq_eq_zero {m : ℝ → ℝ} (hm : BddM m) (h : ∀ x > 0, 0 < m x) {w : L2} (h0 : wq m w = 0) :
    w = 0 := by
  rw [wq, integral_eq_zero_iff_of_nonneg_ae _ (wq_int hm w)] at h0
  · apply Lp.ext
    filter_upwards [h0, ae_μp_pos, Lp.coeFn_zero ℂ 2 μp] with x a b d
    rw [d]
    rcases mul_eq_zero.1 a with e | e
    · exact absurd e (h x b).ne'
    · simpa using e
  · filter_upwards [ae_μp_pos] with x hx
    exact mul_nonneg (h x hx).le (sq_nonneg _)

variable {c C : ℝ} (P : Prof c C)

/-- evaluation of the flux at the neutral line -/
def HH.p0 : HH →L[ℂ] ℂ := (H1.ev 0).comp HH.p1
theorem HH.p0_apply (U : HH) : HH.p0 U = H1.f (HH.p1 U) 0 := rfl

/-- `Q(ψ) + ∫ (s r/η + V)|w|² + s²/k² ‖ξ‖_k²`, the energy (2.6). -/
def EE (k η s : ℝ) (U : HH) : ℝ :=
  Qr P k (HH.p1 U) + s / η * wq P.r (wL P U) + wq P.V (wL P U) + s ^ 2 / k ^ 2 * nk2 k (HH.x U)

theorem PtOp_self (k η : ℝ) (z : ℂ) (U : HH) : ⟪U, PtOp P k η z U⟫ =
    Qr P k (HH.p1 U) + z / η * wq P.r (wL P U) + wq P.V (wL P U) + z ^ 2 / k ^ 2 * nk2 k (HH.x U) := by
  rw [inner_PtOp, Pt, Qs_self, ipk_self, inner_add_right, inner_smul_right, ← wL_apply,
    inner_mulL_self P.bddr, inner_mulL_self P.bddV]
  ring

theorem PtOp_self_real (k η s : ℝ) (U : HH) : ⟪U, PtOp P k η s U⟫ = (EE P k η s U : ℂ) := by
  rw [PtOp_self, EE]; push_cast; ring

theorem PtOp_symm (k η s : ℝ) (U W : HH) : ⟪U, PtOp P k η s W⟫ = conj ⟪W, PtOp P k η s U⟫ := by
  rw [inner_PtOp, inner_PtOp, Pt, Pt]
  simp only [map_add, map_mul, map_div₀, map_pow, Complex.conj_ofReal, Qs_conj, ipk_conj,
    inner_add_right, inner_smul_right, inner_conj_symm]
  rw [mulL_symm P.bddr, mulL_symm P.bddV]

/-- both damping terms vanish only for `U = 0` -/
theorem damping_pos (hP : P.Mono) {k : ℝ} (hk : 0 < k) {U : HH} (hU : U ≠ 0) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : 0 < a * wq P.r (wL P U) + b * nk2 k (HH.x U) := by
  have hr : ∀ x > 0, 0 < P.r x := fun x hx => div_pos (hP.F1_pos x hx.le) P.b_pos
  have h1 := wq_nonneg (fun x hx => (hr x hx).le) (wL P U)
  have h2 := nk2_nonneg k (HH.x U)
  by_contra hcon
  push Not at hcon
  have p1 := mul_nonneg ha.le h1
  have p2 := mul_nonneg hb.le h2
  have e1 : wq P.r (wL P U) = 0 := by
    have : a * wq P.r (wL P U) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left ha.ne'
  have e2 : nk2 k (HH.x U) = 0 := by
    have : b * nk2 k (HH.x U) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hb.ne'
  have e3 : HH.x U = 0 := by
    have h3 := nk2_ge (k := k) (HH.x U)
    rw [e2] at h3
    have : 0 < min 1 (k ^ 2) := lt_min one_pos (by positivity)
    have h4 : ‖HH.x U‖ ^ 2 ≤ 0 := by
      by_contra h5; push Not at h5; have := mul_pos this h5; linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 (sq_nonneg _)))
  have e4 := wq_eq_zero P.bddr hr e1
  apply hU
  apply HH.ext' _ (by rw [e3, map_zero])
  rw [map_zero]
  apply H1.toL2_injective
  rw [wL_apply, wv, e3] at e4
  simpa using e4

/-- coercivity on `{ψ(0) = 0}` -/
theorem EE_coercive (hP : P.Mono) {k η s : ℝ} (hk : 0 < k) (hη : 0 < η) (hs : 0 < s) (U : HH)
    (hU : HH.p0 U = 0) :
    min (k ^ 2 / (k ^ 2 + C)) (s ^ 2 / k ^ 2) * min 1 (k ^ 2) * ‖U‖ ^ 2 ≤ EE P k η s U := by
  have hr : ∀ x > 0, 0 ≤ P.r x := fun x hx => (div_pos (hP.F1_pos x hx.le) P.b_pos).le
  have hC := P.C_pos
  have h1 := Qr_coercive P hk ⟨HH.p1 U, hU⟩
  have h2 := mul_nonneg (div_pos hs hη).le (wq_nonneg hr (wL P U))
  have h3 := wq_nonneg (fun x (hx : x > 0) => hP.V_nonneg x hx.le) (wL P U)
  have h4 := nk2_ge (k := k) (HH.p1 U)
  have h5 := nk2_ge (k := k) (HH.x U)
  set m := min (k ^ 2 / (k ^ 2 + C)) (s ^ 2 / k ^ 2)
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  have h6 : m * nk2 k (HH.p1 U) ≤ Qr P k (HH.p1 U) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (nk2_nonneg _ _)).trans h1
  have h7 : m * nk2 k (HH.x U) ≤ s ^ 2 / k ^ 2 * nk2 k (HH.x U) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (nk2_nonneg _ _)
  have h8 := mul_le_mul_of_nonneg_left h4 hm.le
  have h9 := mul_le_mul_of_nonneg_left h5 hm.le
  rw [HH.norm_sq, EE]
  nlinarith

/-- the minimiser of `E_s` on `ψ(0) = 1` -/
theorem exists_min (hP : P.Mono) {k η s : ℝ} (hk : 0 < k) (hη : 0 < η) (hs : 0 < s) :
    ∃ Us : HH, HH.p0 Us = 1 ∧ (∀ W, HH.p0 W = 0 → ⟪W, PtOp P k η s Us⟫ = 0) ∧
      (∀ U, ‖HH.p0 U‖ ^ 2 * EE P k η s Us ≤ EE P k η s U) ∧
      ∀ U, (∀ W, HH.p0 W = 0 → ⟪W, PtOp P k η s U⟫ = 0) → U = HH.p0 U • Us := by
  have hC := P.C_pos
  set d := min (k ^ 2 / (k ^ 2 + C)) (s ^ 2 / k ^ 2) * min 1 (k ^ 2) with hd
  have hd0 : 0 < d := mul_pos (lt_min (by positivity) (by positivity)) (lt_min one_pos (by positivity))
  have coer : ∀ u, HH.p0 u = 0 → d * ‖u‖ ^ 2 ≤ (⟪u, PtOp P k η s u⟫).re := fun u hu => by
    rw [PtOp_self_real, Complex.ofReal_re]; exact EE_coercive P hP hk hη hs u hu
  have ha : HH.p0 (HH.mk (P.e k) 0) = 1 := (P.outer hk).e0
  obtain ⟨D, h1, h2, -⟩ := constrained_solution (PtOp P k η s) HH.p0 (fun u => ‖u‖)
    (fun u => norm_nonneg u) one_pos (fun u => by rw [one_mul]) hd0
    (fun u hu => (coer u hu).trans (Complex.re_le_norm _)) (Ua := HH.mk (P.e k) 0)
  have h3 : HH.p0 (HH.mk (P.e k) 0 + D) = 1 := by rw [map_add, ha, h1, add_zero]
  refine ⟨HH.mk (P.e k) 0 + D, h3, h2, fun U => ?_, fun U hU => ?_⟩
  · have := form_lower_bound (PtOp P k η s) (PtOp_symm P k η s) HH.p0 (fun u => ‖u‖)
      (fun u => norm_nonneg u) hd0 coer (Ua := HH.mk (P.e k) 0 + D) (r := 0)
      (fun W hW => by rw [h2 W hW]; simp) (fun a u => norm_smul _ _) h3 U
    rw [PtOp_self_real, PtOp_self_real, Complex.ofReal_re, Complex.ofReal_re] at this
    have h5 : 0 ≤ d / 2 * ‖U - HH.p0 U • (HH.mk (P.e k) 0 + D)‖ ^ 2 := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, sub_zero] at this
    linarith
  · set Us := HH.mk (P.e k) 0 + D
    set W := U - HH.p0 U • Us with hW
    have h4 : HH.p0 W = 0 := by rw [hW, map_sub, map_smul, h3]; simp
    have h5 : ⟪W, PtOp P k η s W⟫ = 0 := by
      nth_rewrite 2 [hW]
      rw [map_sub, map_smul, inner_sub_right, inner_smul_right, hU W h4, h2 W h4]; simp
    have h6 := coer W h4
    rw [h5, Complex.zero_re] at h6
    have h7 : ‖W‖ ^ 2 ≤ 0 := by
      by_contra h8; push Not at h8; have := mul_pos hd0 h8; linarith
    have : W = 0 := norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h7 (sq_nonneg _)))
    exact sub_eq_zero.1 this

/-- `𝔪(s) = min_{ψ(0)=1} E_s` -/
def mt (k η s : ℝ) : ℝ := sInf (EE P k η s '' {U | HH.p0 U = 1})

theorem mt_isLeast (hP : P.Mono) {k η s : ℝ} (hk : 0 < k) (hη : 0 < η) (hs : 0 < s) :
    IsLeast (EE P k η s '' {U | HH.p0 U = 1}) (mt P k η s) := by
  obtain ⟨Us, h1, -, h3, -⟩ := exists_min P hP hk hη hs
  have : IsLeast (EE P k η s '' {U | HH.p0 U = 1}) (EE P k η s Us) := by
    refine ⟨⟨Us, h1, rfl⟩, ?_⟩
    rintro _ ⟨U, hU, rfl⟩
    have := h3 U
    rw [show HH.p0 U = 1 from hU] at this; simpa using this
  rw [mt, this.csInf_eq]; exact this

theorem p0_ne {U : HH} (h : HH.p0 U = 1) : U ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h

theorem mt_strictMono (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    StrictMonoOn (mt P k η) (Ioi 0) := by
  intro s hs s' hs' h
  obtain ⟨⟨U, hU, e⟩, -⟩ := mt_isLeast P hP hk hη hs'
  refine lt_of_le_of_lt ((mt_isLeast P hP hk hη hs).2 ⟨U, hU, rfl⟩) ?_
  rw [← e]
  have hs0 : 0 < s := hs
  have := damping_pos P hP hk (p0_ne hU) (a := (s' - s) / η) (b := (s' ^ 2 - s ^ 2) / k ^ 2)
    (div_pos (sub_pos.2 h) hη) (div_pos (by nlinarith) (by positivity))
  have e2 : EE P k η s' U - EE P k η s U = (s' - s) / η * wq P.r (wL P U) +
      (s' ^ 2 - s ^ 2) / k ^ 2 * nk2 k (HH.x U) := by unfold EE; ring
  linarith

theorem Qr_ge_D {k : ℝ} (hk : 0 < k) (ψ : H1) (h : H1.f ψ 0 = 1) : -P.D k ≤ Qr P k ψ := by
  have h1 := Q_split P hk ψ
  have h2 : ψ - H1.f ψ 0 • P.e k ∈ H10 := by
    rw [mem_H10, H1.f_sub, H1.f_smul, (P.outer hk).e0]; ring
  have h3 := Qr_ge P k ⟨_, h2⟩
  have h4 : 0 ≤ k ^ 2 * ‖H1.toL2 (ψ - H1.f ψ 0 • P.e k)‖ ^ 2 := by positivity
  rw [h1, show ‖H1.f ψ 0‖ = 1 by rw [h, norm_one]]
  have h5 := h4.trans h3
  simp only at h5
  linarith

theorem mt_scale (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {s s' : ℝ} (hs : 0 < s) (h : s ≤ s') :
    0 ≤ mt P k η s + P.D k ∧ mt P k η s' + P.D k ≤ (s' / s) ^ 2 * (mt P k η s + P.D k) := by
  obtain ⟨⟨U, hU, e⟩, -⟩ := mt_isLeast P hP hk hη hs
  have hU' : H1.f (HH.p1 U) 0 = 1 := hU
  have h1 := (mt_isLeast P hP hk hη (hs.trans_le h)).2 ⟨U, hU, rfl⟩
  have h2 := Qr_ge_D P hk _ hU'
  have hr : ∀ x > 0, 0 ≤ P.r x := fun x hx => (div_pos (hP.F1_pos x hx.le) P.b_pos).le
  have h3 := wq_nonneg hr (wL P U)
  have h4 := wq_nonneg (fun x (hx : x > 0) => hP.V_nonneg x hx.le) (wL P U)
  have h5 := nk2_nonneg k (HH.x U)
  have hq : 1 ≤ s' / s := (one_le_div hs).2 h
  have hq2 : 1 ≤ (s' / s) ^ 2 := one_le_pow₀ hq
  have hq3 : s' / s ≤ (s' / s) ^ 2 := by nlinarith
  have hsη : 0 < s / η := div_pos hs hη
  have a1 : s' / η * wq P.r (wL P U) ≤ (s' / s) ^ 2 * (s / η * wq P.r (wL P U)) := by
    have : s' / η * wq P.r (wL P U) = s' / s * (s / η * wq P.r (wL P U)) := by field_simp
    rw [this]; gcongr
  have a2 : s' ^ 2 / k ^ 2 * nk2 k (HH.x U) = (s' / s) ^ 2 * (s ^ 2 / k ^ 2 * nk2 k (HH.x U)) := by
    field_simp
  have b0 : 0 ≤ s / η * wq P.r (wL P U) := by positivity
  have b1 : 0 ≤ s ^ 2 / k ^ 2 * nk2 k (HH.x U) := by positivity
  rw [← e]
  refine ⟨by unfold EE; linarith, ?_⟩
  refine (add_le_add_left h1 _).trans ?_
  unfold EE
  rw [a2]
  nlinarith

theorem mt_continuous (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    ContinuousOn (mt P k η) (Ioi 0) := by
  intro s hs
  have hs0 : 0 < s := hs
  apply ContinuousAt.continuousWithinAt
  set g := fun t => mt P k η t + P.D k with hg
  suffices h : ContinuousAt g s by
    have : mt P k η = fun t => g t - P.D k := by funext t; simp [hg]
    rw [this]; exact h.sub continuousAt_const
  -- squeeze between multiples of `g s`
  have l1 : Tendsto (fun t : ℝ => max ((t / s) ^ 2) 1 * g s) (𝓝 s) (𝓝 (g s)) := by
    have : ContinuousAt (fun t : ℝ => max ((t / s) ^ 2) 1 * g s) s := by fun_prop
    have h := this.tendsto
    simpa [div_self hs0.ne'] using h
  have l2 : Tendsto (fun t : ℝ => min ((t / s) ^ 2) 1 * g s) (𝓝 s) (𝓝 (g s)) := by
    have : ContinuousAt (fun t : ℝ => min ((t / s) ^ 2) 1 * g s) s := by fun_prop
    have h := this.tendsto
    simpa [div_self hs0.ne'] using h
  have hgs : 0 ≤ g s := (mt_scale P hP hk hη hs0 le_rfl).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l2 l1 ?_ ?_
  · filter_upwards [lt_mem_nhds hs0] with t ht
    rcases le_total t s with h | h
    · have h1 := (mt_scale P hP hk hη ht h).2
      have h2 : (t / s) ^ 2 * g s ≤ g t := by
        have e : (t / s) ^ 2 * ((s / t) ^ 2 * g t) = g t := by field_simp
        rw [← e]; gcongr
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hgs).trans h2
    · have h1 := (mt_strictMono P hP hk hη).monotoneOn hs (hs0.trans_le h) h
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hgs).trans ?_
      simp only [hg]; linarith
  · filter_upwards [lt_mem_nhds hs0] with t ht
    rcases le_total t s with h | h
    · have h1 := (mt_strictMono P hP hk hη).monotoneOn ht hs h
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hgs)
      simp only [hg]; linarith
    · exact (mt_scale P hP hk hη hs0 h).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hgs)

theorem mt_pos_of_D (hP : P.Mono) {k η s : ℝ} (hk : 0 < k) (hη : 0 < η) (hs : 0 < s) (hD : P.D k ≤ 0) :
    0 < mt P k η s := by
  obtain ⟨⟨U, hU, e⟩, -⟩ := mt_isLeast P hP hk hη hs
  have h1 := Qr_ge_D P hk _ (show H1.f (HH.p1 U) 0 = 1 from hU)
  have h2 := damping_pos P hP hk (p0_ne hU) (a := s / η) (b := s ^ 2 / k ^ 2) (by positivity) (by positivity)
  have h3 := wq_nonneg (fun x (hx : x > 0) => hP.V_nonneg x hx.le) (wL P U)
  rw [← e]; unfold EE; linarith

/-- the slip cannot be small near the neutral line -/
theorem wq_lower {m : ℝ → ℝ} (hm : BddM m) (hm0 : ∀ x > 0, 0 ≤ m x) {m0 X A B : ℝ} (hX : 0 < X) (hX1 : X ≤ 1)
    (hmX : ∀ x ∈ Ioc 0 X, m0 ≤ m x) (h0 : 0 ≤ m0) (U : HH) (hA : ‖H1.d (HH.p1 U)‖ ≤ A)
    (hB : ‖H1.d (HH.x U)‖ ≤ B) (h1 : A * √X ≤ ‖HH.p0 U‖ / 4) (h2 : C * B * (X * √X) ≤ ‖HH.p0 U‖ / 4) :
    m0 * (‖HH.p0 U‖ / 2) ^ 2 * X ≤ wq m (wL P U) := by
  have hC := P.C_pos
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have key : ∀ᵐ x ∂μp, x ∈ Ioc 0 X → ‖HH.p0 U‖ / 2 ≤ ‖wL P U x‖ := by
    rw [wL_apply]; unfold wv
    filter_upwards [Lp.coeFn_sub (H1.toL2 (HH.p1 U)) (mulL P.F (H1.toL2 (HH.x U))),
      mulL_ae P.bddF (H1.toL2 (HH.x U)), H1.ae_eq (HH.p1 U), H1.ae_eq (HH.x U)] with x a1 a2 a3 a4 hx
    rw [a1, Pi.sub_apply, a2, a3, a4]
    have hsx : √x ≤ √X := Real.sqrt_le_sqrt hx.2
    have b1 : ‖H1.f (HH.p1 U) x - H1.f (HH.p1 U) 0‖ ≤ ‖HH.p0 U‖ / 4 := by
      refine (H1.f_sub_zero_le (HH.p1 U) hx.1.le).trans ?_
      calc √x * ‖H1.d (HH.p1 U)‖ ≤ √X * A := by gcongr
        _ ≤ _ := by linarith
    have b2 : ‖(P.F x : ℂ) * H1.f (HH.x U) x‖ ≤ ‖HH.p0 U‖ / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.F_nonneg hx.1.le)]
      have b3 : ‖H1.f (HH.x U) x‖ ≤ √x * ‖H1.d (HH.x U)‖ := by
        have := H1.f_sub_zero_le (HH.x U) hx.1.le
        rwa [show H1.f (HH.x U) 0 = 0 from HH.x_mem U, sub_zero] at this
      calc _ ≤ C * X * (√X * B) := by
            refine mul_le_mul ((P.F_le_mul hx.1.le).trans (by gcongr; exact hx.2))
              (b3.trans (by gcongr)) (norm_nonneg _) (by positivity)
        _ ≤ _ := by linarith
    have b4 := norm_sub_norm_le (H1.f (HH.p1 U) 0) (H1.f (HH.p1 U) x - P.F x * H1.f (HH.x U) x)
    have b5 : ‖H1.f (HH.p1 U) 0 - (H1.f (HH.p1 U) x - P.F x * H1.f (HH.x U) x)‖ ≤
        ‖HH.p0 U‖ / 4 + ‖HH.p0 U‖ / 4 := by
      have : H1.f (HH.p1 U) 0 - (H1.f (HH.p1 U) x - P.F x * H1.f (HH.x U) x) =
        -(H1.f (HH.p1 U) x - H1.f (HH.p1 U) 0) + P.F x * H1.f (HH.x U) x := by ring
      rw [this]
      exact (norm_add_le _ _).trans (add_le_add (by rwa [norm_neg]) b2)
    rw [HH.p0_apply] at *
    linarith
  have hsub : Ioc 0 X ⊆ Ioi (0:ℝ) := fun x hx => hx.1
  have i1 : IntegrableOn (fun x => m x * ‖wL P U x‖ ^ 2) (Ioi 0) := wq_int hm (wL P U)
  calc _ = ∫ _ in Ioc 0 X, m0 * (‖HH.p0 U‖ / 2) ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hX.le, smul_eq_mul]; ring
    _ ≤ ∫ x in Ioc 0 X, m x * ‖wL P U x‖ ^ 2 := by
        apply setIntegral_mono_on_ae (integrableOn_const (by simp)) (i1.mono_set hsub) measurableSet_Ioc
        have := ae_imp_of_ae_restrict key
        filter_upwards [this] with x hx hx2
        have := hx (hsub hx2) hx2
        have hm1 := hm0 x hx2.1
        gcongr
        exact hmX x hx2
    _ ≤ _ := setIntegral_mono_set i1 ((ae_μp_pos).mono fun x hx => mul_nonneg (hm0 x hx) (sq_nonneg _))
        (sub_ae hsub)

end

end Tearing
