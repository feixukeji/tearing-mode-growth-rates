import Tearing.SupA

/-! # Proposition 5.1: the minimum is approached by pairs with `Φ - AX` and `v - A` of compact support -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace Tearing

noncomputable section

variable {l : ℝ}

theorem tail_one (K : ℝ) {R : ℝ} (hR : 0 < R) : IntegrableOn ((Ici R).indicator fun X : ℝ => (K / X) ^ 2) (Ioi 0) ∧
    ∫ X in Ioi (0:ℝ), (Ici R).indicator (fun X : ℝ => (K / X) ^ 2) X = K ^ 2 / R := by
  have e : ∀ X ∈ Ioi R, (K / X) ^ 2 = K ^ 2 * X ^ (-2:ℝ) := fun X hX => by
    have hX0 : 0 < X := hR.trans hX
    rw [Real.rpow_neg hX0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; field_simp
  have i1 : IntegrableOn (fun X : ℝ => (K / X) ^ 2) (Ioi R) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hR).const_mul (K ^ 2)) (fun X hX => (e X hX).symm) measurableSet_Ioi
  have i2 : IntegrableOn (fun X : ℝ => (K / X) ^ 2) (Ici R) := (integrableOn_Ici_iff_integrableOn_Ioi).2 i1
  have hs : Ici R ⊆ Ioi (0:ℝ) := fun X hX => hR.trans_le hX
  constructor
  · exact ((integrable_indicator_iff measurableSet_Ici).2 i2).integrableOn
  · rw [setIntegral_indicator measurableSet_Ici, inter_eq_self_of_subset_right hs, integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hR]
    rw [show (-2:ℝ) + 1 = -((1:ℕ):ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
    push_cast; field_simp

/-- a continuous function bounded by `K/X` on `[R,∞)` and zero on `[0,R)` -/
theorem tail_mem {f : ℝ → ℝ} (hf : Continuous f) {K R : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (h1 : ∀ X, 0 < X → X < R → f X = 0) (h2 : ∀ X, R ≤ X → |f X| ≤ K / X) :
    MemLp (fun X => (f X : ℂ)) 2 μp ∧ ∫ X in Ioi (0:ℝ), f X ^ 2 ≤ K ^ 2 / R := by
  obtain ⟨i1, j1⟩ := tail_one K hR
  have d : ∀ X : ℝ, 0 < X → f X ^ 2 ≤ (Ici R).indicator (fun X : ℝ => (K / X) ^ 2) X := fun X hX => by
    by_cases h : X ∈ Ici R
    · rw [indicator_of_mem h, ← sq_abs]; gcongr; exact h2 X h
    · rw [indicator_of_notMem h, h1 X hX (by simpa using h)]; norm_num
  constructor
  · refine (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.comp hf).aestronglyMeasurable).2 ?_
    refine Integrable.mono' i1 ((Complex.continuous_ofReal.comp hf).norm.pow 2).aestronglyMeasurable (ae_μp fun X hX => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖((f X : ℝ) : ℂ)‖ ^ 2 ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact d X hX
  · rw [← j1]
    exact integral_mono_of_nonneg (Eventually.of_forall fun X => sq_nonneg _) i1 (ae_μp d)

set_option maxHeartbeats 1600000 in
/-- **Proposition 5.1**, complete statement: the minimum is `-H(λ)|A|²`; it is approached by pairs for which `Φ - AX` and
`v - A` vanish for large `X`; `H` is strictly decreasing, `H(0+) = +∞`, `H(1) = 0`. -/
theorem Prop51 (hl : 0 < l) (A : ℂ) : IsLeast (range (Jin l A)) (-(Hd l * ‖A‖ ^ 2)) ∧
    (∀ ε > 0, ∃ U : InPair A, (∃ X0, ∀ X ≥ X0, U.Φ X = A * X ∧ U.v X = A) ∧ Jin l A U ≤ -(Hd l * ‖A‖ ^ 2) + ε) ∧
    StrictAntiOn Hd (Ioi 0) ∧ Tendsto Hd (𝓝[>] 0) atTop ∧ Hd 1 = 0 := by
  refine ⟨Jin_isLeast hl A, fun ε hε => ?_, Hd_strictAnti, Hd_tendsto, Hd_one⟩
  obtain ⟨K, hK, hB⟩ := inner_bounds hl le_rfl
  have hB := hB l le_rfl le_rfl
  have hK0 : 0 < K := by linarith
  obtain ⟨m1, m2, m3⟩ := hB.mem hl
  obtain ⟨M, hM, hM'⟩ := sT'_bdd
  set Kh := K + |Hd l| with hKh
  have hKh0 : 0 < Kh := by positivity
  set K1 := 2 * M * Kh + K with hK1
  have hK10 : 0 < K1 := by positivity
  set K2 := 2 * M * K + K with hK2
  have hK20 : 0 < K2 := by positivity
  obtain ⟨S, hS⟩ : ∃ S, S = ‖A‖ ^ 2 * (K1 ^ 2 + l * K ^ 2 + l ^ 2 * K2 ^ 2) := ⟨_, rfl⟩
  set R := max 1 (S / ε) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hRε : S ≤ ε * R := by have := le_max_right 1 (S / ε); rw [← hR, div_le_iff₀ hε] at this; linarith
  -- bounds
  have bX : ∀ X, R ≤ X → 0 < X ∧ 1 ≤ X := fun X hX => ⟨by linarith, by linarith⟩
  have dv : ∀ X, R ≤ X → ∀ y, (1 + X) * y ≤ K → 0 ≤ y → y ≤ K / X := fun X hX y h h0 => by
    obtain ⟨a, b⟩ := bX X hX
    rw [le_div_iff₀ a]; nlinarith
  have b1 : ∀ X, R ≤ X → |hi' l X| ≤ K / X := fun X hX => by
    refine dv X hX _ ?_ (abs_nonneg _)
    obtain ⟨a, b⟩ := bX X hX
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)) (hB.h_le X a.le)
  have b2 : ∀ X, R ≤ X → |V1 l X| ≤ K / X := fun X hX => by
    refine dv X hX _ ?_ (abs_nonneg _)
    obtain ⟨a, b⟩ := bX X hX
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)) (hB.V1_le X a.le)
  have b3 : ∀ X, R ≤ X → |wi l X| ≤ K / X := fun X hX => by
    refine dv X hX _ ?_ (abs_nonneg _)
    obtain ⟨a, b⟩ := bX X hX
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (X ^ 2)]) (abs_nonneg _)) (hB.w_le X a.le)
  have b4 : ∀ X, R ≤ X → |gi l X + Hd l| ≤ Kh := fun X hX => by
    obtain ⟨a, b⟩ := bX X hX
    refine (abs_add_le _ _).trans ?_
    have := hB.g_le X a.le
    have : |gi l X| ≤ K := le_trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith)) this
    linarith
  have b5 : ∀ X, R ≤ X → |Vi l X - 1| ≤ K := fun X hX => by
    obtain ⟨a, b⟩ := bX X hX
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith)) (hB.Vs_le X a.le)
  have cg : Continuous (gi l) := continuous_iff_continuousAt.2 fun X => (gi_deriv hl X).continuousAt
  have ch : Continuous (hi' l) := continuous_iff_continuousAt.2 fun X => (hi'_deriv hl X).continuousAt
  -- the deviations of the derivatives
  set f1 : ℝ → ℝ := fun X => thR' R X * (gi l X + Hd l) - (1 - thR R X) * hi' l X with hf1
  set f2 : ℝ → ℝ := fun X => thR' R X * (Vi l X - 1) - (1 - thR R X) * V1 l X with hf2
  set f3 : ℝ → ℝ := fun X => -((1 - thR R X) * wi l X) with hf3
  have c1 : Continuous f1 := ((thR'_cont R).mul (cg.add continuous_const)).sub ((continuous_const.sub (thR_cont R)).mul ch)
  have c2 : Continuous f2 := ((thR'_cont R).mul ((Vi_cont hl).sub continuous_const)).sub ((continuous_const.sub (thR_cont R)).mul (V1_cont hl))
  have c3 : Continuous f3 := ((continuous_const.sub (thR_cont R)).mul (wi_cont hl)).neg
  have hth : ∀ X, |1 - thR R X| ≤ 1 := fun X => by obtain ⟨a, b⟩ := thR_mem R X; rw [abs_le]; constructor <;> linarith
  have near : ∀ X, 0 < X → X < R → f1 X = 0 ∧ f2 X = 0 ∧ f3 X = 0 := fun X _ hX => by
    simp only [hf1, hf2, hf3]; rw [thR_one hR0 hX.le, thR'_out hR0 hX]; refine ⟨by ring, by ring, by ring⟩
  obtain ⟨M1, I1⟩ := tail_mem c1 hR0 hK10.le (fun X h h' => (near X h h').1) (fun X hX => by
    obtain ⟨a, b⟩ := bX X hX
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ 2 * M / X * Kh + 1 * (K / X) := by gcongr; exacts [thR'_le hM' hR0 a, b4 X hX, hth X, b1 X hX]
      _ = _ := by rw [hK1]; ring)
  obtain ⟨M2, I2⟩ := tail_mem c2 hR0 hK20.le (fun X h h' => (near X h h').2.1) (fun X hX => by
    obtain ⟨a, b⟩ := bX X hX
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ 2 * M / X * K + 1 * (K / X) := by gcongr; exacts [thR'_le hM' hR0 a, b5 X hX, hth X, b2 X hX]
      _ = _ := by rw [hK2]; ring)
  obtain ⟨M3, I3⟩ := tail_mem c3 hR0 hK0.le (fun X h h' => (near X h h').2.2) (fun X hX => by
    simp only [hf3]; rw [abs_neg, abs_mul]
    calc _ ≤ 1 * (K / X) := by gcongr; exacts [hth X, b3 X hX]
      _ = _ := one_mul _)
  -- primitives
  have p1 : ∀ X, ((thR R X * (gi l X + Hd l) : ℝ) : ℂ) = wi l 0 + ∫ t in (0:ℝ)..X, ((hi' l t + f1 t : ℝ) : ℂ) := fun X => by
    have := prim_cast (f := fun X => thR R X * (gi l X + Hd l)) (f' := fun t => hi' l t + f1 t) (fun x =>
      ((thR_deriv R x).fun_mul ((gi_deriv hl x).add_const (Hd l))).congr_deriv (by simp only [hf1]; ring)) (ch.add c1) X
    rw [this]; congr 1
    rw [thR_one hR0 hR0.le]; unfold gi; push_cast; ring
  have p2 : ∀ X, ((1 + thR R X * (Vi l X - 1) : ℝ) : ℂ) = ∫ t in (0:ℝ)..X, ((V1 l t + f2 t : ℝ) : ℂ) := fun X => by
    have := prim_cast (f := fun X => 1 + thR R X * (Vi l X - 1)) (f' := fun t => V1 l t + f2 t) (fun x =>
      (((thR_deriv R x).fun_mul ((Vi_deriv hl x).sub_const 1)).const_add 1).congr_deriv (by simp only [hf2]; ring)) ((V1_cont hl).add c2) X
    rw [thR_one hR0 hR0.le, Vi_zero] at this
    rw [this]; norm_num
  set g : ℝ → ℂ := fun X => A * (1 + ((hi' l X + f1 X : ℝ) : ℂ)) with hg
  set q : ℝ → ℂ := fun X => A * ((V1 l X + f2 X : ℝ) : ℂ) with hq
  have P1 : ∀ X, A * wi l 0 + ∫ t in (0:ℝ)..X, g t = A * (X + ((thR R X * (gi l X + Hd l) : ℝ) : ℂ)) := fun X => by
    simp only [hg]
    have i1 : IntervalIntegrable (fun t => ((hi' l t + f1 t : ℝ) : ℂ)) volume 0 X := (Complex.continuous_ofReal.comp (ch.add c1)).intervalIntegrable _ _
    have i2 := intervalIntegral.integral_add (intervalIntegrable_const (c := (1:ℂ)) (μ := volume) (a := 0) (b := X)) i1
    rw [intervalIntegral.integral_const_mul, i2, intervalIntegral.integral_const, p1 X, sub_zero, Complex.real_smul]; ring
  have P2 : ∀ X, ∫ t in (0:ℝ)..X, q t = A * ((1 + thR R X * (Vi l X - 1) : ℝ) : ℂ) := fun X => by
    simp only [hq]; rw [intervalIntegral.integral_const_mul, p2 X]
  have P3 : ∀ X, (A * wi l 0 + ∫ t in (0:ℝ)..X, g t) - X * ∫ t in (0:ℝ)..X, q t = A * ((wi l X + f3 X : ℝ) : ℂ) := fun X => by
    rw [P1, P2]; simp only [hf3]; unfold gi; push_cast; ring
  have hg' : MemLp (fun X => g X - A) 2 μp := by
    refine (memLp_congr_ae (Eventually.of_forall fun X => ?_)).1 ((m1.add M1).const_mul A)
    simp only [Pi.add_apply, hg]; push_cast; ring
  have hq' : MemLp q 2 μp := by
    refine (memLp_congr_ae (Eventually.of_forall fun X => ?_)).1 ((m3.add M2).const_mul A)
    simp only [Pi.add_apply, hq]; push_cast; ring
  have hw' : MemLp (fun X => (A * wi l 0 + ∫ t in (0:ℝ)..X, g t) - X * ∫ t in (0:ℝ)..X, q t) 2 μp := by
    refine (memLp_congr_ae (Eventually.of_forall fun X => ?_)).1 ((m2.add M3).const_mul A)
    simp only [Pi.add_apply]; rw [P3]; push_cast; ring
  refine ⟨⟨A * wi l 0, g, q, hg', hq', hw'⟩, ⟨2 * R, fun X hX => ?_⟩, ?_⟩
  · constructor
    · unfold InPair.Φ; rw [P1, thR_zero hR0 hX]; push_cast; ring
    · unfold InPair.v; rw [P2, thR_zero hR0 hX]; push_cast; ring
  · rw [(Jin_eq hl hB _).2]
    have e : ∀ X : ℝ, ‖g X - A * (1 + hi' l X)‖ ^ 2 + l * ‖(A * wi l 0 + ∫ t in (0:ℝ)..X, g t) - X * (∫ t in (0:ℝ)..X, q t) - A * wi l X‖ ^ 2 +
        l ^ 2 * ‖q X - A * V1 l X‖ ^ 2 = ‖A‖ ^ 2 * (f1 X ^ 2 + l * f3 X ^ 2 + l ^ 2 * f2 X ^ 2) := fun X => by
      have e1 : g X - A * (1 + hi' l X) = A * (f1 X : ℝ) := by simp only [hg]; push_cast; ring
      have e2 : q X - A * V1 l X = A * (f2 X : ℝ) := by simp only [hq]; push_cast; ring
      have e3 : (A * wi l 0 + ∫ t in (0:ℝ)..X, g t) - X * (∫ t in (0:ℝ)..X, q t) - A * wi l X = A * (f3 X : ℝ) := by rw [P3]; push_cast; ring
      rw [e1, e2, e3, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]; ring
    have re : ∀ {f : ℝ → ℝ}, MemLp (fun X => (f X : ℂ)) 2 μp → IntegrableOn (fun X => f X ^ 2) (Ioi 0) := fun {f} hf =>
      (sq_intA hf).congr (Eventually.of_forall fun X => by simp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hint : ∫ X in Ioi (0:ℝ), (‖g X - A * (1 + hi' l X)‖ ^ 2 + l * ‖(A * wi l 0 + ∫ t in (0:ℝ)..X, g t) - X * (∫ t in (0:ℝ)..X, q t) - A * wi l X‖ ^ 2 +
        l ^ 2 * ‖q X - A * V1 l X‖ ^ 2) ≤ S / R := by
      simp_rw [e]
      rw [integral_const_mul]
      have g1 := integral_add ((re M1).add ((re M3).const_mul l)) ((re M2).const_mul (l ^ 2))
      have g2 := integral_add (re M1) ((re M3).const_mul l)
      have g3 : ∫ X in Ioi (0:ℝ), (f1 X ^ 2 + l * f3 X ^ 2 + l ^ 2 * f2 X ^ 2) = (∫ X in Ioi (0:ℝ), f1 X ^ 2) + l * (∫ X in Ioi (0:ℝ), f3 X ^ 2) + l ^ 2 * ∫ X in Ioi (0:ℝ), f2 X ^ 2 := by
        refine g1.trans ?_
        rw [integral_const_mul]
        congr 1
        refine g2.trans ?_
        rw [integral_const_mul]
      rw [g3]
      calc _ ≤ ‖A‖ ^ 2 * (K1 ^ 2 / R + l * (K ^ 2 / R) + l ^ 2 * (K2 ^ 2 / R)) := by gcongr
        _ = _ := by rw [hS]; ring
    have hfin : S / R ≤ ε := by rw [div_le_iff₀ hR0]; exact hRε
    exact add_le_add_right (hint.trans hfin) _

end

end Tearing
