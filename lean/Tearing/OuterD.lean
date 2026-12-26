import Tearing.OuterA

/-! # Lemma 2.1 (c): the slope `D(k)`, and uniform bounds for `e_k` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem Prof.er_le (P : Prof c C) {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    |P.er k x| ≤ KG c C * P.minf k * Real.exp (-(k * x)) ∧
    |P.er1 k x| ≤ KG c C * P.minf k * Real.exp (-(k * x)) * (Real.exp (-(c / 2 * x)) + k) := by
  have hm := P.minf_pos hk
  obtain ⟨b1, b2, -⟩ := P.mm_bounds hk x hx
  rw [abs_of_pos hm] at b1 b2
  have e0 : Real.exp (-(k * x)) * Real.exp (k * x) = 1 := by rw [← Real.exp_add]; simp
  have e1 : P.er k x = Real.exp (-(k * x)) * P.mm k x := by
    unfold Prof.mm; rw [← mul_assoc, e0, one_mul]
  have e2 : P.er1 k x = Real.exp (-(k * x)) * (P.mm1 k x - k * P.mm k x) := by
    unfold Prof.mm1 Prof.mm; linear_combination (-(P.er1 k x)) * e0
  have h1 : |P.er k x| ≤ KG c C * P.minf k * Real.exp (-(k * x)) := by
    rw [e1, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right b1 (Real.exp_pos _).le
  refine ⟨h1, ?_⟩
  rw [e2, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ Real.exp (-(k * x)) * (KG c C * P.minf k * Real.exp (-(c / 2 * x)) + k * (KG c C * P.minf k)) := by
        gcongr
        refine (abs_sub _ _).trans (add_le_add b2 ?_)
        rw [abs_mul, abs_of_pos hk]; gcongr
    _ = _ := by ring

theorem Prof.erF_int (P : Prof c C) {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun x => P.er k x * P.F x) (Ioi 0) ∧
      k ^ 2 * ∫ x in Ioi (0:ℝ), P.er k x * P.F x = P.b := by
  have hm := P.minf_pos hk
  have hKG := KG_pos P
  have i1 : IntegrableOn (fun x => P.er k x * P.F x) (Ioi 0) := by
    refine Integrable.mono' ((exp_int k hk 0).1.const_mul (KG c C * P.minf k * C))
      ((P.er_cont k).mul P.F_cont).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : 0 ≤ t := le_of_lt ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (P.F_nonneg ht')]
    have := mul_le_mul (P.er_le hk ht').1 (P.F_le t ht') (P.F_nonneg ht') (by positivity)
    linarith
  refine ⟨i1, ?_⟩
  have h1 := (intervalIntegral_tendsto_integral_Ioi 0 i1 tendsto_id).const_mul (k ^ 2)
  have h2 : Tendsto (fun X => P.er1 k X * P.F X - P.er k X * P.F1 X + P.b) atTop (𝓝 P.b) := by
    have := (((P.er1_tendsto k).mul P.F_tendsto).sub ((P.er_tendsto k).mul P.F1_tendsto)).add_const P.b
    simpa using this
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with X hX using P.wronskian hk hX

/-- uniform upper bound for `m(∞)` -/
theorem minf_le (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) : ∃ K, 0 < K ∧
    ∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ kb → P.minf k ≤ K / k := by
  have hC0 : 0 < C := by linarith
  have hKG : 0 < KG c C := by unfold KG; positivity
  have hKD : 0 < KD c C := by unfold KD; positivity
  set X0 := 1 + 2 / c * (KD c C * kb * (2 * C / c)) with hX0
  have hX1 : 1 ≤ X0 := by rw [hX0]; have : 0 < 2 / c * (KD c C * kb * (2 * C / c)) := by positivity
                          linarith
  refine ⟨2 * C ^ 2 / c ^ 2 * Real.exp (kb * X0), by positivity, fun P k hk hkb' => ?_⟩
  have hm := P.minf_pos hk
  have hB := P.B_pos
  obtain ⟨i1, e1⟩ := P.erF_int hk
  have hlow : ∀ x, X0 ≤ x → c ^ 2 / (2 * C) * P.minf k * Real.exp (-(k * x)) ≤ P.er k x * P.F x := by
    intro x hx
    have hx1 := hX1.trans hx
    have hx0 : 0 ≤ x := by linarith
    have h1 := (abs_le.1 (P.mm_compare hk hx0).1).1
    have hF : c ≤ P.F x := by have := P.F_ge x hx0; rwa [min_eq_right hx1, mul_one] at this
    have h2 : c / C ≤ P.F x / P.B := by
      apply div_le_div₀ (P.F_nonneg hx0) hF hB P.B_le
    have h3 : KD c C * k * Real.exp (-(c / 2 * x)) ≤ c / (2 * C) := by
      have a1 : c / 2 * X0 * Real.exp (-(c / 2 * x)) ≤ 1 := by
        have b1 := Real.add_one_le_exp (c / 2 * x)
        have b2 : Real.exp (-(c / 2 * x)) * Real.exp (c / 2 * x) = 1 := by rw [← Real.exp_add]; simp
        have b3 := Real.exp_pos (-(c / 2 * x))
        have b4 : c / 2 * X0 ≤ Real.exp (c / 2 * x) := by
          have : c / 2 * X0 ≤ c / 2 * x := by gcongr
          linarith
        calc _ ≤ Real.exp (c / 2 * x) * Real.exp (-(c / 2 * x)) := by gcongr
          _ = 1 := by rw [mul_comm]; exact b2
      have a2 : KD c C * kb * (2 * C / c) ≤ c / 2 * X0 := by
        rw [hX0]
        have : c / 2 * (1 + 2 / c * (KD c C * kb * (2 * C / c))) = c / 2 + KD c C * kb * (2 * C / c) := by
          field_simp
        rw [this]; linarith
      have a3 : KD c C * kb * (2 * C / c) * Real.exp (-(c / 2 * x)) ≤ 1 :=
        le_trans (by gcongr) a1
      calc KD c C * k * Real.exp (-(c / 2 * x)) ≤ KD c C * kb * Real.exp (-(c / 2 * x)) := by gcongr
        _ = c / (2 * C) * (KD c C * kb * (2 * C / c) * Real.exp (-(c / 2 * x))) := by field_simp
        _ ≤ c / (2 * C) * 1 := by gcongr
        _ = _ := mul_one _
    have h4 : c / (2 * C) ≤ P.mm k x / P.minf k := by
      have : c / C = 2 * (c / (2 * C)) := by field_simp
      linarith
    rw [le_div_iff₀ hm] at h4
    have e2 : P.er k x = Real.exp (-(k * x)) * P.mm k x := by
      unfold Prof.mm; rw [← mul_assoc, ← Real.exp_add]; simp
    rw [e2]
    calc _ = Real.exp (-(k * x)) * (c / (2 * C) * P.minf k) * c := by field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le) hF hc.le
          (mul_nonneg (Real.exp_pos _).le (P.mm_pos hk hx0).le)
  have h5 : c ^ 2 / (2 * C) * P.minf k * (Real.exp (-(k * X0)) / k) ≤
      ∫ x in Ioi (0:ℝ), P.er k x * P.F x := by
    have j := exp_int k hk X0
    rw [← j.2, ← integral_const_mul]
    calc _ ≤ ∫ x in Ioi X0, P.er k x * P.F x :=
          setIntegral_mono_on (j.1.const_mul _) (i1.mono_set (Ioi_subset_Ioi (by linarith)))
            measurableSet_Ioi fun x hx => hlow x (le_of_lt hx)
      _ ≤ _ := setIntegral_mono_set i1 ((ae_restrict_iff' measurableSet_Ioi).2
            (Eventually.of_forall fun x hx => mul_nonneg (P.er_pos hk (le_of_lt hx)).le
              (P.F_nonneg (le_of_lt hx)))) (sub_ae (Ioi_subset_Ioi (by linarith)))
  have h6 : k ^ 2 * (c ^ 2 / (2 * C) * P.minf k * (Real.exp (-(k * X0)) / k)) ≤ C := by
    refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg k)).trans ?_
    rw [e1]; exact P.b_le
  have h7 : 1 ≤ Real.exp (kb * X0) * Real.exp (-(k * X0)) := by
    rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
  rw [le_div_iff₀ hk]
  have h8 : k ^ 2 * (c ^ 2 / (2 * C) * P.minf k * (Real.exp (-(k * X0)) / k)) =
      c ^ 2 / (2 * C) * (P.minf k * k * Real.exp (-(k * X0))) := by field_simp
  rw [h8] at h6
  have h9 : P.minf k * k * Real.exp (-(k * X0)) ≤ 2 * C ^ 2 / c ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h6
    rw [le_div_iff₀ (by positivity)]; linarith
  calc P.minf k * k ≤ P.minf k * k * (Real.exp (kb * X0) * Real.exp (-(k * X0))) :=
        le_mul_of_one_le_right (by positivity) h7
    _ = P.minf k * k * Real.exp (-(k * X0)) * Real.exp (kb * X0) := by ring
    _ ≤ _ := by gcongr

/-- **Lemma 2.1 (c)**, small `k`, together with bounds for `e_k`, uniform in the profile class. -/
structure OuterBounds (P : Prof c C) (K k : ℝ) : Prop where
  D_asym : |P.D k - P.b ^ 2 / (P.B ^ 2 * k)| ≤ K
  e_le : ∀ x, 0 ≤ x → |P.er k x| ≤ K / k * Real.exp (-(k * x))
  e1_le : ∀ x, 0 ≤ x → |P.er1 k x| ≤ K / k * Real.exp (-(k * x)) * (Real.exp (-(c / 2 * x)) + k)

theorem outer_bounds (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) : ∃ K, 1 ≤ K ∧
    ∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ kb → OuterBounds P K k := by
  obtain ⟨K0, hK0, hK⟩ := minf_le hc hC kb hkb
  have hC0 : 0 < C := by linarith
  have hKG : 0 < KG c C := by unfold KG; positivity
  have hKD : 0 < KD c C := by unfold KD; positivity
  set K1 := 2 * C ^ 2 / c ^ 2 + 2 * KD c C * kb * C / c with hK1
  have hK1p : 0 < K1 := by positivity
  refine ⟨1 + KG c C * K0 + (K0 * K1 / c * (C / c) + K0 * KD c C + kb),
    by have : 0 < KG c C * K0 := by positivity
       have : 0 < K0 * K1 / c * (C / c) + K0 * KD c C + kb := by positivity
       linarith, fun P k hk hkb' => ?_⟩
  have hm := P.minf_pos hk
  have hB := P.B_pos
  have hBc := P.B_ge
  have hmk := hK P k hk hkb'
  have hKe : KG c C * P.minf k ≤ (1 + KG c C * K0 + (K0 * K1 / c * (C / c) + K0 * KD c C + kb)) / k := by
    calc KG c C * P.minf k ≤ KG c C * (K0 / k) := by gcongr
      _ = KG c C * K0 / k := by ring
      _ ≤ _ := by
        gcongr
        have : 0 < K0 * K1 / c * (C / c) + K0 * KD c C + kb := by positivity
        linarith
  refine ⟨?_, fun x hx => (P.er_le hk hx).1.trans (by gcongr), fun x hx => (P.er_le hk hx).2.trans (by gcongr)⟩
  obtain ⟨i1, e1⟩ := P.erF_int hk
  -- `b/k² = m_∞ (B/k + O(1))`
  have j0 := exp_int k hk 0
  have h1 : |P.b / k ^ 2 - P.minf k * P.B / k| ≤ P.minf k * K1 := by
    have e2 : P.b / k ^ 2 = ∫ x in Ioi (0:ℝ), P.er k x * P.F x := by rw [← e1]; field_simp
    have e3 : P.minf k * P.B / k = ∫ x in Ioi (0:ℝ), P.minf k * P.B * Real.exp (-(k * x)) := by
      rw [integral_const_mul, j0.2]; simp; ring
    rw [e2, e3, ← integral_sub i1 (j0.1.const_mul _), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have j1 := exp_int c hc 0
    have j2 := exp_int (c/2) (by positivity) 0
    have : ∫ x in Ioi (0:ℝ), ‖P.er k x * P.F x - P.minf k * P.B * Real.exp (-(k * x))‖ ≤
        ∫ x in Ioi (0:ℝ), (P.minf k * (2 * C ^ 2 / c) * Real.exp (-(c * x)) +
          P.minf k * (KD c C * kb * C) * Real.exp (-(c / 2 * x))) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((j1.1.const_mul _).add (j2.1.const_mul _))
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      have hx0 : 0 ≤ x := le_of_lt hx
      simp only [Pi.add_apply]
      have e4 : P.er k x = Real.exp (-(k * x)) * P.mm k x := by
        unfold Prof.mm; rw [← mul_assoc, ← Real.exp_add]; simp
      have e5 : P.er k x * P.F x - P.minf k * P.B * Real.exp (-(k * x)) =
          Real.exp (-(k * x)) * P.minf k * ((P.mm k x / P.minf k - P.F x / P.B) * P.F x +
            (P.F x - P.B) * (P.F x + P.B) / P.B) := by rw [e4]; field_simp; ring
      have hexp : Real.exp (-(k * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      rw [e5, norm_mul, Real.norm_of_nonneg (by positivity)]
      have a1 := (P.mm_compare hk hx0).1
      have a2 := P.F_lim x hx0
      have a3 := P.F_le x hx0
      have a4 := P.F_nonneg hx0
      have a5 : |(P.mm k x / P.minf k - P.F x / P.B) * P.F x| ≤ KD c C * kb * C * Real.exp (-(c / 2 * x)) := by
        rw [abs_mul, abs_of_nonneg a4]
        calc _ ≤ KD c C * k * Real.exp (-(c / 2 * x)) * C := by gcongr
          _ ≤ KD c C * kb * Real.exp (-(c / 2 * x)) * C := by gcongr
          _ = _ := by ring
      have a6 : |(P.F x - P.B) * (P.F x + P.B) / P.B| ≤ 2 * C ^ 2 / c * Real.exp (-(c * x)) := by
        rw [abs_div, abs_mul, abs_of_pos hB, abs_of_nonneg (show 0 ≤ P.F x + P.B by linarith)]
        have := P.B_le
        calc _ ≤ C * Real.exp (-(c * x)) * (2 * C) / c := by gcongr; linarith
          _ = _ := by ring
      calc _ ≤ 1 * P.minf k * (KD c C * kb * C * Real.exp (-(c / 2 * x)) +
            2 * C ^ 2 / c * Real.exp (-(c * x))) := by
            gcongr; exact (abs_add_le _ _).trans (add_le_add a5 a6)
        _ = _ := by ring
    refine this.trans (le_of_eq ?_)
    rw [integral_add (j1.1.const_mul _) (j2.1.const_mul _), integral_const_mul, integral_const_mul,
      j1.2, j2.2, hK1]
    simp; field_simp
  -- `D = m'(0) - k`
  have h2 := (P.mm_compare hk le_rfl).2
  rw [P.mm1_zero hk, P.F1_0] at h2
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h2
  have hbB : P.b / P.B ≤ C / c := div_le_div₀ hC0.le P.b_le hc hBc
  have hbB0 : 0 < P.b / P.B := div_pos P.b_pos hB
  have h3 : |P.minf k - P.b / (P.B * k)| ≤ K0 * K1 / c := by
    have e : P.minf k - P.b / (P.B * k) = -(k / P.B * (P.b / k ^ 2 - P.minf k * P.B / k)) := by
      field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ k / P.B * (P.minf k * K1) := by gcongr
      _ ≤ k / P.B * (K0 / k * K1) := by gcongr
      _ = K0 * K1 / P.B := by field_simp
      _ ≤ _ := by gcongr
  have e : P.D k - P.b ^ 2 / (P.B ^ 2 * k) = P.minf k * ((P.D k + k) / P.minf k - P.b / P.B) +
      P.b / P.B * (P.minf k - P.b / (P.B * k)) - k := by field_simp; ring
  rw [e]
  have h4 : |P.minf k * ((P.D k + k) / P.minf k - P.b / P.B)| ≤ K0 * KD c C := by
    rw [abs_mul, abs_of_pos hm]
    calc _ ≤ K0 / k * (KD c C * k) := by gcongr
      _ = _ := by field_simp
  have h5 : |P.b / P.B * (P.minf k - P.b / (P.B * k))| ≤ C / c * (K0 * K1 / c) := by
    rw [abs_mul, abs_of_pos hbB0]; gcongr
  have h6 := abs_sub (P.minf k * ((P.D k + k) / P.minf k - P.b / P.B) +
      P.b / P.B * (P.minf k - P.b / (P.B * k))) k
  have h7 := abs_add_le (P.minf k * ((P.D k + k) / P.minf k - P.b / P.B))
    (P.b / P.B * (P.minf k - P.b / (P.B * k)))
  rw [abs_of_pos hk] at h6
  have h8 : 0 < KG c C * K0 := by positivity
  linarith

/-! ### Monotonicity of `D` -/

variable (P : Prof c C)

theorem Qs_change (k k' : ℝ) (u v : H1) :
    Qs P k' u v = Qs P k u v + ((k' ^ 2 - k ^ 2 : ℝ) : ℂ) * ⟪H1.toL2 v, H1.toL2 u⟫ := by
  simp only [Qs, ipk]; push_cast; ring

/-- `D(k) - D(k') = (k'² - k²) ∫ e_k e_{k'}` -/
theorem Prof.D_diff {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') :
    ((P.D k - P.D k' : ℝ) : ℂ) = ((k' ^ 2 - k ^ 2 : ℝ) : ℂ) * ⟪H1.toL2 (P.e k), H1.toL2 (P.e k')⟫ := by
  have h1 := Qs_e P hk' (P.e k)
  have h2 := Qs_e P hk (P.e k')
  rw [(P.outer hk).e0] at h1
  rw [(P.outer hk').e0] at h2
  have h3 := Qs_conj P k (P.e k) (P.e k')
  rw [h2] at h3
  rw [Qs_change P k k', ← h3] at h1
  simp only [map_one, mul_one, map_neg, Complex.conj_ofReal] at h1
  push_cast at h1 ⊢; linear_combination -h1

theorem Prof.e_inner {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') :
    ⟪H1.toL2 (P.e k), H1.toL2 (P.e k')⟫ = ((∫ x in Ioi (0:ℝ), P.er k x * P.er k' x : ℝ) : ℂ) := by
  rw [L2.inner_eq, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [H1.ae_eq (P.e k), H1.ae_eq (P.e k'), ae_μp_pos] with x a b h
  rw [a, b, P.f_e hk h.le, P.f_e hk' h.le, Complex.conj_ofReal]; push_cast; ring

theorem Prof.e_sub_le {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') :
    k' ^ 2 * ‖H1.toL2 (P.e k' - P.e k)‖ ≤ |k' ^ 2 - k ^ 2| * ‖H1.toL2 (P.e k)‖ := by
  set v := P.e k' - P.e k with hv
  have hv0 : v ∈ H10 := by
    rw [mem_H10, hv, H1.f_sub, (P.outer hk).e0, (P.outer hk').e0, sub_self]
  have h1 : Qs P k' v v = -(((k' ^ 2 - k ^ 2 : ℝ) : ℂ) * ⟪H1.toL2 v, H1.toL2 (P.e k)⟫) := by
    nth_rewrite 1 [hv]
    rw [Qs_sub_left, Qs_e P hk', show H1.f v 0 = 0 from hv0, Qs_change P k k', Qs_e P hk,
      show H1.f v 0 = 0 from hv0]
    simp
  have h2 := Qr_ge P k' ⟨v, hv0⟩
  have h3 : |Qr P k' v| ≤ |k' ^ 2 - k ^ 2| * (‖H1.toL2 v‖ * ‖H1.toL2 (P.e k)‖) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← Qs_self, h1, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    gcongr; exact norm_inner_le_norm _ _
  rcases (norm_nonneg (H1.toL2 v)).eq_or_lt with h | h
  · rw [← h, mul_zero]; positivity
  · have h4 : k' ^ 2 * ‖H1.toL2 v‖ ^ 2 ≤ |k' ^ 2 - k ^ 2| * (‖H1.toL2 v‖ * ‖H1.toL2 (P.e k)‖) :=
      h2.trans ((le_abs_self _).trans h3)
    have : k' ^ 2 * ‖H1.toL2 v‖ * ‖H1.toL2 v‖ ≤ |k' ^ 2 - k ^ 2| * ‖H1.toL2 (P.e k)‖ * ‖H1.toL2 v‖ := by
      nlinarith
    exact le_of_mul_le_mul_right this h

theorem Prof.e_ne_zero {k : ℝ} (hk : 0 < k) : 0 < ‖H1.toL2 (P.e k)‖ := by
  rw [norm_pos_iff]; intro h
  have : P.e k = 0 := H1.toL2_injective (by rw [h]; simp)
  have h2 := (P.outer hk).e0
  rw [this] at h2; simp at h2

/-- `∫ e_k e_{k'} → ‖e_k‖²` -/
theorem Prof.e_inner_tendsto {k : ℝ} (hk : 0 < k) :
    Tendsto (fun k' => (∫ x in Ioi (0:ℝ), P.er k x * P.er k' x : ℝ)) (𝓝 k)
      (𝓝 (‖H1.toL2 (P.e k)‖ ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k' => |k' ^ 2 - k ^ 2| / k' ^ 2 * ‖H1.toL2 (P.e k)‖ ^ 2) (𝓝 k) (𝓝 0) := by
    have h1 : ContinuousAt (fun k' : ℝ => |k' ^ 2 - k ^ 2| / k' ^ 2 * ‖H1.toL2 (P.e k)‖ ^ 2) k := by
      have : k ^ 2 ≠ 0 := by positivity
      fun_prop (disch := assumption)
    have := h1.tendsto; simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [lt_mem_nhds hk] with k' hk'
  have e1 : ((∫ x in Ioi (0:ℝ), P.er k x * P.er k' x : ℝ) : ℂ) - ((‖H1.toL2 (P.e k)‖ ^ 2 : ℝ) : ℂ) =
      ⟪H1.toL2 (P.e k), H1.toL2 (P.e k' - P.e k)⟫ := by
    rw [← P.e_inner hk hk', map_sub, inner_sub_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [← Complex.norm_real, Complex.ofReal_sub, e1]
  refine (norm_inner_le_norm _ _).trans ?_
  have := P.e_sub_le hk hk'
  have hk2 : 0 < k' ^ 2 := by positivity
  have h2 : ‖H1.toL2 (P.e k' - P.e k)‖ ≤ |k' ^ 2 - k ^ 2| * ‖H1.toL2 (P.e k)‖ / k' ^ 2 := by
    rw [le_div_iff₀ hk2]; linarith
  calc _ ≤ ‖H1.toL2 (P.e k)‖ * (|k' ^ 2 - k ^ 2| * ‖H1.toL2 (P.e k)‖ / k' ^ 2) := by gcongr
    _ = _ := by ring

theorem Prof.D_diff_real {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') :
    P.D k - P.D k' = (k' ^ 2 - k ^ 2) * ∫ x in Ioi (0:ℝ), P.er k x * P.er k' x := by
  have := P.D_diff hk hk'
  rw [P.e_inner hk hk'] at this; exact_mod_cast this

/-- **Lemma 2.1 (c)**: `D'(k) = -2k ‖e_k‖²`. -/
theorem Prof.D_hasDerivAt {k : ℝ} (hk : 0 < k) :
    HasDerivAt P.D (-(2 * k * ‖H1.toL2 (P.e k)‖ ^ 2)) k := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun k' => -((k' + k) * ∫ x in Ioi (0:ℝ), P.er k x * P.er k' x)) (𝓝[≠] k)
      (𝓝 (-((k + k) * ‖H1.toL2 (P.e k)‖ ^ 2))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (((continuous_id.add continuous_const).tendsto k).mul (P.e_inner_tendsto hk)).neg
  rw [show -(2 * k * ‖H1.toL2 (P.e k)‖ ^ 2) = -((k + k) * ‖H1.toL2 (P.e k)‖ ^ 2) by ring]
  refine h1.congr' ?_
  have : ∀ᶠ k' in 𝓝[≠] k, 0 < k' := nhdsWithin_le_nhds (lt_mem_nhds hk)
  filter_upwards [this, self_mem_nhdsWithin] with k' hk' hne
  have hne' : k' - k ≠ 0 := sub_ne_zero.2 hne
  rw [slope_def_field, eq_div_iff hne']
  have := P.D_diff_real hk hk'
  linear_combination this

theorem Prof.D_strictAnti : StrictAntiOn P.D (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun k hk => (P.D_hasDerivAt hk).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; intro k hk
    have hk' : 0 < k := hk
    rw [(P.D_hasDerivAt hk).deriv]
    have := P.e_ne_zero hk'
    have : 0 < 2 * k * ‖H1.toL2 (P.e k)‖ ^ 2 := by positivity
    linarith

/-- `D(k) < 0` for `k² > max V`. -/
theorem Prof.D_neg {k M : ℝ} (hk : 0 < k) (hM : ∀ x, 0 ≤ x → P.V x ≤ M) (hkM : M < k ^ 2) :
    P.D k < 0 := by
  have h1 := Qs_e P hk (P.e k)
  rw [(P.outer hk).e0, Qs_self] at h1
  have h2 : Qr P k (P.e k) = -P.D k := by
    simp only [map_one, mul_one] at h1; exact_mod_cast h1
  have h3 : Vq P (P.e k) ≤ M * ‖H1.toL2 (P.e k)‖ ^ 2 := by
    rw [H1.norm_toL2_sq, ← integral_const_mul]
    apply setIntegral_mono_on (Vq_integrable P _) ((H1.f_memLp _).norm.integrable_sq.const_mul M)
      measurableSet_Ioi
    intro x hx
    exact mul_le_mul_of_nonneg_right (hM x (le_of_lt hx)) (sq_nonneg _)
  have h4 := P.e_ne_zero hk
  have h5 : Qr P k (P.e k) = nk2 k (P.e k) - Vq P (P.e k) := rfl
  unfold nk2 at h5
  have h6 : 0 < (k ^ 2 - M) * ‖H1.toL2 (P.e k)‖ ^ 2 := mul_pos (by linarith) (by positivity)
  nlinarith [sq_nonneg ‖H1.d (P.e k)‖]

/-- **Lemma 2.1 (c)**: `D` has exactly one zero `k_c`; `D > 0` below and `D < 0` above. -/
theorem Prof.exists_kc : ∃ kc, 0 < kc ∧ P.D kc = 0 ∧ (∀ k, 0 < k → k < kc → 0 < P.D k) ∧
    ∀ k, kc < k → P.D k < 0 := by
  obtain ⟨K, hK1, hK⟩ := outer_bounds P.c_pos P.C_ge 1 one_pos
  have hb := P.b_pos; have hB := P.B_pos
  set k1 := min 1 (P.b ^ 2 / (P.B ^ 2 * (2 * K))) with hk1
  have hk1p : 0 < k1 := lt_min one_pos (by positivity)
  have h1 := (abs_le.1 (hK P k1 hk1p (min_le_left _ _)).D_asym).1
  have h2 : 2 * K ≤ P.b ^ 2 / (P.B ^ 2 * k1) := by
    rw [le_div_iff₀ (by positivity)]
    have := min_le_right 1 (P.b ^ 2 / (P.B ^ 2 * (2 * K)))
    rw [← hk1, le_div_iff₀ (by positivity)] at this
    linarith
  have hD1 : 0 < P.D k1 := by linarith
  have hC := P.C_pos
  have hD2 : P.D (C + 1) < 0 := P.D_neg (M := C) (by linarith)
    (fun x hx => (le_abs_self _).trans (P.V_le hx)) (by nlinarith)
  have h12 : k1 ≤ C + 1 := (min_le_left _ _).trans (by linarith)
  have hcont : ContinuousOn P.D (Icc k1 (C + 1)) := fun k hk =>
    (P.D_hasDerivAt (hk1p.trans_le hk.1)).continuousAt.continuousWithinAt
  obtain ⟨kc, hkc, hz⟩ := intermediate_value_Icc' h12 hcont (show (0:ℝ) ∈ Icc _ _ from ⟨hD2.le, hD1.le⟩)
  have hkc0 : 0 < kc := hk1p.trans_le hkc.1
  refine ⟨kc, hkc0, hz, fun k hk h => ?_, fun k h => ?_⟩
  · rw [← hz]; exact P.D_strictAnti hk hkc0 h
  · rw [← hz]; exact P.D_strictAnti hkc0 (hkc0.trans h) h

end

end Tearing
