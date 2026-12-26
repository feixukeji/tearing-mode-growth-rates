import Tearing.NonMono
import Tearing.OuterD

/-! # The tearing index `Δ'(k)` as an intrinsic function of the profile -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

/-- `e` (with derivative `e1`) is the ideal outer solution: `M e = -e'' + k²e - V e = 0` on `(0,∞)`, `e(0) = 1`, `e → 0` at infinity -/
structure IsOuter (F : ℝ → ℝ) (k : ℝ) (e e1 : ℝ → ℝ) : Prop where
  zero : e 0 = 1
  cont : ContinuousOn e (Ici 0)
  cont1 : ContinuousOn e1 (Ici 0)
  d : ∀ x > 0, HasDerivAt e (e1 x) x
  d1 : ∀ x > 0, HasDerivAt e1 ((k ^ 2 - Vof F x) * e x) x
  lim : Tendsto e atTop (𝓝 0)

open Classical in
/-- the tearing index `Δ'(k) = 2 e_k'(0)` -/
def DeltaP (F : ℝ → ℝ) (k : ℝ) : ℝ :=
  if h : ∃ p : (ℝ → ℝ) × (ℝ → ℝ), IsOuter F k p.1 p.2 then 2 * h.choose.2 0 else 0

variable {c C : ℝ}

theorem Prof.isOuter (P : Prof c C) {F : ℝ → ℝ} (hV : P.V = Vof F) {k : ℝ} (hk : 0 < k) : IsOuter F k (P.er k) (P.er1 k) where
  zero := P.er_zero hk
  cont := (P.er_cont k).continuousOn
  cont1 := (P.er1_cont k).continuousOn
  d := fun x hx => P.er_deriv hk hx
  d1 := fun x hx => by rw [← hV]; exact P.er1_deriv hk hx
  lim := P.er_tendsto k

/-- uniqueness of the outer solution -/
theorem IsOuter.unique (P : Prof c C) {F : ℝ → ℝ} (hV : P.V = Vof F) {k : ℝ} (hk : 0 < k) {e e1 : ℝ → ℝ} (h : IsOuter F k e e1) :
    e1 0 = P.D k ∧ ∀ x, 0 ≤ x → e x = P.er k x := by
  have h0 := P.isOuter hV hk
  obtain ⟨M, hM, hMe⟩ : ∃ M, 0 < M ∧ ∀ x, 0 ≤ x → |e x| ≤ M := by
    obtain ⟨N, hN⟩ := (h.lim.eventually (Metric.closedBall_mem_nhds (0:ℝ) one_pos)).exists_forall_of_atTop
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := N)).exists_bound_of_continuousOn (h.cont.mono fun x hx => hx.1)
    refine ⟨max M 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
    rcases le_total x N with h1 | h1
    · exact (hM x ⟨hx, h1⟩).trans (le_max_left _ _)
    · have := hN x h1; rw [Real.dist_eq, sub_zero] at this; exact this.trans (le_max_right _ _)
  -- the derivative is bounded
  have hC := P.C_pos
  obtain ⟨M1, hM1, hb⟩ : ∃ M1, 0 < M1 ∧ ∀ x, 0 < x → |e1 x| ≤ M1 := by
    refine ⟨2 * M + (k ^ 2 + C) * M, by positivity, fun x hx => ?_⟩
    obtain ⟨y, hy, hy1⟩ := exists_hasDerivAt_eq_slope e e1 (show x < x + 1 by linarith) (h.cont.mono fun z hz => (hx.le.trans hz.1)) fun z hz => h.d z (hx.trans hz.1)
    have h1 : |e1 y| ≤ 2 * M := by
      rw [hy1, add_sub_cancel_left, div_one]
      exact (abs_sub _ _).trans (by linarith [hMe (x + 1) (by linarith), hMe x hx.le])
    have h2 : ‖e1 x - e1 y‖ ≤ ((k ^ 2 + C) * M) * ‖x - y‖ := by
      refine (convex_Ioi (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun z => (k ^ 2 - Vof F z) * e z)
        (fun z hz => (h.d1 z hz).hasDerivWithinAt) (fun z hz => ?_) (hx.trans hy.1) hx
      rw [Real.norm_eq_abs, abs_mul]
      have a1 : |k ^ 2 - Vof F z| ≤ k ^ 2 + C := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg k), ← hV]; linarith [P.V_le (le_of_lt hz)]
      exact mul_le_mul a1 (hMe z (le_of_lt hz)) (abs_nonneg _) (by positivity)
    have h3 : ‖x - y‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hy.1, hy.2]
    have h4 : |e1 x| ≤ |e1 y| + |e1 x - e1 y| := by have := abs_add_le (e1 y) (e1 x - e1 y); rwa [add_sub_cancel] at this
    have h5 : ((k ^ 2 + C) * M) * ‖x - y‖ ≤ (k ^ 2 + C) * M * 1 := by gcongr
    rw [Real.norm_eq_abs] at h2; linarith
  -- the Wronskian vanishes
  set W : ℝ → ℝ := fun x => e1 x * P.er k x - e x * P.er1 k x with hW
  have hWc : ContinuousOn W (Ici 0) := (h.cont1.mul h0.cont).sub (h.cont.mul h0.cont1)
  have hWd : ∀ x > 0, HasDerivAt W 0 x := fun x hx => by
    have := ((h.d1 x hx).mul (h0.d x hx)).sub ((h.d x hx).mul (h0.d1 x hx))
    convert this using 1; ring
  have hconst : ∀ x, 0 ≤ x → W x = W 0 := fun x hx => by
    rcases hx.eq_or_lt with h1 | h1
    · rw [← h1]
    obtain ⟨y, hy, hy1⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) h1 (hWc.mono fun z hz => hz.1) fun z hz => hWd z hz.1
    have : x - 0 ≠ 0 := by rw [sub_zero]; exact h1.ne'
    field_simp at hy1; linarith
  have hWl : Tendsto W atTop (𝓝 0) := by
    have t1 : Tendsto (fun x => M1 * |P.er k x| + |e x| * |P.er1 k x|) atTop (𝓝 0) := by
      have := ((P.er_tendsto k).abs.const_mul M1).add (h.lim.abs.mul (P.er1_tendsto k).abs)
      simpa using this
    refine squeeze_zero_norm' ?_ t1
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]; gcongr; exact hb x hx
  have hW0 : W 0 = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hWl
    filter_upwards [eventually_ge_atTop 0] with x hx; exact (hconst x hx).symm
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [hW] at hW0
    rw [h.zero, h0.zero, P.er1_zero] at hW0; linarith
  · rcases hx.eq_or_lt with h1 | h1
    · rw [← h1, h.zero, h0.zero]
    have hp : ∀ z, 0 ≤ z → P.er k z ≠ 0 := fun z hz => (P.er_pos hk hz).ne'
    obtain ⟨y, hy, hy1⟩ := exists_hasDerivAt_eq_slope (fun z => e z / P.er k z) (fun z => W z / P.er k z ^ 2) h1
      ((h.cont.div h0.cont hp).mono fun z hz => hz.1) fun z hz => (h.d z hz.1).div (h0.d z hz.1) (hp z hz.1.le)
    rw [hconst y hy.1.le, hW0, zero_div, h.zero, h0.zero] at hy1
    have : x - 0 ≠ 0 := by rw [sub_zero]; exact h1.ne'
    have h2 := hp x hx
    field_simp at hy1; linarith

theorem Prof.DeltaP_eq (P : Prof c C) {F : ℝ → ℝ} (hV : P.V = Vof F) {k : ℝ} (hk : 0 < k) : DeltaP F k = 2 * P.D k := by
  have h : ∃ p : (ℝ → ℝ) × (ℝ → ℝ), IsOuter F k p.1 p.2 := ⟨(_, _), P.isOuter hV hk⟩
  unfold DeltaP
  rw [dif_pos h, (h.choose_spec.unique P hV hk).1]

/-- **Lemma 2.1** in terms of the profile: the outer solution exists and is unique and positive, `Δ' = 2e'(0)` is strictly decreasing,
negative for `k² > max V`, `Δ'(k) = 2b²/(B²k) + O(1)` as `k → 0`, and has exactly one zero `k_c`. -/
theorem HypN.Lem21 {F : ℝ → ℝ} {B : ℝ} (h : HypN F B) :
    (∀ k > 0, ∃ e e1 : ℝ → ℝ, IsOuter F k e e1 ∧ (∀ x, 0 ≤ x → 0 < e x) ∧ DeltaP F k = 2 * e1 0 ∧
      ∀ f f1, IsOuter F k f f1 → f1 0 = e1 0 ∧ ∀ x, 0 ≤ x → f x = e x) ∧
    StrictAntiOn (DeltaP F) (Ioi 0) ∧
    (∀ k M : ℝ, 0 < k → (∀ x, 0 ≤ x → Vof F x ≤ M) → M < k ^ 2 → DeltaP F k < 0) ∧
    (∃ K, ∀ k, 0 < k → k ≤ 1 → |DeltaP F k - 2 * (deriv F 0) ^ 2 / (B ^ 2 * k)| ≤ K) ∧
    ∃! kc, 0 < kc ∧ DeltaP F kc = 0 := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  have hD : ∀ {k}, 0 < k → DeltaP F k = 2 * P.D k := fun hk => P.DeltaP_eq p3 hk
  refine ⟨fun k hk => ⟨P.er k, P.er1 k, P.isOuter p3 hk, fun x hx => P.er_pos hk hx, by rw [hD hk, P.er1_zero], fun f f1 hf => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [P.er1_zero]; exact hf.unique P p3 hk
  · intro a ha b hb hab
    have := P.D_strictAnti ha hb hab
    rw [hD ha, hD hb]; linarith
  · intro k M hk hM hkM
    have := P.D_neg hk (M := M) (by rw [p3]; exact hM) hkM
    rw [hD hk]; linarith
  · obtain ⟨K, hK1, hK⟩ := outer_bounds P.c_pos P.C_ge 1 one_pos
    refine ⟨2 * K, fun k hk hk1 => ?_⟩
    have := (hK P k hk hk1).D_asym
    rw [p4, p5] at this
    rw [hD hk, show 2 * P.D k - 2 * (deriv F 0) ^ 2 / (B ^ 2 * k) = 2 * (P.D k - (deriv F 0) ^ 2 / (B ^ 2 * k)) by ring, abs_mul, abs_two]
    linarith
  · obtain ⟨kc, h1, h2, h3, h4⟩ := P.exists_kc
    refine ⟨kc, ⟨h1, by rw [hD h1, h2, mul_zero]⟩, ?_⟩
    rintro k ⟨hk, hk0⟩
    rw [hD hk] at hk0
    rcases lt_trichotomy k kc with h5 | h5 | h5
    · have := h3 k hk h5; linarith
    · exact h5
    · have := h4 k h5; linarith

end

end Tearing
