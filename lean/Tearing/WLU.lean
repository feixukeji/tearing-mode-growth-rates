import Tearing.WLT

/-! # Theorem 11.1: the statements -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Tearing

noncomputable section

variable {c C : ℝ}

theorem Be2_sq (P1 P2 : Prof c C) : Be2 P1 P2 = Bef P1.B P2.B ^ 2 := by
  have h1 := P1.B_pos; have h2 := P2.B_pos
  unfold Bef Be2; rw [Real.sq_sqrt (by positivity)]; ring

theorem Bef_pos {Bp Bm : ℝ} (h1 : 0 < Bp) (h2 : 0 < Bm) : 0 < Bef Bp Bm := by unfold Bef; positivity

/-- `B_e = B_∞` when both limits agree -/
theorem Bef_self {B : ℝ} (hB : 0 < B) : Bef B B = B := by
  unfold Bef
  rw [show 2 * B ^ 2 * B ^ 2 / (B ^ 2 + B ^ 2) = B ^ 2 by field_simp; norm_num, Real.sqrt_sq hB.le]

theorem pow_quarter {η : ℝ} (hη : 0 < η) : η = (η ^ (1/4:ℝ)) ^ 4 ∧ η ^ (1/2:ℝ) = (η ^ (1/4:ℝ)) ^ 2 := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num

theorem line_max_c (hc : 0 < c) (hC : 1 ≤ C) {P1 P2 : Prof c C} {F V r : ℝ → ℝ} (L : LP F V r P1 P2) {ε : ℝ} (hε : 0 < ε) : ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 →
    (∃ k0 > 0, ∀ k > 0, growth (GcR F V k η) ≤ growth (GcR F V k0 η)) ∧
    ∀ k0 > 0, (∀ k > 0, growth (GcR F V k η) ≤ growth (GcR F V k0 η)) →
      |growth (GcR F V k0 η) - cS P1.b (Bef P1.B P2.B) * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ) ∧
        |k0 - kapS P1.b (Bef P1.B P2.B) * η ^ (1/4:ℝ)| ≤ ε * η ^ (1/4:ℝ) := by
  refine fastest2 (g := fun k η => growth (GcR F V k η)) P1.b_pos (Bef_pos P1.B_pos P2.B_pos) ?_ ?_ ?_ (fun η hη k1 k2 hk1 h => attainC L hη hk1 h) hε
  · intro c2 hc2 C1 hC1 ε hε
    obtain ⟨η0, h0, h⟩ := line_mid hc hC hc2 hC1 hε
    exact ⟨η0, h0, fun k η hk hη a b d => by rw [← Be2_sq]; exact (h P1 P2 F V r L k η hk hη a b d).1⟩
  · intro ε hε
    obtain ⟨κ0, hκ, h⟩ := smallC hc hC hε
    obtain ⟨ρ0, hρ, h⟩ := h P1 P2 F V r L
    refine ⟨κ0, hκ, ρ0, hρ, fun k ρ hk hρ' h1 h2 => growth_le (by positivity) fun z hz hz2 => ?_⟩
    by_contra hcon; push Not at hcon
    exact hz2 (h k ρ hk hρ' h1 h2 z hcon.le)
  · obtain ⟨K, M, hK, hM, h⟩ := large_line hc hC
    exact ⟨K, M, 1, hK, hM, one_pos, fun k η hk hη h1 h2 => (h P1 P2 F V r L k η hk hη h1 h2).1⟩

theorem line_max_t (hc : 0 < c) (hC : 1 ≤ C) {P1 P2 : Prof c C} {F V r : ℝ → ℝ} (L : LP F V r P1 P2) (hP1 : P1.Mono) (hP2 : P2.Mono) {ε : ℝ} (hε : 0 < ε) : ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 →
    (∃ k0 > 0, ∀ k > 0, growth (GtR F V r k η) ≤ growth (GtR F V r k0 η)) ∧
    ∀ k0 > 0, (∀ k > 0, growth (GtR F V r k η) ≤ growth (GtR F V r k0 η)) →
      |growth (GtR F V r k0 η) - cS P1.b (Bef P1.B P2.B) * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ) ∧
        |k0 - kapS P1.b (Bef P1.B P2.B) * η ^ (1/4:ℝ)| ≤ ε * η ^ (1/4:ℝ) := by
  refine fastest2 (g := fun k η => growth (GtR F V r k η)) P1.b_pos (Bef_pos P1.B_pos P2.B_pos) ?_ ?_ ?_ (fun η hη k1 k2 hk1 h => attainT L hP1 hP2 hη hk1 h) hε
  · intro c2 hc2 C1 hC1 ε hε
    obtain ⟨η0, h0, h⟩ := line_mid hc hC hc2 hC1 hε
    exact ⟨η0, h0, fun k η hk hη a b d => by rw [← Be2_sq]; exact (h P1 P2 F V r L k η hk hη a b d).2 hP1 hP2⟩
  · intro ε hε
    obtain ⟨κ0, ρ0, hκ, hρ, h⟩ := smallT hc hC hε
    refine ⟨κ0, hκ, ρ0, hρ, fun k ρ hk hρ' h1 h2 => growth_le (by positivity) fun z hz hz2 => ?_⟩
    by_contra hcon; push Not at hcon
    exact hz2 (h P1 P2 F V r L hP1 hP2 k ρ hk hρ' h1 h2 z hcon.le)
  · obtain ⟨K, M, hK, hM, h⟩ := large_line hc hC
    exact ⟨K, M, 1, hK, hM, one_pos, fun k η hk hη h1 h2 => (h P1 P2 F V r L k η hk hη h1 h2).2 hP1 hP2⟩

/-- `k Δ'(k)` is bounded below up to `k0` when `Δ'(k0) > 0` -/
theorem kDm_low (P1 P2 : Prof c C) {k0 : ℝ} (hk0 : 0 < k0) (hD : 0 < Dm P1 P2 k0) : ∃ d0 > 0, ∀ k, 0 < k → k ≤ k0 → d0 / k ≤ Dm P1 P2 k := by
  obtain ⟨q1, hq1, -, hD1, -⟩ := P1.exists_kc
  obtain ⟨q2, hq2, -, hD2, -⟩ := P2.exists_kc
  set k1 := min q1 q2 / 2 with hk1
  have hmin : 0 < min q1 q2 := lt_min hq1 hq2
  have hk10 : 0 < k1 := by positivity
  obtain ⟨d1, hd1, h1⟩ := kD_low P1 hk10 (hD1 _ hk10 (by have := min_le_left q1 q2; linarith))
  obtain ⟨d2, hd2, h2⟩ := kD_low P2 hk10 (hD2 _ hk10 (by have := min_le_right q1 q2; linarith))
  refine ⟨min (min d1 d2) (k1 * Dm P1 P2 k0), lt_min (lt_min hd1 hd2) (by positivity), fun k hk hkk => ?_⟩
  rcases le_total k k1 with h | h
  · have a1 := h1 k hk h; have a2 := h2 k hk h
    have b1 : min (min d1 d2) (k1 * Dm P1 P2 k0) / k ≤ d1 / k := by gcongr; exact (min_le_left _ _).trans (min_le_left _ _)
    have b2 : min (min d1 d2) (k1 * Dm P1 P2 k0) / k ≤ d2 / k := by gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
    unfold Dm at *; linarith
  · have hle : ∀ P : Prof c C, P.D k0 ≤ P.D k := fun P => P.D_strictAnti.antitoneOn (mem_Ioi.2 hk) (mem_Ioi.2 hk0) hkk
    have a1 := hle P1; have a2 := hle P2
    calc _ ≤ k1 * Dm P1 P2 k0 / k := by gcongr; exact min_le_right _ _
      _ ≤ k * Dm P1 P2 k0 / k := by gcongr
      _ = Dm P1 P2 k0 := by field_simp
      _ ≤ _ := by unfold Dm; linarith

namespace HypL

variable {F : ℝ → ℝ} {Bp Bm : ℝ} (h : HypL F Bp Bm)
include h

/-- **Theorem 11.1**, constant resistivity: the conclusions of Theorem B hold on the whole line, without parity
restriction, with `B_∞` replaced by `B_e`. -/
theorem Thm111_c {ε : ℝ} (hε : 0 < ε) : ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 →
    (∃ k0 > 0, ∀ k > 0, GrCL F k η ≤ GrCL F k0 η) ∧
    ∀ k0 > 0, (∀ k > 0, GrCL F k η ≤ GrCL F k0 η) →
      |GrCL F k0 η - cS (deriv F 0) (Bef Bp Bm) * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ) ∧
        |k0 - kapS (deriv F 0) (Bef Bp Bm) * η ^ (1/4:ℝ)| ≤ ε * η ^ (1/4:ℝ) := by
  obtain ⟨c, C, P1, P2, L, m1, m2, p4, p5, q5, -, -⟩ := h.exists_profs
  have := line_max_c P1.c_pos P1.C_ge L hε
  rw [p4, p5, q5] at this; exact this

/-- **Theorem 11.1**, transported resistivity -/
theorem Thm111_t {ε : ℝ} (hε : 0 < ε) : ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 →
    (∃ k0 > 0, ∀ k > 0, GrTL F k η ≤ GrTL F k0 η) ∧
    ∀ k0 > 0, (∀ k > 0, GrTL F k η ≤ GrTL F k0 η) →
      |GrTL F k0 η - cS (deriv F 0) (Bef Bp Bm) * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ) ∧
        |k0 - kapS (deriv F 0) (Bef Bp Bm) * η ^ (1/4:ℝ)| ≤ ε * η ^ (1/4:ℝ) := by
  obtain ⟨c, C, P1, P2, L, m1, m2, p4, p5, q5, -, -⟩ := h.exists_profs
  have := line_max_t P1.c_pos P1.C_ge L m1 m2 hε
  rw [p4, p5, q5] at this; exact this

/-- **Theorem 11.1**, last part: `γ ∼ γ_F` for `η^{1/4} ≪ k ≤ k0`, `Δ'(k0) > 0`, along any filter, in both models. -/
theorem Thm111_FKR {ι : Type*} {l : Filter ι} {k η : ι → ℝ} (hk : ∀ᶠ i in l, 0 < k i) (hη : ∀ᶠ i in l, 0 < η i)
    {k0 : ℝ} (hk0 : 0 < k0) (hD : 0 < DeltaL F k0) (hkk : ∀ᶠ i in l, k i ≤ k0)
    (h1 : Tendsto (fun i => η i ^ (1/4:ℝ) / k i) l (𝓝 0)) :
    Tendsto (fun i => GrCL F (k i) (η i) / gFKRL F (k i) (η i)) l (𝓝 1) ∧
    Tendsto (fun i => GrTL F (k i) (η i) / gFKRL F (k i) (η i)) l (𝓝 1) := by
  obtain ⟨c, C, P1, P2, L, m1, m2, p4, p5, q5, p3, q3⟩ := h.exists_profs
  have hDm : ∀ {k}, 0 < k → DeltaL F k = 2 * Dm P1 P2 k := fun hk => by
    unfold DeltaL Dm; rw [P1.DeltaP_eq p3 hk, P2.DeltaP_eq q3 hk]; ring
  rw [hDm hk0] at hD
  obtain ⟨d0, hd0, hlow⟩ := kDm_low P1 P2 hk0 (by linarith)
  have hgF : ∀ {k} (η : ℝ), 0 < k → gFKRL F k η = gFL P1 P2 k η := fun η hk => by
    unfold gFKRL gFL sG
    rw [hDm hk, p4]
    congr 3
    unfold Ifkr C0
    have h1 : Real.Gamma (3/4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h2 : Real.Gamma (1/4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp
  have key : ∀ ε > 0, ∀ᶠ i in l, 0 < gFKRL F (k i) (η i) ∧ |GrCL F (k i) (η i) - gFKRL F (k i) (η i)| ≤ ε * gFKRL F (k i) (η i) ∧
      |GrTL F (k i) (η i) - gFKRL F (k i) (η i)| ≤ ε * gFKRL F (k i) (η i) := fun ε hε => by
    obtain ⟨M, hM, hF⟩ := FKR_line P1.c_pos P1.C_ge k0 hk0 hd0 hε
    have h2 : ∀ᶠ i in l, η i ^ (1/4:ℝ) / k i < (1 / M) ^ (1/4:ℝ) := h1.eventually_lt_const (by positivity)
    filter_upwards [hk, hη, hkk, h2] with i a1 a2 a3 a4
    have a5 : M * η i ≤ k i ^ 4 := by
      rw [div_lt_iff₀ a1] at a4
      have := pow_le_pow_left₀ (by positivity) a4.le 4
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((1 / M) ^ (1/4:ℝ)), ← Real.rpow_mul a2.le, ← Real.rpow_mul (by positivity)] at this
      norm_num at this
      calc M * η i ≤ M * (M⁻¹ * k i ^ 4) := by gcongr
        _ = _ := by field_simp
    have a6 := hlow (k i) a1 a3
    obtain ⟨b1, b2⟩ := hF P1 P2 F (Vof F) (rF F) L (k i) (η i) a1 a3 a2 a5 a6
    rw [hgF _ a1]
    exact ⟨sG_pos P1.b_pos a1 a2 (by have := C0_pos; have : 0 < Dm P1 P2 (k i) := lt_of_lt_of_le (by positivity) a6
                                     positivity), b1, b2 m1 m2⟩
  have fin : ∀ g : ι → ℝ, (∀ ε > 0, ∀ᶠ i in l, 0 < gFKRL F (k i) (η i) ∧ |g i - gFKRL F (k i) (η i)| ≤ ε * gFKRL F (k i) (η i)) →
      Tendsto (fun i => g i / gFKRL F (k i) (η i)) l (𝓝 1) := fun g hg => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hg (ε / 2) (by positivity)] with i hi
    rw [Real.dist_eq, div_sub_one hi.1.ne', abs_div, abs_of_pos hi.1, div_lt_iff₀ hi.1]
    exact hi.2.trans_lt (by have := hi.1; gcongr; linarith)
  exact ⟨fin _ fun ε hε => (key ε hε).mono fun i hi => ⟨hi.1, hi.2.1⟩, fin _ fun ε hε => (key ε hε).mono fun i hi => ⟨hi.1, hi.2.2⟩⟩

end HypL

/-- an odd profile satisfying **(H)** satisfies the hypotheses of Theorem 11.1, with `B_e = B_∞`; so perturbations of the
other parity do not change the fastest growth rate -/
theorem HypH.toL {F : ℝ → ℝ} {B : ℝ} (h : HypH F B) : HypL F B B ∧ Bef B B = B := by
  have hm : Fm F = F := funext fun x => by unfold Fm; rw [h.odd]; ring
  have hh : HalfH F B := ⟨h.deriv_pos, h.deriv2_nonpos, h.lim, by
    obtain ⟨C, c, h1, h2, h3⟩ := h.decay; exact ⟨C, c, h1, h2, fun x _ => h3 x⟩⟩
  refine ⟨⟨h.smooth, fun x => ⟨fun hx => ?_, fun hx => by rw [hx]; exact h.toN.F_zero⟩, h.deriv_pos 0 le_rfl,
    by rw [HypN.it2]; exact h.toN.F2_zero, hh, by rw [hm]; exact hh⟩, Bef_self h.B_pos⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have := h.F_pos (neg_pos.2 h1); rw [h.odd] at this; linarith
  · exact (h.F_pos h1).ne' hx

end

end Tearing
