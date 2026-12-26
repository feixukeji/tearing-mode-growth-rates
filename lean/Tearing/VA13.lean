import Tearing.VA12

/-! # Theorem D (a) in the form of the paper -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

variable {c C : ℝ}

theorem Hd_lt {a b : ℝ} (ha : 0 < a) (h : a < b) : Hd b < Hd a := Hd_strictAnti (mem_Ioi.2 ha) (mem_Ioi.2 (ha.trans h)) h
theorem Hd_le {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : Hd b ≤ Hd a := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (Hd_lt ha h).le

theorem lam_anti {μ ν : ℝ} (hμ : 0 ≤ μ) (h : μ ≤ ν) : lam ν ≤ lam μ := by
  obtain ⟨p1, p2, p3⟩ := lam_spec hμ
  obtain ⟨q1, q2, q3⟩ := lam_spec (hμ.trans h)
  by_contra hcon
  push Not at hcon
  have := @Hd_strictAnti (lam μ) p1 (lam ν) q1 hcon
  rw [p3, q3] at this; linarith

theorem lam_Hd {l : ℝ} (h0 : 0 < l) (h1 : l ≤ 1) : lam (Hd l) = l := by
  have h : 0 ≤ Hd l := by rw [← Hd_one]; exact Hd_le h0 h1
  obtain ⟨p1, p2, p3⟩ := lam_spec h
  exact Hd_strictAnti.injOn p1 h0 p3

theorem Hd_nonneg {l : ℝ} (h0 : 0 < l) (h1 : l ≤ 1) : 0 ≤ Hd l := by
  rw [← Hd_one]; exact Hd_le h0 h1

/-- `λ(μ)` is continuous on `[0,∞)` -/
theorem lam_cont : ContinuousOn lam (Ici 0) := by
  have hanti : AntitoneOn lam (Ici 0) := fun a ha b _ hab => lam_anti ha hab
  have him : lam '' Ici 0 = Ioc 0 1 := by
    ext l; constructor
    · rintro ⟨μ, hμ, rfl⟩; exact ⟨(lam_spec hμ).1, (lam_spec hμ).2.1⟩
    · rintro ⟨h0, h1⟩; exact ⟨Hd l, Hd_nonneg h0 h1, lam_Hd h0 h1⟩
  intro μ hμ
  obtain ⟨p1, p2, p3⟩ := lam_spec hμ
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- neighbours of `lam μ` inside `(0,1]`
  set l1 := max (lam μ / 2) (lam μ - ε / 2) with hl1
  have a1 : 0 < l1 := lt_max_of_lt_left (by linarith)
  have a2 : l1 < lam μ := max_lt (by linarith) (by linarith)
  have b1 : μ < Hd l1 := by nth_rewrite 1 [← p3]; exact Hd_strictAnti a1 p1 a2
  have a3 : lam μ - ε / 2 ≤ l1 := le_max_right _ _
  set l2 := lam μ + ε / 2 with hl2
  have b2 : Hd l2 < μ := lt_of_lt_of_eq (Hd_lt p1 (by linarith)) p3
  refine ⟨min (Hd l1 - μ) (μ - Hd l2), lt_min (by linarith) (by linarith), fun ν hν hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have c1 := (abs_lt.1 hd).2.trans_le (min_le_left _ _)
  have c2 := neg_lt.1 (abs_lt.1 hd).1 |>.trans_le (min_le_right _ _)
  obtain ⟨q1, q2, q3⟩ := lam_spec hν
  rw [abs_lt]
  constructor
  · by_contra hcon
    push Not at hcon
    have := Hd_le q1 (show lam ν ≤ l1 by linarith)
    rw [q3] at this; linarith
  · by_contra hcon
    push Not at hcon
    have := Hd_le (show 0 < l2 by linarith) (show l2 ≤ lam ν by linarith)
    rw [q3] at this; linarith

/-- the parameter `μ = B²k/(b²δ)` of Theorem D (a) -/
def muD (P : Prof c C) (k η : ℝ) : ℝ := P.B ^ 2 * k / (P.b ^ 2 * dl P.b k η)

theorem lam_close (hc : 0 < c) (hC : 1 ≤ C) {C1 : ℝ} (hC1 : 0 < C1) {ε : ℝ} (hε : 0 < ε) :
    ∃ d0 > 0, ∀ (P : Prof c C) (k η : ℝ), 0 < k → 0 < η → k ^ 4 ≤ C1 * η → η ≤ d0 * k →
      0 < P.D k ∧ |lam (1 / (P.D k * dl P.b k η)) - lam (muD P k η)| ≤ ε := by
  have hC0 : 0 < C := by linarith
  obtain ⟨Ko, k1, hKo, hk1, hk11, hO⟩ := outer_small hc hC
  obtain ⟨Ko', Ki', l0', -, -, -, -, hg⟩ := glue hc hC hC1
  set a := (C1 * C) ^ (1/3:ℝ) with ha
  have ha0 : 0 < a := by positivity
  have ha3 : a ^ 3 = C1 * C := by rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  set R := C ^ 2 / c ^ 2 with hR
  have hR0 : 0 < R := by positivity
  set M := (Ko + R) * a with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0:ℝ)) (b := M)).uniformContinuousOn_of_continuous (lam_cont.mono Icc_subset_Ici_self)) ε hε
  set k2 := min k1 (d / (2 * (Ko * Ko * R * a))) with hk2
  have hk20 : 0 < k2 := lt_min hk1 (by positivity)
  obtain ⟨d0, hd0, hg⟩ := hg k2 hk20
  refine ⟨d0, hd0, fun P k η hk hη hk4 hηk => ?_⟩
  obtain ⟨-, -, hkk⟩ := hg P k η hk hη hk4 hηk
  have hb := P.b_pos; have hbc := P.b_ge; have hbC := P.b_le; have hB := P.B_pos; have hBC := P.B_le
  set δ := dl P.b k η with hδd
  have hδ : 0 < δ := dl_pos hb hk hη
  have hδ3 : δ ^ 3 = η / (k * P.b) := dl_cube hb hk hη
  have hka : k ≤ a * δ := by
    apply le_of_cube (by positivity)
    rw [mul_pow, ha3, hδ3, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc k ^ 3 * (k * P.b) = k ^ 4 * P.b := by ring
      _ ≤ (C1 * η) * C := by gcongr
      _ = _ := by ring
  have ho := hO P k hk (hkk.trans (min_le_left _ _))
  have hD := ho.D_pos
  have hBb : P.B ^ 2 / P.b ^ 2 ≤ R := by rw [hR]; gcongr
  have hBb0 : 0 < P.B ^ 2 / P.b ^ 2 := by positivity
  have e1 : 1 / (P.D k * δ) = 1 / P.D k / δ := by field_simp
  have e2 : muD P k η = P.B ^ 2 / P.b ^ 2 * k / δ := by unfold muD; rw [← hδd]; field_simp
  have m1 : 1 / (P.D k * δ) ≤ M := by
    rw [e1, div_le_iff₀ hδ]
    calc _ ≤ Ko * k := ho.D_inv
      _ ≤ (Ko + R) * (a * δ) := by gcongr; linarith
      _ = _ := by rw [hM]; ring
  have m2 : muD P k η ≤ M := by
    rw [e2, div_le_iff₀ hδ]
    calc _ ≤ R * k := by gcongr
      _ ≤ (Ko + R) * (a * δ) := by gcongr; linarith
      _ = _ := by rw [hM]; ring
  refine ⟨hD, le_of_lt ?_⟩
  rw [← Real.dist_eq]
  refine hu _ ⟨by positivity, m1⟩ _ ⟨by rw [e2]; positivity, m2⟩ ?_
  rw [Real.dist_eq, e1, e2, ← sub_div, abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
  have e3 : 1 / P.D k - P.B ^ 2 / P.b ^ 2 * k = -((P.D k - P.b ^ 2 / (P.B ^ 2 * k)) * (1 / P.D k) * (P.B ^ 2 / P.b ^ 2 * k)) := by
    field_simp; ring
  rw [e3, abs_neg, abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hD), abs_of_pos (mul_pos hBb0 hk)]
  calc _ ≤ Ko * (Ko * k) * (R * k) := by gcongr; exacts [ho.D_asym, ho.D_inv]
    _ ≤ Ko * (Ko * k) * (R * (a * δ)) := by gcongr
    _ = (Ko * Ko * R * a) * k * δ := by ring
    _ ≤ (Ko * Ko * R * a) * (d / (2 * (Ko * Ko * R * a))) * δ := by gcongr; exact hkk.trans (min_le_right _ _)
    _ = d / 2 * δ := by field_simp
    _ < _ := by gcongr; linarith

/-- growth rate from a two-sided localisation -/
theorem growth_mem {E : Type*} [AddCommGroup E] [Module ℂ E] (G : E →ₗ.[ℂ] E) {a b : ℝ} (ha : 0 < a)
    (h1 : ∃ γ : ℝ, a ≤ γ ∧ γ ≤ b ∧ (γ : ℂ) ∉ G.resolventSet) (h2 : ∀ z : ℂ, b ≤ z.re → 0 < z.re → z ∉ G.resolventSet → z.re ≤ b) :
    a ≤ growth G ∧ growth G ≤ b := by
  obtain ⟨γ, g1, g2, g3⟩ := h1
  have hγ : 0 < γ := ha.trans_le g1
  have hne : (γ:ℝ) ∈ {x : ℝ | ∃ z : ℂ, z ∉ G.resolventSet ∧ 0 < z.re ∧ z.re = x} := ⟨γ, g3, by simpa using hγ, by simp⟩
  have hbd : ∀ x ∈ {x : ℝ | ∃ z : ℂ, z ∉ G.resolventSet ∧ 0 < z.re ∧ z.re = x}, x ≤ b := by
    rintro x ⟨z, hz, hz1, rfl⟩
    rcases le_total b z.re with h | h
    · exact h2 z h hz1 hz
    · exact h
  exact ⟨g1.trans (le_csSup ⟨b, hbd⟩ hne), csSup_le ⟨γ, hne⟩ hbd⟩

/-- **Theorem D (a)**: `γ = (λ(μ)+o(1)) (kb)^{2/3} η^{1/3}` uniformly for `k⁴ ≤ C₁η`, `η ≪ k`; constant resistivity -/
theorem Da_const (hc : 0 < c) (hC : 1 ≤ C) {C1 : ℝ} (hC1 : 0 < C1) {ε : ℝ} (hε : 0 < ε) :
    ∃ d0 > 0, ∀ (P : Prof c C) (k η : ℝ), 0 < k → 0 < η → k ^ 4 ≤ C1 * η → η ≤ d0 * k →
      |growth (Gc P.F P.V k η) - lam (muD P k η) * ((k * P.b) ^ (2/3:ℝ) * η ^ (1/3:ℝ))| ≤ ε * ((k * P.b) ^ (2/3:ℝ) * η ^ (1/3:ℝ)) := by
  obtain ⟨ε0, hε0, hε16, h⟩ := Da_c0 hc hC hC1
  set e := min ε0 (ε / 2) with he
  have he0 : 0 < e := lt_min hε0 (by linarith)
  obtain ⟨d1, hd1, h⟩ := h e he0 (min_le_left _ _)
  obtain ⟨d2, hd2, h2⟩ := lam_close hc hC hC1 (half_pos hε)
  refine ⟨min d1 d2, lt_min hd1 hd2, fun P k η hk hη hk4 hηk => ?_⟩
  obtain ⟨hS, a1, a2⟩ := h P k η hk hη hk4 (hηk.trans (by gcongr; exact min_le_left _ _))
  obtain ⟨hD, b1⟩ := h2 P k η hk hη hk4 (hηk.trans (by gcongr; exact min_le_right _ _))
  have he16 : e ≤ 1 / 16 := (min_le_left _ _).trans hε16
  obtain ⟨g1, g2⟩ := growth_mem (Gc P.F P.V k η) (mul_pos (by linarith) hS) a1 (fun z hz _ hz2 => absurd (a2 z hz) hz2)
  rw [← gC_eq P.b_pos hk hη]
  unfold SD at hS g1 g2
  have hg : 0 < k * P.b * dl P.b k η := by have := dl_pos P.b_pos hk hη; have := P.b_pos; positivity
  have hl := (lam_spec (show 0 ≤ 1 / (P.D k * dl P.b k η) by have := dl_pos P.b_pos hk hη; positivity)).2.1
  set g := k * P.b * dl P.b k η
  set L := lam (1 / (P.D k * dl P.b k η))
  have q1 : e * (L * g) ≤ ε / 2 * g := by
    calc _ ≤ ε / 2 * (1 * g) := by gcongr; exact min_le_right _ _
      _ = _ := by ring
  have q2 := mul_le_mul_of_nonneg_right (abs_le.1 b1).1 hg.le
  have q3 := mul_le_mul_of_nonneg_right (abs_le.1 b1).2 hg.le
  rw [abs_le]; constructor <;> nlinarith

/-- **Theorem D (a)**, transported resistivity -/
theorem Da_transp (hc : 0 < c) (hC : 1 ≤ C) {C1 : ℝ} (hC1 : 0 < C1) {ε : ℝ} (hε : 0 < ε) :
    ∃ d0 > 0, ∀ (P : Prof c C), P.Mono → ∀ k η : ℝ, 0 < k → 0 < η → k ^ 4 ≤ C1 * η → η ≤ d0 * k →
      |growth (Gt P.F P.V P.r k η) - lam (muD P k η) * ((k * P.b) ^ (2/3:ℝ) * η ^ (1/3:ℝ))| ≤ ε * ((k * P.b) ^ (2/3:ℝ) * η ^ (1/3:ℝ)) := by
  set e : ℝ := min (1 / 16) (ε / 2) with he
  have he0 : 0 < e := lt_min (by norm_num) (by linarith)
  obtain ⟨d1, hd1, h⟩ := Da_t hc hC hC1 he0 (he ▸ min_le_left (1/16) (ε/2))
  obtain ⟨d2, hd2, h2⟩ := lam_close hc hC hC1 (half_pos hε)
  refine ⟨min d1 d2, lt_min hd1 hd2, fun P hP k η hk hη hk4 hηk => ?_⟩
  obtain ⟨g1, g2⟩ := h P hP k η hk hη hk4 (hηk.trans (by gcongr; exact min_le_left _ _))
  obtain ⟨hD, b1⟩ := h2 P k η hk hη hk4 (hηk.trans (by gcongr; exact min_le_right _ _))
  rw [← gC_eq P.b_pos hk hη]
  have hg : 0 < k * P.b * dl P.b k η := by have := dl_pos P.b_pos hk hη; have := P.b_pos; positivity
  have hl := (lam_spec (show 0 ≤ 1 / (P.D k * dl P.b k η) by have := dl_pos P.b_pos hk hη; positivity)).2.1
  set g := k * P.b * dl P.b k η
  set L := lam (1 / (P.D k * dl P.b k η))
  have q0 : e ≤ ε / 2 := he ▸ min_le_right (1 / 16) (ε / 2)
  have hL0 : 0 ≤ L * g := mul_nonneg (lam_spec (show 0 ≤ 1 / (P.D k * dl P.b k η) by have := dl_pos P.b_pos hk hη; positivity)).1.le hg.le
  have q1 : e * (L * g) ≤ ε / 2 * g := by
    calc _ ≤ ε / 2 * (1 * g) := mul_le_mul q0 (mul_le_mul_of_nonneg_right hl hg.le) hL0 (by linarith)
      _ = _ := by ring
  have q2 := mul_le_mul_of_nonneg_right (abs_le.1 b1).1 hg.le
  have q3 := mul_le_mul_of_nonneg_right (abs_le.1 b1).2 hg.le
  rw [abs_le]; constructor <;> nlinarith

end

end Tearing
