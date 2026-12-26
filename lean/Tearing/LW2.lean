import Tearing.LW1

/-! # Theorem D (c), transported resistivity -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

variable {c C : ℝ}

theorem growth_empty {E : Type*} [AddCommGroup E] [Module ℂ E] (G : E →ₗ.[ℂ] E)
    (h : ∀ z : ℂ, 0 < z.re → z ∈ G.resolventSet) : growth G = 0 := by
  unfold growth
  rw [show {x : ℝ | ∃ z : ℂ, z ∉ G.resolventSet ∧ 0 < z.re ∧ z.re = x} = ∅ from ?_, Real.sSup_empty]
  ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
  rintro ⟨z, hz, hz1, -⟩; exact hz (h z hz1)

/-- the growth rate in the transported model through the variational function -/
theorem growth_t (P : Prof c C) (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    (P.D k ≤ 0 → growth (Gt P.F P.V P.r k η) = 0) ∧ (0 < P.D k → 0 < growth (Gt P.F P.V P.r k η) ∧
      mt P k η (growth (Gt P.F P.V P.r k η)) = 0 ∧ (growth (Gt P.F P.V P.r k η) : ℂ) ∉ (Gt P.F P.V P.r k η).resolventSet) := by
  obtain ⟨h1, h2⟩ := barston P hP hk hη
  refine ⟨fun h => growth_empty _ (h1 h), fun h => ?_⟩
  obtain ⟨γ, hγ, h0, -, hspec⟩ := h2 h
  have h3 : (γ : ℂ) ∉ (Gt P.F P.V P.r k η).resolventSet := (hspec γ (by simpa using hγ)).2 rfl
  have hgr : growth (Gt P.F P.V P.r k η) = γ :=
    growth_eq _ hγ h3 (fun z hz hz2 => by rw [(hspec z hz).1 hz2]; simp)
  rw [hgr]; exact ⟨hγ, h0, h3⟩

theorem growth_t_nonneg (P : Prof c C) (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    0 ≤ growth (Gt P.F P.V P.r k η) := by
  rcases le_or_gt (P.D k) 0 with h | h
  · rw [(growth_t P hP hk hη).1 h]
  · exact ((growth_t P hP hk hη).2 h).1.le

/-- upper bounds from positive energy: at the growth rate there is a state of energy zero -/
theorem growth_t_state (P : Prof c C) (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) (h : 0 < P.D k) :
    ∃ U : HH, HH.p0 U = 1 ∧ EE P k η (growth (Gt P.F P.V P.r k η)) U = 0 := by
  obtain ⟨a1, a2, -⟩ := (growth_t P hP hk hη).2 h
  obtain ⟨⟨U, hU, e⟩, -⟩ := mt_isLeast P hP hk hη a1
  exact ⟨U, hU, e.trans a2⟩

/-- lower bounds from states of negative energy -/
theorem growth_t_gt (P : Prof c C) (hP : P.Mono) {k η s : ℝ} (hk : 0 < k) (hη : 0 < η) (hs : 0 < s) (h : 0 < P.D k)
    {U : HH} (hU : HH.p0 U = 1) (hE : EE P k η s U < 0) : s < growth (Gt P.F P.V P.r k η) := by
  obtain ⟨a1, a2, -⟩ := (growth_t P hP hk hη).2 h
  by_contra hcon
  push Not at hcon
  have h1 : mt P k η (growth (Gt P.F P.V P.r k η)) ≤ mt P k η s := (mt_strictMono P hP hk hη).monotoneOn a1 hs hcon
  rw [a2] at h1
  have h2 := (mt_isLeast P hP hk hη hs).2 ⟨U, hU, rfl⟩
  linarith

/-- `γ = O(η)` for `k ≤ Mη` -/
theorem lw_O (hc : 0 < c) (hC : 1 ≤ C) {M : ℝ} (hM : 0 < M) : ∃ K, 0 < K ∧ ∀ (P : Prof c C), P.Mono → ∀ k η : ℝ,
    0 < k → 0 < η → k ≤ M * η → growth (Gt P.F P.V P.r k η) ≤ K * η := by
  obtain ⟨K, q0, hK, hq0, h⟩ := lw_low hc hC
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  -- `q = k/γ < M/L`
  set β := c / C with hβ
  have hβ0 : 0 < β := by positivity
  set L := max (max (M / q0) (2 * K * M / β)) (max M (4 * (C ^ 2 / c + K) / β)) with hL
  have l1 : M / q0 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : 2 * K * M / β ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have l3 : M ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have l4 : 4 * (C ^ 2 / c + K) / β ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hL0 : 0 < L := hM.trans_le l3
  refine ⟨L, hL0, fun P hP k η hk hη hkM => ?_⟩
  rcases le_or_gt (P.D k) 0 with hD | hD
  · rw [(growth_t P hP hk hη).1 hD]; positivity
  obtain ⟨U, hU, hE⟩ := growth_t_state P hP hk hη hD
  set γ := growth (Gt P.F P.V P.r k η)
  by_contra hcon
  push Not at hcon
  have hγ : 0 < γ := lt_trans (by positivity) hcon
  have q1 : k / γ ≤ M / L := by
    rw [div_le_div_iff₀ hγ hL0]
    calc k * L ≤ M * η * L := by gcongr
      _ = M * (L * η) := by ring
      _ ≤ M * γ := by gcongr
  have hq : 0 < k / γ := by positivity
  have q2 : M / L ≤ q0 := by rw [div_le_iff₀ hL0]; rw [div_le_iff₀ hq0] at l1; linarith
  have q3 : K * (M / L) ≤ β / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hL0]; rw [div_le_iff₀ hβ0] at l2; linarith
  have q4 : M / L ≤ 1 := by rw [div_le_one hL0]; exact l3
  have h1 := h P hP k η γ hk hη hγ (q1.trans q2) U hU hE.le
  have b1 : β ≤ P.B / P.b := by rw [hβ]; gcongr; exacts [P.B_pos.le, P.b_pos, P.B_ge, P.b_le]
  have b2 : L < γ / η := by rw [lt_div_iff₀ hη]; exact hcon
  have b3 : β / 2 ≤ P.B / P.b - K * (k / γ) := by
    have : K * (k / γ) ≤ K * (M / L) := by gcongr
    linarith
  have b4 : L * (β / 2) ≤ γ / η * (P.B / P.b - K * (k / γ)) := by gcongr
  have b5 : (k / γ) ^ 2 * (P.I2 + K * (k / γ)) ≤ 1 ^ 2 * (C ^ 2 / c + K * 1) := by
    have := P.I2_nonneg
    gcongr
    · exact q1.trans q4
    · exact P.I2_le
    · exact q1.trans q4
  rw [div_le_iff₀ hβ0] at l4
  have : 0 < C ^ 2 / c + K := by positivity
  linarith

end

end Tearing
