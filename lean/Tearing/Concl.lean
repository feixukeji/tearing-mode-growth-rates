import Tearing.MainT

/-! # The clause `γ ∼ (kb)^{2/3} η^{1/3}` of Theorem D (a), and Corollary 1.1 for the growth rates `GrC`, `GrT` -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

/-- `λ(μ) → 1` as `μ → 0`, `μ ≥ 0` -/
theorem lam_tendsto_one {ι : Type*} {l : Filter ι} {m : ι → ℝ} (h0 : ∀ᶠ i in l, 0 ≤ m i) (h : Tendsto m l (𝓝 0)) :
    Tendsto (fun i => lam (m i)) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set e := min (ε / 2) (1 / 2) with he
  have e0 : 0 < e := by positivity
  have e1 : e ≤ 1 / 2 := min_le_right _ _
  have e2 : e ≤ ε / 2 := min_le_left _ _
  have hp : 0 < Hd (1 - e) := by
    have := Hd_strictAnti (show (1 - e) ∈ Ioi (0:ℝ) from by simp only [mem_Ioi]; linarith) (show (1:ℝ) ∈ Ioi (0:ℝ) from mem_Ioi.2 one_pos) (by linarith)
    rwa [Hd_one] at this
  filter_upwards [h0, h.eventually_lt_const hp] with i a1 a2
  obtain ⟨b1, b2, b3⟩ := lam_spec a1
  have : 1 - e < lam (m i) := by
    by_contra hh
    have := Hd_strictAnti.antitoneOn (show lam (m i) ∈ Ioi (0:ℝ) from mem_Ioi.2 b1) (show (1 - e) ∈ Ioi (0:ℝ) from by simp only [mem_Ioi]; linarith) (not_lt.1 hh)
    rw [b3] at this; linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem muF_eq {F : ℝ → ℝ} {B k η : ℝ} (hb : 0 < deriv F 0) (hk : 0 < k) (hη : 0 < η) :
    muF F B k η = B ^ 2 * (deriv F 0) ^ (1/3:ℝ) / (deriv F 0) ^ 2 * (k / η ^ (1/4:ℝ)) ^ (4/3:ℝ) := by
  unfold muF delF
  rw [Real.div_rpow hη.le (by positivity), Real.mul_rpow hk.le hb.le, Real.div_rpow hk.le (by positivity), ← Real.rpow_mul hη.le,
    show (4/3:ℝ) = 1 + 1/3 by norm_num, Real.rpow_add hk, Real.rpow_one]
  norm_num
  field_simp

theorem muF_nonneg {F : ℝ → ℝ} {B k η : ℝ} (hb : 0 < deriv F 0) (hk : 0 < k) (hη : 0 < η) : 0 ≤ muF F B k η := by
  rw [muF_eq hb hk hη]; positivity

theorem muF_tendsto {F : ℝ → ℝ} (B : ℝ) (hb : 0 < deriv F 0) {ι : Type*} {l : Filter ι} {k η : ι → ℝ} (hk : ∀ᶠ i in l, 0 < k i) (hη : ∀ᶠ i in l, 0 < η i)
    (h : Tendsto (fun i => k i / η i ^ (1/4:ℝ)) l (𝓝 0)) : Tendsto (fun i => muF F B (k i) (η i)) l (𝓝 0) := by
  have h1 : Tendsto (fun i => B ^ 2 * (deriv F 0) ^ (1/3:ℝ) / (deriv F 0) ^ 2 * (k i / η i ^ (1/4:ℝ)) ^ (4/3:ℝ)) l (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (4/3:ℝ) (Or.inr (by norm_num))).tendsto.comp h).const_mul (B ^ 2 * (deriv F 0) ^ (1/3:ℝ) / (deriv F 0) ^ 2)
    rwa [Real.zero_rpow (by norm_num), mul_zero] at this
  refine h1.congr' ?_
  filter_upwards [hk, hη] with i a b
  rw [muF_eq hb a b]

theorem small_quarter' {ι : Type*} {l : Filter ι} {k η : ι → ℝ} (hη : ∀ᶠ i in l, 0 < η i)
    (h : Tendsto (fun i => k i / η i ^ (1/4:ℝ)) l (𝓝 0)) : ∀ᶠ i in l, k i ≤ 1 * η i ^ (1/4:ℝ) := by
  filter_upwards [hη, h.eventually_lt_const one_pos] with i a b
  rw [div_lt_one (by positivity)] at b; linarith

/-- **Theorem D (a)**, last clause, constant resistivity: `γ ∼ (kb)^{2/3} η^{1/3}` for `η ≪ k ≪ η^{1/4}`. -/
theorem HypN.ThmD_a' {F : ℝ → ℝ} {B : ℝ} (h : HypN F B) {ι : Type*} {l : Filter ι} {k η : ι → ℝ} (hk : ∀ᶠ i in l, 0 < k i) (hη : ∀ᶠ i in l, 0 < η i)
    (h1 : Tendsto (fun i => η i / k i) l (𝓝 0)) (h2 : Tendsto (fun i => k i / η i ^ (1/4:ℝ)) l (𝓝 0)) :
    Tendsto (fun i => GrC F (k i) (η i) / ((k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ))) l (𝓝 1) := by
  have a := h.ThmD_a hk hη h1 (small_quarter' hη h2)
  have b := lam_tendsto_one (by filter_upwards [hk, hη] with i a b using muF_nonneg (B := B) h.b_pos a b) (muF_tendsto B h.b_pos hk hη h2)
  simpa using a.add b

/-- **Theorem D (a)**, last clause, transported resistivity. -/
theorem HypH.ThmD_a_t' {F : ℝ → ℝ} {B : ℝ} (h : HypH F B) {ι : Type*} {l : Filter ι} {k η : ι → ℝ} (hk : ∀ᶠ i in l, 0 < k i) (hη : ∀ᶠ i in l, 0 < η i)
    (h1 : Tendsto (fun i => η i / k i) l (𝓝 0)) (h2 : Tendsto (fun i => k i / η i ^ (1/4:ℝ)) l (𝓝 0)) :
    Tendsto (fun i => GrT F (k i) (η i) / ((k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ))) l (𝓝 1) := by
  have hb := h.toN.b_pos
  have a := h.ThmD_a_t hk hη h1 (small_quarter' hη h2)
  have b := lam_tendsto_one (by filter_upwards [hk, hη] with i a b using muF_nonneg (B := B) hb a b) (muF_tendsto B hb hk hη h2)
  simpa using a.add b

/-- **Corollary 1.1** (`cor:SP`), constant resistivity. A static sheet of half-width `d = L₀S^{-1/2}`, magnetic field in velocity units with scale `v_A`,
magnetic diffusivity `L₀v_A/S`. In sheet units the resistivity is `η = (L₀v_A/S)/(d v_A)`, the growth rate at the physical wavenumber `k` is
`γ(k) = (v_A/d) γ̂(kd, η)`, and `τ_A = L₀/v_A`. -/
theorem HypN.Cor11_c {F : ℝ → ℝ} {B : ℝ} (h : HypN F B) {ε : ℝ} (hε : 0 < ε) : ∃ S0 > 0, ∀ S ≥ S0, ∀ L0 > 0, ∀ vA > 0,
      let d := L0 * S ^ (-(1/2):ℝ)
      let τA := L0 / vA
      let η := (L0 * vA / S) / (d * vA)
      let γ : ℝ → ℝ := fun k => vA / d * GrC F (k * d) η
      (∃ k0 > 0, ∀ k > 0, γ k ≤ γ k0) ∧ ∀ k0 > 0, (∀ k > 0, γ k ≤ γ k0) →
        |γ k0 * τA - cS (deriv F 0) B * S ^ (1/4:ℝ)| ≤ ε * S ^ (1/4:ℝ) ∧ |k0 * L0 - kapS (deriv F 0) B * S ^ (3/8:ℝ)| ≤ ε * S ^ (3/8:ℝ) :=
  Cor11 (g := GrC F) (fun _ he => h.ThmB he) hε

/-- **Corollary 1.1** (`cor:SP`), transported resistivity. -/
theorem HypH.Cor11_t {F : ℝ → ℝ} {B : ℝ} (h : HypH F B) {ε : ℝ} (hε : 0 < ε) : ∃ S0 > 0, ∀ S ≥ S0, ∀ L0 > 0, ∀ vA > 0,
      let d := L0 * S ^ (-(1/2):ℝ)
      let τA := L0 / vA
      let η := (L0 * vA / S) / (d * vA)
      let γ : ℝ → ℝ := fun k => vA / d * GrT F (k * d) η
      (∃ k0 > 0, ∀ k > 0, γ k ≤ γ k0) ∧ ∀ k0 > 0, (∀ k > 0, γ k ≤ γ k0) →
        |γ k0 * τA - cS (deriv F 0) B * S ^ (1/4:ℝ)| ≤ ε * S ^ (1/4:ℝ) ∧ |k0 * L0 - kapS (deriv F 0) B * S ^ (3/8:ℝ)| ≤ ε * S ^ (3/8:ℝ) :=
  Cor11 (g := GrT F) (fun _ he => h.ThmB_t he) hε

end

end Tearing
