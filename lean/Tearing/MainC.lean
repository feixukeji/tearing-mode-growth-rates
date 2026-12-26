import Tearing.Delta
import Tearing.ThmAii
import Tearing.ThmDbc2
import Tearing.LWc4
import Tearing.ThmB
import Tearing.Marg

/-! # Main theorems in terms of the profile `F`: constant resistivity

Everything here holds for the class `HypN` of Proposition 11.2 (odd, `F > 0` on `(0,∞)`, no sign conditions on `F'`, `F''`), hence
under **(H)** by `HypH.toN`. -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

/-- growth rate `γ(k,η)` for constant resistivity -/
def GrC (F : ℝ → ℝ) (k η : ℝ) : ℝ := growth (Gc F (Vof F) k η)

/-- `I = 2πΓ(3/4)/Γ(1/4)` -/
def Ifkr : ℝ := 2 * Real.pi * Real.Gamma (3/4) / Real.Gamma (1/4)

/-- `γ_F = (Δ'(k)/I)^{4/5} (kb)^{2/5} η^{3/5}` -/
def gFKR (F : ℝ → ℝ) (k η : ℝ) : ℝ := (DeltaP F k / Ifkr) ^ (4/5:ℝ) * (k * deriv F 0) ^ (2/5:ℝ) * η ^ (3/5:ℝ)

/-- `δ = (η/(kb))^{1/3}` -/
def delF (F : ℝ → ℝ) (k η : ℝ) : ℝ := (η / (k * deriv F 0)) ^ (1/3:ℝ)

/-- `μ = B²k/(b²δ)` -/
def muF (F : ℝ → ℝ) (B k η : ℝ) : ℝ := B ^ 2 * k / ((deriv F 0) ^ 2 * delF F k η)

/-- the level sets of `F` on `(0,∞)` are null -/
def LevF (F : ℝ → ℝ) : Prop := ∀ y : ℝ, volume {x : ℝ | 0 < x ∧ F x = y} = 0

/-- `H(λ)` of (1.7) is the function `Hd`, and `λ(μ)` is the unique solution of `H(λ) = μ` in `(0,1]` -/
theorem H_lam : (∀ l : ℝ, Hd l = -(16 / (Real.pi * l ^ (5/4:ℝ))) * (Real.Gamma ((l ^ (3/2:ℝ) + 5) / 4) / Real.Gamma ((l ^ (3/2:ℝ) - 1) / 4))) ∧
    Hd 1 = 0 ∧ StrictAntiOn Hd (Ioi 0) ∧ Tendsto Hd (𝓝[>] 0) atTop ∧
    ∀ μ : ℝ, 0 ≤ μ → 0 < lam μ ∧ lam μ ≤ 1 ∧ Hd (lam μ) = μ ∧ ∀ l, 0 < l → l ≤ 1 → Hd l = μ → l = lam μ :=
  ⟨fun _ => rfl, Hd_one, Hd_strictAnti, Hd_tendsto, fun μ hμ => ⟨(lam_spec hμ).1, (lam_spec hμ).2.1, (lam_spec hμ).2.2, fun l h0 h1 h => by
    rw [← h, lam_Hd h0 h1]⟩⟩

variable {c C : ℝ}

theorem Prof.gF_eq (P : Prof c C) {F : ℝ → ℝ} (hV : P.V = Vof F) (hb : P.b = deriv F 0) {k : ℝ} (hk : 0 < k) (η : ℝ) :
    gFKR F k η = gF P k η := by
  unfold gFKR gF
  rw [P.DeltaP_eq hV hk, hb]
  congr 3
  unfold Ifkr C0
  have h1 : Real.Gamma (3/4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2 : Real.Gamma (1/4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp

theorem FKR_growth_c (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {d0 : ℝ} (hd0 : 0 < d0) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) : ∃ M, 0 < M ∧ ∀ (P : Prof c C) (k η : ℝ), 0 < k → k ≤ kb → 0 < η → M * η ≤ k ^ 4 →
      d0 / k ≤ P.D k → (1 - ε) * gF P k η ≤ growth (Gc P.F P.V k η) ∧ growth (Gc P.F P.V k η) ≤ (1 + ε) * gF P k η := by
  obtain ⟨M, hM, h⟩ := FKR_c hc hC kb hkb hd0 hε hε1
  refine ⟨M, hM, fun P k η hk hkb' hη hMη hD => ?_⟩
  obtain ⟨γ, h1, h2, h3, h4⟩ := h P k η hk hkb' hη hMη hD
  have hg : 0 < gF P k η := gF_pos P hk hη (lt_of_lt_of_le (by positivity) hD)
  have hγ : 0 < γ := lt_of_lt_of_le (mul_pos (by linarith) hg) h1
  constructor
  · refine h1.trans (le_csSup ⟨4 * C ^ 2 / c * k, ?_⟩ ⟨γ, h3, by simpa using hγ, by simp⟩)
    rintro x ⟨z, hz, hz1, rfl⟩
    exact (Complex.re_le_norm z).trans (z_le_k P hk hη hz1 hz)
  · refine growth_le (by positivity) fun z hz hzr => ?_
    by_contra hh
    exact hzr (h4 z (le_of_lt (not_le.1 hh)))

namespace HypN

variable {F : ℝ → ℝ} {B : ℝ} (h : HypN F B)
include h

/-- **Theorem A (ii)**, unstable part, and **(iii)**: for `Δ'(k) > 0` and small `η` there is exactly one spectral point in `Re z > 0`;
it is a positive, algebraically simple eigenvalue. Requires null level sets (automatic under (H)). -/
theorem ThmA_ii (hL : LevF F) {k : ℝ} (hk : 0 < k) :
    (DeltaP F k < 0 → ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 → ∀ z : ℂ, 0 < z.re → z ∈ (Gc F (Vof F) k η).resolventSet) ∧
    (0 < DeltaP F k → ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 → ∃ γ : ℝ, 0 < γ ∧ IsSimpleEig (GcG F (Vof F) k η) γ ∧
      ∀ z : ℂ, 0 < z.re → (z ∉ (Gc F (Vof F) k η).resolventSet ↔ z = γ)) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, L, hL0, hLip⟩ := h.exists_prof
  have hlev : P.Lev := by unfold Prof.Lev; rw [p1]; exact hL
  rw [P.DeltaP_eq p3 hk]
  refine ⟨fun hD => ?_, fun hD => ?_⟩
  · obtain ⟨η0, h1, h2⟩ := stable_c P.c_pos P.C_ge P hlev hk le_rfl (d0 := -P.D k) (by linarith)
    refine ⟨η0, h1, fun η hη hη0 z hz => ?_⟩
    have := h2 k η z le_rfl le_rfl hη hη0 hz (by linarith)
    rw [p3, p1] at this; exact this
  · obtain ⟨η0, h1, h2⟩ := count_c P.c_pos P.C_ge P hlev hL0 hLip hk le_rfl (d0 := P.D k) (by linarith) one_pos
    refine ⟨η0, h1, fun η hη hη0 => ?_⟩
    obtain ⟨γ, g1, -, g2, g3⟩ := h2 k η le_rfl le_rfl hη hη0 le_rfl
    rw [p1, p3] at g2 g3
    exact ⟨γ, g1, g2, g3⟩

/-- **Theorem D (b)**, constant resistivity: `γ ∼ γ_F` for `η^{1/4} ≪ k ≤ k0`, `Δ'(k0) > 0`, along any filter. -/
theorem ThmD_b {ι : Type*} {l : Filter ι} {k η : ι → ℝ} (hk : ∀ᶠ i in l, 0 < k i) (hη : ∀ᶠ i in l, 0 < η i)
    {k0 : ℝ} (hk0 : 0 < k0) (hD : 0 < DeltaP F k0) (hkk : ∀ᶠ i in l, k i ≤ k0)
    (h1 : Tendsto (fun i => η i ^ (1/4:ℝ) / k i) l (𝓝 0)) :
    Tendsto (fun i => GrC F (k i) (η i) / gFKR F (k i) (η i)) l (𝓝 1) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  rw [P.DeltaP_eq p3 hk0] at hD
  obtain ⟨d0, hd0, hlow⟩ := kD_low P hk0 (by linarith)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM, hF⟩ := FKR_growth_c P.c_pos P.C_ge k0 hk0 hd0 (ε := min (ε / 2) (1 / 2)) (by positivity)
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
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
  obtain ⟨b1, b2⟩ := hF P (k i) (η i) a1 a3 a2 a5 a6
  have hg : 0 < gF P (k i) (η i) := gF_pos P a1 a2 (lt_of_lt_of_le (by positivity) a6)
  rw [GrC, ← p3, ← p1, p1, P.gF_eq p3 p4 a1, ← p1, Real.dist_eq, div_sub_one hg.ne', abs_div, abs_of_pos hg, div_lt_iff₀ hg]
  have a7 : min (ε / 2) (1 / 2) * gF P (k i) (η i) ≤ ε / 2 * gF P (k i) (η i) := by gcongr; exact min_le_left _ _
  have a8 : 0 < ε * gF P (k i) (η i) := by positivity
  rw [abs_lt]; constructor <;> linarith

/-- **Theorem A (iii)**, constant resistivity -/
theorem ThmA_iii {k : ℝ} (hk : 0 < k) (hD : 0 < DeltaP F k) :
    Tendsto (fun η => GrC F k η / gFKR F k η) (𝓝[>] 0) (𝓝 1) := by
  refine h.ThmD_b (Eventually.of_forall fun _ => hk) self_mem_nhdsWithin hk hD (Eventually.of_forall fun _ => le_rfl) ?_
  have : Tendsto (fun η : ℝ => η ^ (1/4:ℝ) / k) (𝓝 0) (𝓝 ((0:ℝ) ^ (1/4:ℝ) / k)) :=
    ((Real.continuousAt_rpow_const 0 (1/4:ℝ) (Or.inr (by norm_num))).tendsto).div_const k
  rw [Real.zero_rpow (by norm_num), zero_div] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **Theorem D (a)**, constant resistivity: `γ = (λ(μ)+o(1)) (kb)^{2/3} η^{1/3}` for `η ≪ k ≤ C₁η^{1/4}`, along any filter. -/
theorem ThmD_a {ι : Type*} {l : Filter ι} {k η : ι → ℝ} (hk : ∀ᶠ i in l, 0 < k i) (hη : ∀ᶠ i in l, 0 < η i)
    {C1 : ℝ} (h1 : Tendsto (fun i => η i / k i) l (𝓝 0)) (h2 : ∀ᶠ i in l, k i ≤ C1 * η i ^ (1/4:ℝ)) :
    Tendsto (fun i => GrC F (k i) (η i) / ((k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ)) - lam (muF F B (k i) (η i))) l (𝓝 0) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d0, hd0, hF⟩ := Da_const P.c_pos P.C_ge (C1 := (max C1 1) ^ 4) (by positivity) (half_pos hε)
  filter_upwards [hk, hη, h2, h1.eventually_lt_const hd0] with i a1 a2 a3 a4
  have a5 : k i ^ 4 ≤ (max C1 1) ^ 4 * η i := by
    have : k i ≤ max C1 1 * η i ^ (1/4:ℝ) := a3.trans (by gcongr; exact le_max_left _ _)
    have := pow_le_pow_left₀ a1.le this 4
    rw [mul_pow, ← Real.rpow_natCast (η i ^ (1/4:ℝ)), ← Real.rpow_mul a2.le] at this
    norm_num at this; exact this
  rw [div_lt_iff₀ a1] at a4
  have a6 := hF P (k i) (η i) a1 a2 a5 a4.le
  have e1 : muD P (k i) (η i) = muF F B (k i) (η i) := by unfold muD muF delF dl; rw [p4, p5]
  have hb := P.b_pos
  rw [e1, p3, p1, p4] at a6
  rw [p4] at hb
  have hs : 0 < (k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, GrC, div_sub' hs.ne', abs_div, abs_of_pos hs, div_lt_iff₀ hs, mul_comm (_ * _) (lam _)]
  have : 0 < ε * ((k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ)) := by positivity
  linarith

/-- **Theorem D (c)**, constant resistivity: `γ ∼ B k` if `k ≪ η`, `η` bounded. -/
theorem ThmD_c {ι : Type*} {l : Filter ι} {k η : ι → ℝ} (hk : ∀ᶠ i in l, 0 < k i) (hη : ∀ᶠ i in l, 0 < η i)
    (h0 : Tendsto η l (𝓝 0)) (h1 : Tendsto (fun i => k i / η i) l (𝓝 0)) :
    Tendsto (fun i => GrC F (k i) (η i) / (B * k i)) l (𝓝 1) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  have hB := h.B_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d0, hd0, hF⟩ := Dc_const P.c_pos P.C_ge (ε := ε / 2 * B) (by positivity)
  filter_upwards [hk, hη, h0.eventually_lt_const one_pos, h1.eventually_lt_const hd0] with i a1 a2 a3 a4
  rw [div_lt_iff₀ a2] at a4
  have a6 := hF P (k i) (η i) a1 a2 a3.le a4.le
  rw [p3, p1, p5] at a6
  have hs : 0 < B * k i := by positivity
  rw [Real.dist_eq, GrC, div_sub_one hs.ne', abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  have : 0 < ε * (B * k i) := by positivity
  linarith

/-- **Theorem D (c)**, `k ≍ η`: `γ = O(η)` -/
theorem ThmD_c' (C2 : ℝ) : ∃ K, ∀ k η : ℝ, 0 < k → 0 < η → k ≤ C2 * η → GrC F k η ≤ K * η := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  have := P.c_pos
  refine ⟨4 * C ^ 2 / c * C2, fun k η hk hη h2 => ?_⟩
  have := growth_c_le P hk hη
  rw [p3, p1] at this
  refine this.trans ?_
  rw [mul_assoc]; gcongr

/-- **Theorem D (d)**, constant resistivity: `γ = O(η^{3/5})` for `k` bounded away from zero; stability for `k² > max |V|` -/
theorem ThmD_d : (∀ ka > 0, ∃ K, ∃ η0 > 0, ∀ k η : ℝ, ka ≤ k → 0 < η → η ≤ η0 → GrC F k η ≤ K * η ^ (3/5:ℝ)) ∧
    ∀ k η v : ℝ, 0 < k → 0 < η → (∀ x, 0 ≤ x → |Vof F x| ≤ v) → v < k ^ 2 → ∀ z : ℂ, 0 < z.re → z ∈ (Gc F (Vof F) k η).resolventSet := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  refine ⟨fun ka hka => ?_, fun k η v hk hη hv hvk z hz => ?_⟩
  · obtain ⟨K, η0, -, h1, h2⟩ := Dd_const P.c_pos P.C_ge P hka
    refine ⟨K, η0, h1, fun k η a1 a2 a3 => ?_⟩
    have := h2 k η a1 a2 a3
    rw [p3, p1] at this; exact this
  · have := stable_large_k P hk hη hz ⟨v, hvk, by rw [p3]; exact hv⟩
    rw [p3, p1] at this; exact this

/-- **Theorem B**, constant resistivity -/
theorem ThmB {ε : ℝ} (hε : 0 < ε) : ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 →
    (∃ k0 > 0, ∀ k > 0, GrC F k η ≤ GrC F k0 η) ∧
    ∀ k0 > 0, (∀ k > 0, GrC F k η ≤ GrC F k0 η) →
      |GrC F k0 η - cS (deriv F 0) B * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ) ∧ |k0 - kapS (deriv F 0) B * η ^ (1/4:ℝ)| ≤ ε * η ^ (1/4:ℝ) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  have := ThmB_const P hε
  rw [p3, p1, p4, p5] at this; exact this

end HypN

end

end Tearing
