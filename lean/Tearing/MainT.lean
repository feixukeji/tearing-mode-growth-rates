import Tearing.MainC
import Tearing.LW4
import Tearing.E7e
import Tearing.Vtu
import Tearing.Vty
import Tearing.Num2
import Tearing.Tanh
import Tearing.ThmC

/-! # Main theorems in terms of the profile `F`, under hypothesis **(H)** -/

open MeasureTheory Set Filter Topology Asymptotics

namespace Tearing

noncomputable section

/-- profile of the transported resistivity, `r = F'/F'(0)` -/
def rF (F : ℝ → ℝ) (x : ℝ) : ℝ := deriv F x / deriv F 0

/-- growth rate `γ(k,η)` for transported resistivity -/
def GrT (F : ℝ → ℝ) (k η : ℝ) : ℝ := growth (Gt F (Vof F) (rF F) k η)

/-- `δ_v = (ην/(kb)²)^{1/6}` -/
def dVF (F : ℝ → ℝ) (k η ν : ℝ) : ℝ := (η * ν / (k * deriv F 0) ^ 2) ^ (1/6 : ℝ)
/-- `γ_V = (Δ'(k)/I_v)(kb)^{1/3} η^{5/6} ν^{-1/6}` -/
def gVF (F : ℝ → ℝ) (k η ν : ℝ) : ℝ := DeltaP F k / Iv * (k * deriv F 0) ^ (1/3 : ℝ) * η ^ (5/6 : ℝ) * ν ^ (-(1/6) : ℝ)

variable {c C : ℝ}

theorem Prof.r_eq (P : Prof c C) {F : ℝ → ℝ} (h1 : P.F1 = deriv F) (h2 : P.b = deriv F 0) : P.r = rF F := by
  funext x; unfold Prof.r rF; rw [h1, h2]

/-- common step: a two-sided estimate `|γ - g| ≤ ε' g`-type statement gives a limit of quotients -/
theorem ratio_lim {ι : Type*} {l : Filter ι} {a g : ι → ℝ}
    (h : ∀ ε > 0, ε < 1 → ∀ᶠ i in l, 0 < g i ∧ (1 - ε) * g i ≤ a i ∧ a i ≤ (1 + ε) * g i) : Tendsto (fun i => a i / g i) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (min (ε / 2) (1 / 2)) (by positivity) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))] with i ⟨h1, h2, h3⟩
  rw [Real.dist_eq, div_sub_one h1.ne', abs_div, abs_of_pos h1, div_lt_iff₀ h1]
  have a7 : min (ε / 2) (1 / 2) * g i ≤ ε / 2 * g i := by gcongr; exact min_le_left _ _
  have a8 : 0 < ε * g i := by positivity
  rw [abs_lt]; constructor <;> linarith

theorem small_quarter {k η M : ℝ} (hk : 0 < k) (hη : 0 < η) (hM : 0 < M) (h : η ^ (1/4:ℝ) / k < (1 / M) ^ (1/4:ℝ)) : M * η ≤ k ^ 4 := by
  rw [div_lt_iff₀ hk] at h
  have := pow_le_pow_left₀ (by positivity) h.le 4
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((1 / M) ^ (1/4:ℝ)), ← Real.rpow_mul hη.le, ← Real.rpow_mul (by positivity)] at this
  norm_num at this
  calc M * η ≤ M * (M⁻¹ * k ^ 4) := by gcongr
    _ = _ := by field_simp

namespace HypN

variable {F : ℝ → ℝ} {B : ℝ} (h : HypN F B)
include h

/-- **Theorem D (e)**, first part: if `V(0) > 0`, constant resistivity is stable at and beyond `k_c`, uniformly for small `η`. -/
theorem ThmD_e1 (hL : LevF F) (hV0 : 0 < Vof F 0) {ka : ℝ} (hka : 0 < ka) (hD : DeltaP F ka = 0) :
    ∃ η0 > 0, ∀ k η : ℝ, ka ≤ k → 0 < η → η ≤ η0 →
      (∀ z : ℂ, 0 < z.re → z ∈ (Gc F (Vof F) k η).resolventSet) ∧ GrC F k η = 0 := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, L, hL0, hLip⟩ := h.exists_prof
  have hlev : P.Lev := by unfold Prof.Lev; rw [p1]; exact hL
  rw [P.DeltaP_eq p3 hka] at hD
  obtain ⟨η0, h1, h2⟩ := stable_marginal P.c_pos P.C_ge P hlev hL0 hLip (by rw [p3]; exact hV0) hka (fun k hk => by
    have := P.D_strictAnti.antitoneOn hka (hka.trans_le hk) hk; linarith)
  rw [p3, p1] at h2
  exact ⟨η0, h1, fun k η a1 a2 a3 => ⟨fun z hz => h2 k η z a1 a2 a3 hz, growth_empty _ fun z hz => h2 k η z a1 a2 a3 hz⟩⟩

/-- **Theorem E**, constant resistivity, along any filter -/
theorem ThmE_const {k : ℝ} (hk : 0 < k) (hD : 0 < DeltaP F k) {ι : Type*} {l : Filter ι} {η ν : ι → ℝ}
    (hη : ∀ᶠ i in l, 0 < η i) (hν : ∀ᶠ i in l, 0 < ν i) (h1 : Tendsto (fun i => dVF F k (η i) (ν i)) l (𝓝 0))
    (h2 : Tendsto (fun i => η i * dVF F k (η i) (ν i) / ν i) l (𝓝 0)) :
    Tendsto (fun i => growth (GcV F (Vof F) k (η i) (ν i)) / gVF F k (η i) (ν i)) l (𝓝 1) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  have e2 : ∀ η ν, dV P k η ν = dVF F k η ν := fun η ν => by unfold dV dVF; rw [p4]
  have e3 : ∀ η ν, gV P k η ν = gVF F k η ν := fun η ν => by unfold gV gVF; rw [p4, P.DeltaP_eq p3 hk]
  have hD' := hD
  rw [P.DeltaP_eq p3 hk] at hD'
  refine ratio_lim fun ε hε hε1 => ?_
  obtain ⟨d0, hd0, hF⟩ := ThmE_c P hk (by linarith) hε hε1
  filter_upwards [hη, hν, h1.eventually_lt_const hd0, h2.eventually_lt_const hd0] with i a1 a2 a3 a4
  obtain ⟨-, -, b1, b2⟩ := hF (η i) (ν i) a1 a2 (by rw [e2]; exact a3.le) (by rw [e2]; exact a4.le)
  rw [e3, p3, p1] at b1 b2
  have hb := h.b_pos
  have hI : 0 < Iv := by have := Cv_pos; unfold Cv at this; linarith
  exact ⟨by unfold gVF; positivity, b1, b2⟩

end HypN

theorem HypH.lev {F : ℝ → ℝ} {B : ℝ} (h : HypH F B) : LevF F := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, hP, -⟩ := h.exists_prof
  have := hP.lev; unfold Prof.Lev at this; rw [p1] at this; exact this

namespace HypH

variable {F : ℝ → ℝ} {B : ℝ} (h : HypH F B)
include h

/-- **Theorem A (i)** (Barston), transported resistivity, any `η > 0` -/
theorem ThmA_i {k η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    (DeltaP F k ≤ 0 → ∀ z : ℂ, 0 < z.re → z ∈ (Gt F (Vof F) (rF F) k η).resolventSet) ∧
    (0 < DeltaP F k → ∃ γ : ℝ, 0 < γ ∧ IsSimpleEig (GtG F (Vof F) (rF F) k η) γ ∧
      ∀ z : ℂ, 0 < z.re → (z ∉ (Gt F (Vof F) (rF F) k η).resolventSet ↔ z = γ)) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, hP, -⟩ := h.exists_prof
  rw [P.DeltaP_eq p3 hk]
  obtain ⟨a1, a2⟩ := barston P hP hk hη
  rw [P.r_eq p2 p4, p3, p1] at a1 a2
  refine ⟨fun hD => a1 (by linarith), fun hD => ?_⟩
  obtain ⟨γ, b1, -, b2, b3⟩ := a2 (by linarith)
  exact ⟨γ, b1, b2, b3⟩

/-- **Theorem D (b)**, transported resistivity -/
theorem ThmD_b_t {ι : Type*} {l : Filter ι} {k η : ι → ℝ} (hk : ∀ᶠ i in l, 0 < k i) (hη : ∀ᶠ i in l, 0 < η i)
    {k0 : ℝ} (hk0 : 0 < k0) (hD : 0 < DeltaP F k0) (hkk : ∀ᶠ i in l, k i ≤ k0)
    (h1 : Tendsto (fun i => η i ^ (1/4:ℝ) / k i) l (𝓝 0)) :
    Tendsto (fun i => GrT F (k i) (η i) / gFKR F (k i) (η i)) l (𝓝 1) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, hP, -⟩ := h.exists_prof
  rw [P.DeltaP_eq p3 hk0] at hD
  obtain ⟨d0, hd0, hlow⟩ := kD_low P hk0 (by linarith)
  refine ratio_lim fun ε hε hε1 => ?_
  obtain ⟨M, hM, hF⟩ := FKR_t P.c_pos P.C_ge k0 hk0 hd0 hε hε1
  filter_upwards [hk, hη, hkk, h1.eventually_lt_const (show 0 < (1 / M) ^ (1/4:ℝ) by positivity)] with i a1 a2 a3 a4
  have a6 := hlow (k i) a1 a3
  obtain ⟨b1, b2⟩ := hF P hP (k i) (η i) a1 a3 a2 (small_quarter a1 a2 hM a4) a6
  have hg : 0 < gF P (k i) (η i) := gF_pos P a1 a2 (lt_of_lt_of_le (by positivity) a6)
  rw [P.gF_eq p3 p4 a1]
  rw [P.r_eq p2 p4] at b1 b2
  have e : GrT F (k i) (η i) = growth (Gt P.F P.V (rF F) (k i) (η i)) := by rw [p1, p3]; rfl
  rw [e]
  exact ⟨hg, b1, b2⟩

/-- **Theorem A (iii)**, transported resistivity -/
theorem ThmA_iii_t {k : ℝ} (hk : 0 < k) (hD : 0 < DeltaP F k) :
    Tendsto (fun η => GrT F k η / gFKR F k η) (𝓝[>] 0) (𝓝 1) := by
  refine h.ThmD_b_t (Eventually.of_forall fun _ => hk) self_mem_nhdsWithin hk hD (Eventually.of_forall fun _ => le_rfl) ?_
  have : Tendsto (fun η : ℝ => η ^ (1/4:ℝ) / k) (𝓝 0) (𝓝 ((0:ℝ) ^ (1/4:ℝ) / k)) :=
    ((Real.continuousAt_rpow_const 0 (1/4:ℝ) (Or.inr (by norm_num))).tendsto).div_const k
  rw [Real.zero_rpow (by norm_num), zero_div] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **Theorem D (a)**, transported resistivity -/
theorem ThmD_a_t {ι : Type*} {l : Filter ι} {k η : ι → ℝ} (hk : ∀ᶠ i in l, 0 < k i) (hη : ∀ᶠ i in l, 0 < η i)
    {C1 : ℝ} (h1 : Tendsto (fun i => η i / k i) l (𝓝 0)) (h2 : ∀ᶠ i in l, k i ≤ C1 * η i ^ (1/4:ℝ)) :
    Tendsto (fun i => GrT F (k i) (η i) / ((k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ)) - lam (muF F B (k i) (η i))) l (𝓝 0) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, hP, -⟩ := h.exists_prof
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d0, hd0, hF⟩ := Da_transp P.c_pos P.C_ge (C1 := (max C1 1) ^ 4) (by positivity) (half_pos hε)
  filter_upwards [hk, hη, h2, h1.eventually_lt_const hd0] with i a1 a2 a3 a4
  have a5 : k i ^ 4 ≤ (max C1 1) ^ 4 * η i := by
    have : k i ≤ max C1 1 * η i ^ (1/4:ℝ) := a3.trans (by gcongr; exact le_max_left _ _)
    have := pow_le_pow_left₀ a1.le this 4
    rw [mul_pow, ← Real.rpow_natCast (η i ^ (1/4:ℝ)), ← Real.rpow_mul a2.le] at this
    norm_num at this; exact this
  rw [div_lt_iff₀ a1] at a4
  have a6 := hF P hP (k i) (η i) a1 a2 a5 a4.le
  have e1 : muD P (k i) (η i) = muF F B (k i) (η i) := by unfold muD muF delF dl; rw [p4, p5]
  have hb := P.b_pos
  rw [e1, P.r_eq p2 p4, p3, p1, p4] at a6
  rw [p4] at hb
  have hs : 0 < (k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, GrT, div_sub' hs.ne', abs_div, abs_of_pos hs, div_lt_iff₀ hs, mul_comm (_ * _) (lam _)]
  have : 0 < ε * ((k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ)) := by positivity
  linarith

/-- **Theorem D (c)**, transported resistivity -/
theorem ThmD_c_t {ι : Type*} {l : Filter ι} {k η : ι → ℝ} (hk : ∀ᶠ i in l, 0 < k i) (hη : ∀ᶠ i in l, 0 < η i)
    (h0 : Tendsto η l (𝓝 0)) (h1 : Tendsto (fun i => k i / η i) l (𝓝 0)) :
    Tendsto (fun i => GrT F (k i) (η i) / ((deriv F 0 / B * ∫ x in Ioi (0:ℝ), deriv F x ^ 2) ^ (1/3:ℝ) * (k i ^ 2 * η i) ^ (1/3:ℝ))) l (𝓝 1) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, hP, -⟩ := h.exists_prof
  have hB := h.B_pos
  have eom : P.om = (deriv F 0 / B * ∫ x in Ioi (0:ℝ), deriv F x ^ 2) ^ (1/3:ℝ) := by unfold Prof.om Prof.I2; rw [p2, p4, p5]
  have hom : 0 < P.om := by
    have h2 : 0 < P.I2 := by
      have hc := P.F1_cont
      have hp := hP.F1_pos
      have hi : IntegrableOn (fun x => P.F1 x ^ 2) (Ioi 0) := by
        have := (P.F1_int.mul_const C)
        refine Integrable.mono' this (hc.pow 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
        have h1 := P.F1_dec x (le_of_lt hx)
        have h2 := hp x (le_of_lt hx)
        rw [abs_of_pos h2] at h1
        have h3 : Real.exp (-(c * x)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_pos P.c_pos (show 0 < x from hx); linarith)
        have h4 : P.F1 x ≤ C := h1.trans (mul_le_of_le_one_right P.C_pos.le h3)
        rw [Real.norm_of_nonneg (by positivity), sq]; gcongr
      unfold Prof.I2
      refine (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) hi).2 ?_
      have : Function.support (fun x => P.F1 x ^ 2) ∩ Ioi 0 = Ioi 0 := by
        rw [inter_eq_right]; intro x hx; exact pow_ne_zero 2 (hp x (le_of_lt hx)).ne'
      rw [this]; simp
    have := P.b_pos; have := P.B_pos
    unfold Prof.om; positivity
  rw [← eom, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d0, hd0, hF⟩ := Dc_transp P.c_pos P.C_ge (ε := ε / 2 * P.om) (by positivity)
  filter_upwards [hk, hη, h0.eventually_lt_const one_pos, h1.eventually_lt_const hd0] with i a1 a2 a3 a4
  rw [div_lt_iff₀ a2] at a4
  have a6 := hF P hP (k i) (η i) a1 a2 a3.le a4.le
  rw [P.r_eq p2 p4] at a6
  have e : GrT F (k i) (η i) = growth (Gt P.F P.V (rF F) (k i) (η i)) := by rw [p1, p3]; rfl
  have hs : 0 < P.om * (k i ^ 2 * η i) ^ (1/3:ℝ) := by positivity
  rw [Real.dist_eq, e, div_sub_one hs.ne', abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  have : 0 < ε * (P.om * (k i ^ 2 * η i) ^ (1/3:ℝ)) := by positivity
  linarith

/-- **Theorem D (c)**, `k ≍ η`, transported resistivity -/
theorem ThmD_c'_t (C2 : ℝ) : ∃ K, ∀ k η : ℝ, 0 < k → 0 < η → k ≤ C2 * η → GrT F k η ≤ K * η := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, hP, -⟩ := h.exists_prof
  obtain ⟨K, hK, hF⟩ := growth_t_le P.c_pos P.C_ge
  refine ⟨K * (C2 + 1), fun k η hk hη h2 => ?_⟩
  have := hF P hP k η hk hη
  rw [P.r_eq p2 p4, p3, p1] at this
  refine this.trans ?_
  rw [mul_assoc]; gcongr; linarith

/-- **Theorem D (d)**, transported resistivity: `γ = O(η^{3/5})` for `k` bounded away from zero, stability for `k ≥ k_c` -/
theorem ThmD_d_t : (∀ ka > 0, ∃ K, ∃ η0 > 0, ∀ k η : ℝ, ka ≤ k → 0 < η → η ≤ η0 → GrT F k η ≤ K * η ^ (3/5:ℝ)) ∧
    ∀ k η : ℝ, 0 < k → 0 < η → DeltaP F k ≤ 0 → GrT F k η = 0 := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, hP, -⟩ := h.exists_prof
  refine ⟨fun ka hka => ?_, fun k η hk hη hD => growth_empty _ ((h.ThmA_i hk hη).1 hD)⟩
  obtain ⟨K, M, hK, hM, hF⟩ := large_t P.c_pos P.C_ge
  refine ⟨K * ka ^ (-(2/5):ℝ), ka ^ 4 / M, by positivity, fun k η a1 a2 a3 => ?_⟩
  have hk : 0 < k := hka.trans_le a1
  have := hF P hP k η hk a2 (by
    rw [le_div_iff₀' hM] at a3; exact a3.trans (by gcongr))
  rw [P.r_eq p2 p4, p3, p1] at this
  refine this.trans ?_
  rw [mul_assoc]
  have : k ^ (-(2/5):ℝ) ≤ ka ^ (-(2/5):ℝ) := Real.rpow_le_rpow_of_nonpos hka a1 (by norm_num)
  gcongr

/-- **Theorem B**, transported resistivity -/
theorem ThmB_t {ε : ℝ} (hε : 0 < ε) : ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 →
    (∃ k0 > 0, ∀ k > 0, GrT F k η ≤ GrT F k0 η) ∧
    ∀ k0 > 0, (∀ k > 0, GrT F k η ≤ GrT F k0 η) →
      |GrT F k0 η - cS (deriv F 0) B * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ) ∧ |k0 - kapS (deriv F 0) B * η ^ (1/4:ℝ)| ≤ ε * η ^ (1/4:ℝ) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, hP, -⟩ := h.exists_prof
  have := ThmB_transp P hP hε
  rw [P.r_eq p2 p4, p3, p1, p4, p5] at this; exact this

/-- **Proposition 3.7** and **Theorem D (e)**, second part: `V = O(x⁴)`, `V''` exponentially decaying, `k = k_c`. With
`N_* = ∫₀^∞ (Ve/F) L(e/F) dx < 0`, `Z_* = (-N_* √(k_c b)/(k_c² C₀))⁴`, there is a simple positive eigenvalue `Z_* η⁷ (1+o(1))`, and at
nearby wavenumbers (on both sides of `k_c`) positive spectrum persists. -/
theorem Prop37 (hO : Vof F =O[𝓝 0] fun x => x ^ 4)
    (h2 : ∃ K c0 : ℝ, 0 < c0 ∧ ∀ x > 0, |deriv (deriv (Vof F)) x| ≤ K * Real.exp (-c0 * x))
    {k : ℝ} (hk : 0 < k) (hD : DeltaP F k = 0) {e e1 : ℝ → ℝ} (he : IsOuter F k e e1) :
    let N := ∫ x in Ioi (0:ℝ), Vof F x * e x / F x * (k ^ 2 * (e x / F x) - deriv (deriv (fun y => e y / F y)) x)
    N < 0 ∧ ∀ ε > 0, ∃ η0 > 0, ∀ η : ℝ, 0 < η → η ≤ η0 →
      (∃ γ : ℝ, 0 < γ ∧ |γ - (-N * √(k * deriv F 0) / (k ^ 2 * C0)) ^ 4 * η ^ 7| ≤ ε * η ^ 7 ∧
        (γ:ℂ) ∉ (Gc F (Vof F) k η).resolventSet ∧ IsSimpleEig (GcG F (Vof F) k η) γ) ∧
      ∀ᶠ k' in 𝓝 k, ∃ γ : ℝ, 0 < γ ∧ (γ:ℂ) ∉ (Gc F (Vof F) k' η).resolventSet := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, hP, -⟩ := h.exists_prof
  intro N
  have hN : N = Nst P k := by
    simp only [N]; unfold Nst; rw [p1, p3]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hu := (he.unique P p3 hk).2
    have e0 : (fun y => e y / F y) =ᶠ[𝓝 x] fun y => P.er k y / F y := by
      filter_upwards [Ioi_mem_nhds (show (0:ℝ) < x from hx)] with y hy; rw [hu y (le_of_lt hy)]
    rw [hu x (le_of_lt hx), e0.deriv.deriv_eq]
  rw [P.DeltaP_eq p3 hk] at hD
  have := prop37 h hO h2 P p1 p3 hP hk (by linarith)
  rw [← hN, p3, p1, p4] at this
  exact this

/-- **Theorem E**, transported resistivity, along any filter; and the count for all `η, ν > 0` -/
theorem ThmE_transp {k : ℝ} (hk : 0 < k) : (0 < DeltaP F k → ∀ {ι : Type} {l : Filter ι} {η ν : ι → ℝ},
      (∀ᶠ i in l, 0 < η i) → (∀ᶠ i in l, 0 < ν i) → Tendsto (fun i => dVF F k (η i) (ν i)) l (𝓝 0) →
      Tendsto (fun i => η i * dVF F k (η i) (ν i) / ν i) l (𝓝 0) →
      Tendsto (fun i => growth (GtV F (Vof F) (rF F) k (η i) (ν i)) / gVF F k (η i) (ν i)) l (𝓝 1)) ∧
    ∀ η ν : ℝ, 0 < η → 0 < ν →
      (DeltaP F k ≤ 0 → ∀ z : ℂ, 0 < z.re → z ∈ (GtV F (Vof F) (rF F) k η ν).resolventSet) ∧
      (0 < DeltaP F k → ∃ γ : ℝ, 0 < γ ∧ IsSimpleEig (GtVG F (Vof F) (rF F) k η ν) γ ∧
        ∀ z : ℂ, 0 < z.re → (z ∉ (GtV F (Vof F) (rF F) k η ν).resolventSet ↔ z = γ)) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, hP, -⟩ := h.exists_prof
  have e2 : ∀ η ν, dV P k η ν = dVF F k η ν := fun η ν => by unfold dV dVF; rw [p4]
  have e3 : ∀ η ν, gV P k η ν = gVF F k η ν := fun η ν => by unfold gV gVF; rw [p4, P.DeltaP_eq p3 hk]
  constructor
  · intro hD ι l η ν hη hν h1 h2
    have hD' := hD
    rw [P.DeltaP_eq p3 hk] at hD'
    refine ratio_lim fun ε hε hε1 => ?_
    obtain ⟨d0, hd0, hF⟩ := ThmE_t P hk hP (by linarith) hε hε1
    filter_upwards [hη, hν, h1.eventually_lt_const hd0, h2.eventually_lt_const hd0] with i a1 a2 a3 a4
    obtain ⟨b1, b2⟩ := hF (η i) (ν i) a1 a2 (by rw [e2]; exact a3.le) (by rw [e2]; exact a4.le)
    rw [e3, P.r_eq p2 p4, p3, p1] at b1 b2
    have hb := h.toN.b_pos
    have hI : 0 < Iv := by have := Cv_pos; unfold Cv at this; linarith
    exact ⟨by unfold gVF; positivity, b1, b2⟩
  · intro η ν hη hν
    obtain ⟨a1, a2⟩ := barstonV P hP hk hη hν
    rw [P.r_eq p2 p4, p3, p1] at a1 a2
    rw [P.DeltaP_eq p3 hk]
    refine ⟨fun hD => a1 (by linarith), fun hD => ?_⟩
    obtain ⟨γ, b1, -, b2, b3⟩ := a2 (by linarith)
    exact ⟨γ, b1, b2, b3⟩

end HypH

/-- **Theorem B**, the constants for `F = tanh x` (six decimals, rounded) -/
theorem ThmB_tanh : HypH Real.tanh 1 ∧ deriv Real.tanh 0 = 1 ∧
    |lamS - 0.508169| < 5e-7 ∧ |kapS 1 1 - 1.359053| < 5e-7 ∧ |cS 1 1 - 0.623494| < 5e-7 :=
  ⟨tanh_HypH, tanh_b, tanh_constants⟩

end

end Tearing
