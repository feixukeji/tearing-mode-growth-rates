import Tearing.Supp
import Tearing.Num3
import Tearing.ThmF

/-! # The main theorems of the paper, collected

Each theorem below assembles the parts of one numbered theorem of "The fastest tearing mode of a resistive current sheet".
`HypH F B` is hypothesis (H) with `B = B_∞`; `b = F'(0) = deriv F 0`; `GrC F k η`, `GrT F k η` are the growth rates `γ(k,η)` for constant and for
transported resistivity; `DeltaP F k = Δ'(k)`; `gFKR = γ_F`; `Hd = H`; `lamS, kapS b B, cS b B` are `λ_*, κ_*, c_*`; `∼`, `≪`, `o(1)` are expressed by limits
along an arbitrary filter ("any sequence"). -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

variable {F : ℝ → ℝ} {B : ℝ}

/-- **Theorem A** (`thm:fixed`) -/
theorem TheoremA (h : HypH F B) {k : ℝ} (hk : 0 < k) :
    -- (i) transported resistivity, any `η > 0`
    (∀ η > 0, (DeltaP F k ≤ 0 → ∀ z : ℂ, 0 < z.re → z ∈ (Gt F (Vof F) (rF F) k η).resolventSet) ∧
      (0 < DeltaP F k → ∃ γ : ℝ, 0 < γ ∧ IsSimpleEig (GtG F (Vof F) (rF F) k η) γ ∧
        ∀ z : ℂ, 0 < z.re → (z ∉ (Gt F (Vof F) (rF F) k η).resolventSet ↔ z = γ))) ∧
    -- (ii) constant resistivity, small `η`
    (DeltaP F k < 0 → ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 → ∀ z : ℂ, 0 < z.re → z ∈ (Gc F (Vof F) k η).resolventSet) ∧
    (0 < DeltaP F k → ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 → ∃ γ : ℝ, 0 < γ ∧ IsSimpleEig (GcG F (Vof F) k η) γ ∧
      ∀ z : ℂ, 0 < z.re → (z ∉ (Gc F (Vof F) k η).resolventSet ↔ z = γ)) ∧
    -- (iii) both models
    (0 < DeltaP F k → Tendsto (fun η => GrC F k η / gFKR F k η) (𝓝[>] 0) (𝓝 1) ∧ Tendsto (fun η => GrT F k η / gFKR F k η) (𝓝[>] 0) (𝓝 1)) :=
  ⟨fun _ hη => h.ThmA_i hk hη, (h.toN.ThmA_ii h.lev hk).1, (h.toN.ThmA_ii h.lev hk).2, fun hD => ⟨h.toN.ThmA_iii hk hD, h.ThmA_iii_t hk hD⟩⟩

/-- the definitions (1.7)-(1.9) of `H`, `λ_*`, `κ_*`, `c_*` -/
theorem constants_def (b B : ℝ) :
    (∀ l : ℝ, Hd l = -(16 / (Real.pi * l ^ (5/4:ℝ))) * (Real.Gamma ((l ^ (3/2:ℝ) + 5) / 4) / Real.Gamma ((l ^ (3/2:ℝ) - 1) / 4))) ∧
    Hd 1 = 0 ∧ StrictAntiOn Hd (Ioi 0) ∧ Tendsto Hd (𝓝[>] 0) atTop ∧
    (0 < lamS ∧ lamS < 1 ∧ ∀ l : ℝ, 0 < l → l < 1 →
      (2 / l ^ (3/2:ℝ) - 4 / (1 - l ^ (3/2:ℝ)) + deriv Real.Gamma ((l ^ (3/2:ℝ) + 5) / 4) / Real.Gamma ((l ^ (3/2:ℝ) + 5) / 4)
        - deriv Real.Gamma ((l ^ (3/2:ℝ) + 3) / 4) / Real.Gamma ((l ^ (3/2:ℝ) + 3) / 4) = 0 ↔ l = lamS)) ∧
    kapS b B = b ^ (5/4:ℝ) * B ^ (-(3/2):ℝ) * Hd lamS ^ (3/4:ℝ) ∧ cS b B = lamS * (b * kapS b B) ^ (2/3:ℝ) := by
  refine ⟨fun _ => rfl, Hd_one, Hd_strictAnti, Hd_tendsto, ⟨lamS_mem.1, lamS_mem.2, fun l h0 h1 => ⟨fun h => ?_, fun h => ?_⟩⟩, rfl, rfl⟩
  · exact lamS_exists.unique ⟨⟨h0, h1⟩, h⟩ ⟨lamS_mem, lamS_eq⟩
  · rw [h]; exact lamS_eq

/-- **Theorem B** (`thm:max`) -/
theorem TheoremB (h : HypH F B) {ε : ℝ} (hε : 0 < ε) : ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 → ∀ γ ∈ ({GrC F, GrT F} : Set (ℝ → ℝ → ℝ)),
    -- the maximum is attained
    (∃ k0 > 0, ∀ k > 0, γ k η ≤ γ k0 η) ∧
    -- every maximizing wavenumber
    ∀ k0 > 0, (∀ k > 0, γ k η ≤ γ k0 η) →
      |γ k0 η - cS (deriv F 0) B * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ) ∧ |k0 - kapS (deriv F 0) B * η ^ (1/4:ℝ)| ≤ ε * η ^ (1/4:ℝ) := by
  obtain ⟨η1, h1, a⟩ := h.toN.ThmB hε
  obtain ⟨η2, h2, b⟩ := h.ThmB_t hε
  refine ⟨min η1 η2, lt_min h1 h2, fun η hη hη0 γ hγ => ?_⟩
  rcases hγ with rfl | rfl
  · exact a η hη (hη0.trans (min_le_left _ _))
  · exact b η hη (hη0.trans (min_le_right _ _))

/-- **Theorem B**, last sentence: the constants for `F = tanh x`, rounded to six decimals -/
theorem TheoremB_tanh : HypH Real.tanh 1 ∧ deriv Real.tanh 0 = 1 ∧
    |lamS - 0.508169| < 5e-7 ∧ |kapS 1 1 - 1.359053| < 5e-7 ∧ |cS 1 1 - 0.623494| < 5e-7 := ThmB_tanh

/-- **Corollary 1.1** (`cor:SP`) -/
theorem Corollary1_1 (h : HypH F B) {ε : ℝ} (hε : 0 < ε) : ∃ S0 > 0, ∀ S ≥ S0, ∀ L0 > 0, ∀ vA > 0, ∀ g ∈ ({GrC F, GrT F} : Set (ℝ → ℝ → ℝ)),
      let d := L0 * S ^ (-(1/2):ℝ)
      let τA := L0 / vA
      let η := (L0 * vA / S) / (d * vA)
      let γ : ℝ → ℝ := fun k => vA / d * g (k * d) η
      (∃ k0 > 0, ∀ k > 0, γ k ≤ γ k0) ∧ ∀ k0 > 0, (∀ k > 0, γ k ≤ γ k0) →
        |γ k0 * τA - cS (deriv F 0) B * S ^ (1/4:ℝ)| ≤ ε * S ^ (1/4:ℝ) ∧ |k0 * L0 - kapS (deriv F 0) B * S ^ (3/8:ℝ)| ≤ ε * S ^ (3/8:ℝ) := by
  obtain ⟨S1, h1, a⟩ := h.toN.Cor11_c hε
  obtain ⟨S2, h2, b⟩ := h.Cor11_t hε
  refine ⟨max S1 S2, lt_max_of_lt_left h1, fun S hS L0 hL vA hv g hg => ?_⟩
  rcases hg with rfl | rfl
  · exact a S ((le_max_left _ _).trans hS) L0 hL vA hv
  · exact b S ((le_max_right _ _).trans hS) L0 hL vA hv

/-- **Theorem C** (`thm:diffusion`). `heat σ F = e^{σ∂²}F`; `phN k U = ‖U‖_ph`; `(U t, W t)` in the graph means `U t ∈ D(G)`, `W t = G(t) U t`. -/
theorem TheoremC (h : HypH F B) {ε : ℝ} (hε : 0 < ε) : ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 →
    let k := kapS (deriv F 0) B * η ^ (1/4:ℝ)
    let T := η ^ (-(1/2):ℝ) * |Real.log (η ^ (1/4:ℝ))| ^ (1/2:ℝ)
    let g := fun t => growth (Gc (heat (η * t) F) (Vof (heat (η * t) F)) k η)
    (∀ t ∈ Icc 0 T, |g t - cS (deriv F 0) B * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ)) ∧ IntervalIntegrable g volume 0 T ∧
    ∃ U W : ℝ → H1 × H10, ContinuousOn W (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (U t, W t) ∈ GcG (heat (η * t) F) (Vof (heat (η * t) F)) k η ∧ HasDerivWithinAt U (W t) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, 0 < phN k (U t) ∧ |Real.log (phN k (U t) / phN k (U 0)) - ∫ s in (0:ℝ)..t, g s| ≤ ε * η ^ (1/2:ℝ) * t :=
  h.toN.ThmC hε

section D

variable {ι : Type*} {l : Filter ι} {k η : ι → ℝ}

/-- **Theorem D (a)** (`thm:all`); `muF F B k η = B²k/(b²δ)`, `δ = (η/(kb))^{1/3}`, and `lam μ` is the solution of `H(λ) = μ` in `(0,1]` (`H_lam`) -/
theorem TheoremD_a (h : HypH F B) (hk : ∀ᶠ i in l, 0 < k i) (hη : ∀ᶠ i in l, 0 < η i) (h1 : Tendsto (fun i => η i / k i) l (𝓝 0)) :
    (∀ C1 : ℝ, (∀ᶠ i in l, k i ≤ C1 * η i ^ (1/4:ℝ)) →
      Tendsto (fun i => GrC F (k i) (η i) / ((k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ)) - lam (muF F B (k i) (η i))) l (𝓝 0) ∧
      Tendsto (fun i => GrT F (k i) (η i) / ((k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ)) - lam (muF F B (k i) (η i))) l (𝓝 0)) ∧
    (Tendsto (fun i => k i / η i ^ (1/4:ℝ)) l (𝓝 0) →
      Tendsto (fun i => GrC F (k i) (η i) / ((k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ))) l (𝓝 1) ∧
      Tendsto (fun i => GrT F (k i) (η i) / ((k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ))) l (𝓝 1)) :=
  ⟨fun _ h2 => ⟨h.toN.ThmD_a hk hη h1 h2, h.ThmD_a_t hk hη h1 h2⟩, fun h2 => ⟨h.toN.ThmD_a' hk hη h1 h2, h.ThmD_a_t' hk hη h1 h2⟩⟩

/-- **Theorem D (b)**; `Δ'(k0) > 0` is `k0 < k_c` -/
theorem TheoremD_b (h : HypH F B) (hk : ∀ᶠ i in l, 0 < k i) (hη : ∀ᶠ i in l, 0 < η i)
    {k0 : ℝ} (hk0 : 0 < k0) (hD : 0 < DeltaP F k0) (hkk : ∀ᶠ i in l, k i ≤ k0) (h1 : Tendsto (fun i => η i ^ (1/4:ℝ) / k i) l (𝓝 0)) :
    Tendsto (fun i => GrC F (k i) (η i) / gFKR F (k i) (η i)) l (𝓝 1) ∧ Tendsto (fun i => GrT F (k i) (η i) / gFKR F (k i) (η i)) l (𝓝 1) :=
  ⟨h.toN.ThmD_b hk hη hk0 hD hkk h1, h.ThmD_b_t hk hη hk0 hD hkk h1⟩

/-- **Theorem D (c)** -/
theorem TheoremD_c (h : HypH F B) :
    ((∀ᶠ i in l, 0 < k i) → (∀ᶠ i in l, 0 < η i) → Tendsto η l (𝓝 0) → Tendsto (fun i => k i / η i) l (𝓝 0) →
      Tendsto (fun i => GrC F (k i) (η i) / (B * k i)) l (𝓝 1) ∧
      Tendsto (fun i => GrT F (k i) (η i) / ((deriv F 0 / B * ∫ x in Ioi (0:ℝ), deriv F x ^ 2) ^ (1/3:ℝ) * (k i ^ 2 * η i) ^ (1/3:ℝ))) l (𝓝 1)) ∧
    ∀ C2 : ℝ, ∃ K, ∀ k η : ℝ, 0 < k → 0 < η → k ≤ C2 * η → GrC F k η ≤ K * η ∧ GrT F k η ≤ K * η := by
  refine ⟨fun a1 a2 a3 a4 => ⟨h.toN.ThmD_c a1 a2 a3 a4, h.ThmD_c_t a1 a2 a3 a4⟩, fun C2 => ?_⟩
  obtain ⟨K1, h1⟩ := h.toN.ThmD_c' C2
  obtain ⟨K2, h2⟩ := h.ThmD_c'_t C2
  exact ⟨max K1 K2, fun k η a1 a2 a3 => ⟨(h1 k η a1 a2 a3).trans (by gcongr; exact le_max_left _ _), (h2 k η a1 a2 a3).trans (by gcongr; exact le_max_right _ _)⟩⟩

end D

/-- **Theorem D (d)** (uniformly for `k ≥ ka`, which contains the case of a compact set) -/
theorem TheoremD_d (h : HypH F B) :
    (∀ ka > 0, ∃ K, ∃ η0 > 0, ∀ k η : ℝ, ka ≤ k → 0 < η → η ≤ η0 → GrC F k η ≤ K * η ^ (3/5:ℝ) ∧ GrT F k η ≤ K * η ^ (3/5:ℝ)) ∧
    (∀ k η v : ℝ, 0 < k → 0 < η → (∀ x, 0 ≤ x → Vof F x ≤ v) → v < k ^ 2 → GrC F k η = 0 ∧ ∀ z : ℂ, 0 < z.re → z ∈ (Gc F (Vof F) k η).resolventSet) ∧
    ∃ kc > 0, DeltaP F kc = 0 ∧ ∀ k η : ℝ, kc ≤ k → 0 < η → GrT F k η = 0 ∧ ∀ z : ℂ, 0 < z.re → z ∈ (Gt F (Vof F) (rF F) k η).resolventSet := by
  refine ⟨fun ka hka => ?_, fun k η v hk hη hv hvk => ?_, ?_⟩
  · obtain ⟨K1, e1, a1, h1⟩ := h.toN.ThmD_d.1 ka hka
    obtain ⟨K2, e2, a2, h2⟩ := h.ThmD_d_t.1 ka hka
    exact ⟨max K1 K2, min e1 e2, lt_min a1 a2, fun k η b1 b2 b3 => ⟨(h1 k η b1 b2 (b3.trans (min_le_left _ _))).trans (by gcongr; exact le_max_left _ _),
      (h2 k η b1 b2 (b3.trans (min_le_right _ _))).trans (by gcongr; exact le_max_right _ _)⟩⟩
  · obtain ⟨c, C, P, p1, p2, p3, p4, p5, hP, -⟩ := h.exists_prof
    have := h.toN.ThmD_d.2 k η v hk hη (fun x hx => by rw [abs_of_nonneg (by rw [← p3]; exact hP.V_nonneg x hx)]; exact hv x hx) hvk
    exact ⟨growth_empty _ this, this⟩
  · obtain ⟨-, anti, -, -, kc, ⟨k0, hD⟩, -⟩ := h.toN.Lem21
    refine ⟨kc, k0, hD, fun k η hk hη => ?_⟩
    have hkp : 0 < k := k0.trans_le hk
    have h1 : DeltaP F k ≤ 0 := by rw [← hD]; exact anti.antitoneOn k0 hkp hk
    exact ⟨h.ThmD_d_t.2 k η hkp hη h1, (h.ThmA_i hkp hη).1 h1⟩

/-- **Theorem D (e)** with **Propositions 3.6 and 3.7** (`prop:stab`, `prop:eta7`); `IsOuter F k e e1`: `e = e_k`, `e1 = e_k'`. -/
theorem TheoremD_e (h : HypH F B) {kc : ℝ} (hkc : 0 < kc) (hD : DeltaP F kc = 0) :
    (0 < Vof F 0 → ∃ η0 > 0, ∀ k η : ℝ, kc ≤ k → 0 < η → η ≤ η0 → (∀ z : ℂ, 0 < z.re → z ∈ (Gc F (Vof F) k η).resolventSet) ∧ GrC F k η = 0) ∧
    (Vof F =O[𝓝 0] (fun x => x ^ 4) → (∃ K c0 : ℝ, 0 < c0 ∧ ∀ x > 0, |deriv (deriv (Vof F)) x| ≤ K * Real.exp (-c0 * x)) →
      ∀ e e1 : ℝ → ℝ, IsOuter F kc e e1 →
      let N := ∫ x in Ioi (0:ℝ), Vof F x * e x / F x * (kc ^ 2 * (e x / F x) - deriv (deriv (fun y => e y / F y)) x)
      N < 0 ∧ ∀ ε > 0, ∃ η0 > 0, ∀ η : ℝ, 0 < η → η ≤ η0 →
        (∃ γ : ℝ, 0 < γ ∧ |γ - (-N * √(kc * deriv F 0) / (kc ^ 2 * (Ifkr / 2))) ^ 4 * η ^ 7| ≤ ε * η ^ 7 ∧
          (γ:ℂ) ∉ (Gc F (Vof F) kc η).resolventSet ∧ IsSimpleEig (GcG F (Vof F) kc η) γ) ∧
        ∀ᶠ k' in 𝓝 kc, ∃ γ : ℝ, 0 < γ ∧ (γ:ℂ) ∉ (Gc F (Vof F) k' η).resolventSet) := by
  refine ⟨fun hV => h.toN.ThmD_e1 h.lev hV hkc hD, fun hO h2 e e1 he => ?_⟩
  have := h.Prop37 hO h2 hkc hD he
  have hI : Ifkr / 2 = C0 := by unfold Ifkr C0; ring
  rw [hI]; exact this

/-- **Theorem E** (`thm:visc`); `dVF = δ_v`, `gVF = (Δ'/I_v)(kb)^{1/3}η^{5/6}ν^{-1/6}`. The limit is along any filter with `η → 0`, `δ_v → 0`, `ηδ_v/ν → 0`. -/
theorem TheoremE (h : HypH F B) {k : ℝ} (hk : 0 < k) :
    (0 < DeltaP F k → ∀ {ι : Type} {l : Filter ι} {η ν : ι → ℝ}, (∀ᶠ i in l, 0 < η i) → (∀ᶠ i in l, 0 < ν i) →
      Tendsto (fun i => dVF F k (η i) (ν i)) l (𝓝 0) → Tendsto (fun i => η i * dVF F k (η i) (ν i) / ν i) l (𝓝 0) →
      Tendsto (fun i => growth (GcV F (Vof F) k (η i) (ν i)) / gVF F k (η i) (ν i)) l (𝓝 1) ∧
      Tendsto (fun i => growth (GtV F (Vof F) (rF F) k (η i) (ν i)) / gVF F k (η i) (ν i)) l (𝓝 1)) ∧
    (∀ η ν : ℝ, 0 < η → 0 < ν →
      (DeltaP F k ≤ 0 → ∀ z : ℂ, 0 < z.re → z ∈ (GtV F (Vof F) (rF F) k η ν).resolventSet) ∧
      (0 < DeltaP F k → ∃ γ : ℝ, 0 < γ ∧ IsSimpleEig (GtVG F (Vof F) (rF F) k η ν) γ ∧
        ∀ z : ℂ, 0 < z.re → (z ∉ (GtV F (Vof F) (rF F) k η ν).resolventSet ↔ z = γ))) ∧
    |Iv - 2.1036| < 5e-5 :=
  ⟨fun hD _ _ _ _ a1 a2 a3 a4 => ⟨h.toN.ThmE_const hk hD a1 a2 a3 a4, (h.ThmE_transp hk).1 hD a1 a2 a3 a4⟩, (h.ThmE_transp hk).2, Iv_num⟩

/-- **Theorem F** (`thm:nonlinear`) -/
theorem TheoremF (h : HypH F B) {k ν η : ℝ} (hk : 0 < k) (hν : 0 < ν) (hη : 0 < η)
    (hE : ∃ lam0 : ℂ, 0 < lam0.re ∧ ∃ v1 v2 h1 h2 q : ℝ → ℝ → ℂ, IsEigenmode F k ν η lam0 v1 v2 h1 h2 q) : NonlinearInstability F k ν η :=
  h.ThmF hk hν hη hE

/-- **Theorem 11.1** (`thm:wholeline`) -/
theorem Theorem11_1 {Bp Bm : ℝ} (h : HypL F Bp Bm) :
    (∀ ε > 0, ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 → ∀ γ ∈ ({GrCL F, GrTL F} : Set (ℝ → ℝ → ℝ)),
      (∃ k0 > 0, ∀ k > 0, γ k η ≤ γ k0 η) ∧ ∀ k0 > 0, (∀ k > 0, γ k η ≤ γ k0 η) →
        |γ k0 η - cS (deriv F 0) (Bef Bp Bm) * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ) ∧
        |k0 - kapS (deriv F 0) (Bef Bp Bm) * η ^ (1/4:ℝ)| ≤ ε * η ^ (1/4:ℝ)) ∧
    ∀ {ι : Type*} {l : Filter ι} {k η : ι → ℝ}, (∀ᶠ i in l, 0 < k i) → (∀ᶠ i in l, 0 < η i) → ∀ {k0 : ℝ}, 0 < k0 → 0 < DeltaL F k0 →
      (∀ᶠ i in l, k i ≤ k0) → Tendsto (fun i => η i ^ (1/4:ℝ) / k i) l (𝓝 0) →
      Tendsto (fun i => GrCL F (k i) (η i) / gFKRL F (k i) (η i)) l (𝓝 1) ∧ Tendsto (fun i => GrTL F (k i) (η i) / gFKRL F (k i) (η i)) l (𝓝 1) := by
  refine ⟨fun ε hε => ?_, fun a1 a2 _ a3 a4 a5 a6 => h.Thm111_FKR a1 a2 a3 a4 a5 a6⟩
  obtain ⟨η1, h1, a⟩ := h.Thm111_c hε
  obtain ⟨η2, h2, b⟩ := h.Thm111_t hε
  refine ⟨min η1 η2, lt_min h1 h2, fun η hη hη0 γ hγ => ?_⟩
  rcases hγ with rfl | rfl
  · exact a η hη (hη0.trans (min_le_left _ _))
  · exact b η hη (hη0.trans (min_le_right _ _))

/-- **Proposition 11.2** (`prop:nonmono`): for the class `HypN` (no sign condition on `F'`, `F''`), constant resistivity, the conclusions of
Theorem B, Theorem C, Theorem D (a), (b), and, if the level sets are null, Theorem A (ii), (iii). -/
theorem Proposition11_2 (h : HypN F B) :
    -- Theorem B
    (∀ ε > 0, ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 → (∃ k0 > 0, ∀ k > 0, GrC F k η ≤ GrC F k0 η) ∧
      ∀ k0 > 0, (∀ k > 0, GrC F k η ≤ GrC F k0 η) →
        |GrC F k0 η - cS (deriv F 0) B * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ) ∧ |k0 - kapS (deriv F 0) B * η ^ (1/4:ℝ)| ≤ ε * η ^ (1/4:ℝ)) ∧
    -- Theorem C
    (∀ ε > 0, ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 →
      let k := kapS (deriv F 0) B * η ^ (1/4:ℝ)
      let T := η ^ (-(1/2):ℝ) * |Real.log (η ^ (1/4:ℝ))| ^ (1/2:ℝ)
      let g := fun t => growth (Gc (heat (η * t) F) (Vof (heat (η * t) F)) k η)
      (∀ t ∈ Icc 0 T, |g t - cS (deriv F 0) B * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ)) ∧ IntervalIntegrable g volume 0 T ∧
      ∃ U W : ℝ → H1 × H10, ContinuousOn W (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, (U t, W t) ∈ GcG (heat (η * t) F) (Vof (heat (η * t) F)) k η ∧ HasDerivWithinAt U (W t) (Icc 0 T) t) ∧
        ∀ t ∈ Icc 0 T, 0 < phN k (U t) ∧ |Real.log (phN k (U t) / phN k (U 0)) - ∫ s in (0:ℝ)..t, g s| ≤ ε * η ^ (1/2:ℝ) * t) ∧
    -- Theorem D (a), (b)
    (∀ {ι : Type*} {l : Filter ι} {k η : ι → ℝ}, (∀ᶠ i in l, 0 < k i) → (∀ᶠ i in l, 0 < η i) →
      (∀ C1 : ℝ, Tendsto (fun i => η i / k i) l (𝓝 0) → (∀ᶠ i in l, k i ≤ C1 * η i ^ (1/4:ℝ)) →
        Tendsto (fun i => GrC F (k i) (η i) / ((k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ)) - lam (muF F B (k i) (η i))) l (𝓝 0)) ∧
      (Tendsto (fun i => η i / k i) l (𝓝 0) → Tendsto (fun i => k i / η i ^ (1/4:ℝ)) l (𝓝 0) →
        Tendsto (fun i => GrC F (k i) (η i) / ((k i * deriv F 0) ^ (2/3:ℝ) * η i ^ (1/3:ℝ))) l (𝓝 1)) ∧
      ∀ k0 : ℝ, 0 < k0 → 0 < DeltaP F k0 → (∀ᶠ i in l, k i ≤ k0) → Tendsto (fun i => η i ^ (1/4:ℝ) / k i) l (𝓝 0) →
        Tendsto (fun i => GrC F (k i) (η i) / gFKR F (k i) (η i)) l (𝓝 1)) ∧
    -- Theorem A (ii), (iii)
    ((∀ y : ℝ, volume {x : ℝ | 0 < x ∧ F x = y} = 0) → ∀ k > 0,
      (DeltaP F k < 0 → ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 → ∀ z : ℂ, 0 < z.re → z ∈ (Gc F (Vof F) k η).resolventSet) ∧
      (0 < DeltaP F k → (∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 → ∃ γ : ℝ, 0 < γ ∧ IsSimpleEig (GcG F (Vof F) k η) γ ∧
        ∀ z : ℂ, 0 < z.re → (z ∉ (Gc F (Vof F) k η).resolventSet ↔ z = γ)) ∧
        Tendsto (fun η => GrC F k η / gFKR F k η) (𝓝[>] 0) (𝓝 1))) :=
  ⟨fun _ hε => h.ThmB hε, fun _ hε => h.ThmC hε, fun a1 a2 => ⟨fun _ a3 a4 => h.ThmD_a a1 a2 a3 a4, fun a3 a4 => h.ThmD_a' a1 a2 a3 a4,
    fun _ b1 b2 b3 b4 => h.ThmD_b a1 a2 b1 b2 b3 b4⟩, fun hL _ hk => ⟨(h.ThmA_ii hL hk).1, fun hD => ⟨(h.ThmA_ii hL hk).2 hD, h.ThmA_iii hk hD⟩⟩⟩

end

end Tearing
