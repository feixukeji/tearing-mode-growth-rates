import Tearing.Fr2
import Tearing.EvMeas
import Tearing.Vsp

/-! # Lemma 2.2 and Lemma 2.3 -/

open Filter Topology Set Function MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

section abs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- a one dimensional kernel without Jordan chain gives an algebraically simple eigenvalue -/
theorem simple_of_no_chain {g : Submodule ℂ (E × E)} {z : ℂ} {x1 : E} (h0 : x1 ≠ 0) (h1 : (x1, z • x1) ∈ g)
    (hk : ∀ x, (x, z • x) ∈ g → ∃ a : ℂ, x = a • x1) (hj : ¬∃ x2, (x2, z • x2 + x1) ∈ g) : IsSimpleEig g z := by
  refine ⟨x1, h0, h1, fun n => ?_⟩
  induction n with
  | zero => intro y hy; exact ⟨0, by rw [zero_smul]; exact hy⟩
  | succ n ih =>
    rintro y ⟨y', hy', hy⟩
    obtain ⟨a, rfl⟩ := ih y' hy'
    rcases eq_or_ne a 0 with rfl | ha
    · rw [zero_smul, add_zero] at hy; exact hk y hy
    · refine absurd ⟨a⁻¹ • y, ?_⟩ hj
      have := g.smul_mem a⁻¹ hy
      rwa [show (a⁻¹ • (y, z • y + a • x1) : E × E) = (a⁻¹ • y, z • a⁻¹ • y + x1) from
        Prod.ext rfl (by simp only [Prod.smul_snd, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, mul_comm])] at this

/-- the family `x₁ + (z - z₀) x₂` built from a Jordan chain -/
theorem chain_family {g : Submodule ℂ (E × E)} {z0 : ℂ} {x1 x2 : E} (h1 : (x1, z0 • x1) ∈ g) (h2 : (x2, z0 • x2 + x1) ∈ g) (z : ℂ) :
    (x1 + (z - z0) • x2, z • (x1 + (z - z0) • x2) - (z - z0) ^ 2 • x2) ∈ g := by
  have := g.add_mem h1 (g.smul_mem (z - z0) h2)
  rwa [show ((x1, z0 • x1) + (z - z0) • (x2, z0 • x2 + x1) : E × E) = (x1 + (z - z0) • x2, z • (x1 + (z - z0) • x2) - (z - z0) ^ 2 • x2) from
    Prod.ext rfl (by simp only [Prod.snd_add, Prod.smul_snd]; module)] at this

end abs

variable {c C : ℝ} (P : Prof c C)

/-! ### constant resistivity -/

/-- `(ψ, φ) ↦ (ψ, kφ/z)` -/
def Jc (k : ℝ) (hk : k ≠ 0) (z : ℂ) (hz : z ≠ 0) : Xc ≃L[ℂ] HH :=
  ((ContinuousLinearEquiv.refl ℂ H1).prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 (k / z : ℂ) (div_ne_zero (Complex.ofReal_ne_zero.2 hk) hz)))).trans
    (WithLp.prodContinuousLinearEquiv 2 ℂ H1 H10).symm

theorem Jc_apply (k : ℝ) (hk : k ≠ 0) (z : ℂ) (hz : z ≠ 0) (x : Xc) : Jc k hk z hz x = HH.mk x.1 ((k / z : ℂ) • x.2) := rfl

/-- the right hand side of the pencil equation -/
def Lc (k η : ℝ) : Xc →L[ℂ] HH :=
  (1 / η : ℂ) • ((wL P).adjoint.comp (H1.toL2.comp (ContinuousLinearMap.fst ℂ H1 H10))) +
    (1 / k : ℂ) • ((HH.x).adjoint.comp ((LapOp k).comp (H10.subtypeL.comp (ContinuousLinearMap.snd ℂ H1 H10))))

theorem inner_Lc (k η : ℝ) (y : Xc) (W : HH) : ⟪W, Lc P k η y⟫ = 1 / η * ⟪wL P W, H1.toL2 y.1⟫ + 1 / k * ipk k (y.2 : H1) (HH.x W) := by
  simp only [Lc, add_apply, smul_apply, ContinuousLinearMap.comp_apply, inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_LapOp]
  rfl

theorem Gc_bridge {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : z ≠ 0) (x y : Xc) :
    (x, z • x - y) ∈ GcGraph P k η ↔ PcOp P k η z (Jc k hk.ne' z hz x) = Lc P k η y := by
  obtain ⟨ψ, φ⟩ := x; obtain ⟨a, b⟩ := y
  rw [Gc_weak P hk hη hz]
  constructor
  · intro h
    apply ext_inner_left ℂ; intro W
    rw [inner_PcOp, inner_Lc]
    exact h (HH.p1 W) (HH.p2 W)
  · intro h χ ζ
    have := congrArg (fun v => ⟪HH.mk χ ζ, v⟫) h
    rw [inner_PcOp, inner_Lc] at this
    exact this

theorem Lc_dense {k η : ℝ} (hk : 0 < k) (hη : 0 < η) : DenseRange (Lc P k η) := by
  have h : (Lc P k η).toLinearMap.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro W hW
    rw [Submodule.mem_orthogonal'] at hW
    have h1 : ∀ y, ⟪W, Lc P k η y⟫ = 0 := fun y => hW _ ⟨y, rfl⟩
    have hkc : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
    have hηc : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
    have h2 := h1 (0, HH.p2 W)
    rw [inner_Lc] at h2
    simp only [map_zero, inner_zero_right, mul_zero, zero_add] at h2
    rw [← HH.x_eq, ipk_self] at h2
    have h3 : nk2 k (HH.x W) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h (one_div_ne_zero hkc)
      · exact_mod_cast h
    have h4 : HH.x W = 0 := by
      have := nk2_ge (k := k) (HH.x W)
      rw [h3] at this
      have hm : 0 < min 1 (k ^ 2) := lt_min one_pos (by positivity)
      have : ‖HH.x W‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
    have h5 := h1 (HH.p1 W, 0)
    rw [inner_Lc] at h5
    have h6 : wL P W = H1.toL2 (HH.p1 W) := by rw [wL_apply, wv, h4]; simp
    have h7 : ipk k (((0 : H10)) : H1) (HH.x W) = 0 := by simp [ipk]
    simp only [h7, mul_zero, add_zero] at h5
    rw [h6] at h5
    have h8 : H1.toL2 (HH.p1 W) = 0 := inner_self_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (one_div_ne_zero hηc))
    have h9 : HH.p1 W = 0 := H1.toL2_injective (by rw [h8, map_zero])
    exact HH.ext' (by rw [h9, map_zero]) (by rw [h4, map_zero])
  exact dense_iff_closure_eq.2 (congrArg (fun S : Submodule ℂ HH => (S : Set HH)) h)

/-- the pencil is Fredholm of index zero -/
theorem PcOp_fred {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) : (PcOp P k η z).IsFredholm ∧ (PcOp P k η z).index = 0 := by
  obtain ⟨A, K, hAK, hK, hA⟩ := PcOp_split P k η z
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (fun h => by simp [h] at hz)
  have hAb : Bijective A := by
    apply bijective_of_coercive A (c := z.re / ‖z‖ * min 1 (‖z‖ ^ 2 / k ^ 2) * min 1 (k ^ 2))
      (mul_pos (mul_pos (div_pos hz hz0) (lt_min one_pos (by positivity))) (lt_min one_pos (by positivity)))
    intro U
    rw [hA]
    exact coercive_aux hk hz (ω := ‖wL P U‖ ^ 2 / η) U (by positivity) (nk2_ge (HH.p1 U)) (nk2_ge (HH.x U))
  rw [hAK]
  exact fred_compact_pert hAb hK

/-- large real `z` belong to the resolvent set -/
theorem large_real_res {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {s : ℝ} (hs : 4 * C * η + 4 * C ^ 2 ≤ s) :
    (s : ℂ) ∈ (Gc P.F P.V k η).resolventSet := by
  have hC := P.C_pos; have hC1 := P.C_ge
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  rw [Gc_resolvent_iff P hk hη (by simpa using hs0)]
  intro U hU
  have h1 := energy1 P hη hU
  set w := ‖wL P U‖ with hw
  set p := ‖H1.toL2 (HH.p1 U)‖ with hp
  set q := ‖H1.toL2 (HH.x U)‖ with hq
  have hw0 : 0 ≤ w := norm_nonneg _
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  have a1 : ‖Vψ P U‖ ≤ C * p := mulL_norm_le P.bddV hC.le (fun x hx => P.V_le hx.le) _
  have a2 : -(s * (w * (C * p))) ≤ (conj (s:ℂ) * ⟪wL P U, Vψ P U⟫).re := by
    have : ‖conj (s:ℂ) * ⟪wL P U, Vψ P U⟫‖ ≤ s * (w * (C * p)) := by
      rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hs0.le]; gcongr
      exact (norm_inner_le_norm _ _).trans (by gcongr)
    linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans this)]
  have a3 : p ≤ w + C * q := by
    have e : H1.toL2 (HH.p1 U) = wL P U + mulL P.F (H1.toL2 (HH.x U)) := by rw [wL_apply, wv]; abel
    rw [hp, e]; refine (norm_add_le _ _).trans ?_
    gcongr
    exact mulL_norm_le P.bddF hC.le (fun x hx => by rw [abs_of_nonneg (P.F_nonneg hx.le)]; exact P.F_le x hx.le) _
  have a4 : -(C * p ^ 2) ≤ Qr P k (HH.p1 U) := by
    have := (abs_le.1 (Vq_abs_le P (HH.p1 U))).2
    have h6 : Qr P k (HH.p1 U) = nk2 k (HH.p1 U) - Vq P (HH.p1 U) := rfl
    have := nk2_nonneg k (HH.p1 U)
    linarith
  have a5 : s ^ 2 * q ^ 2 ≤ Kin k s U := by
    unfold Kin nk2
    rw [Complex.norm_real, Real.norm_of_nonneg hs0.le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : 0 ≤ s ^ 2 * ‖H1.d (HH.x U)‖ ^ 2 := by positivity
    calc _ = s ^ 2 * (k ^ 2 * q ^ 2) := by ring
      _ ≤ _ := by gcongr; linarith [sq_nonneg ‖H1.d (HH.x U)‖]
  rw [Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hs0.le] at h1
  -- divide by `s`
  have a6 : -(C * p ^ 2) + s ^ 2 * q ^ 2 + s / η * w ^ 2 - w * (C * p) ≤ 0 := by
    have : s * (-(C * p ^ 2) + s ^ 2 * q ^ 2 + s / η * w ^ 2 - w * (C * p)) ≤ s * 0 := by
      have b1 : s * (-(C * p ^ 2) + s ^ 2 * q ^ 2) ≤ s * (Qr P k (HH.p1 U) + Kin k s U) := by gcongr
      have b2 : s ^ 2 / η * w ^ 2 = s * (s / η * w ^ 2) := by ring
      linarith
    exact le_of_mul_le_mul_left this hs0
  have a7 : p ^ 2 ≤ 2 * w ^ 2 + 2 * C ^ 2 * q ^ 2 := by
    calc _ ≤ (w + C * q) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (w - C * q)]
  have a8 : w * (C * p) ≤ C / 2 * w ^ 2 + C / 2 * p ^ 2 := by nlinarith [mul_nonneg hC.le (sq_nonneg (w - p))]
  have a9 : 4 * C * w ^ 2 ≤ s / η * w ^ 2 := by
    gcongr; rw [le_div_iff₀ hη]; nlinarith
  have a10 : 16 * C ^ 3 * q ^ 2 ≤ s ^ 2 * q ^ 2 := by
    gcongr
    have : 4 * C ^ 2 ≤ s := by nlinarith [mul_pos hC hη]
    calc 16 * C ^ 3 ≤ 16 * C ^ 3 * C := by have : 0 < 16 * C ^ 3 := by positivity
                                           nlinarith
      _ = (4 * C ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have a11 : C / 2 * w ^ 2 + 13 * C ^ 3 * q ^ 2 ≤ 0 := by
    have : C * p ^ 2 ≤ C * (2 * w ^ 2 + 2 * C ^ 2 * q ^ 2) := by gcongr
    nlinarith
  have b1 : 0 ≤ C / 2 * w ^ 2 := by positivity
  have b2 : 0 ≤ 13 * C ^ 3 * q ^ 2 := by positivity
  have w0 : w = 0 := by
    have : C / 2 * w ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (by positivity))
  have q0 : q = 0 := by
    have : 13 * C ^ 3 * q ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (by positivity))
  have p0 : p = 0 := le_antisymm (by rw [w0, q0] at a3; linarith) hp0
  exact HH.ext' (by rw [map_zero]; exact H1.toL2_injective (by rw [map_zero]; exact norm_eq_zero.1 p0))
    (by rw [map_zero]; exact H1.toL2_injective (by rw [map_zero]; exact norm_eq_zero.1 q0))

/-- **Lemma 2.3 (a)** for constant resistivity: `z` is an eigenvalue iff the kernel of the pencil is nontrivial, and the eigenvectors are
`(ψ, zξ/k)` for the kernel elements `(ψ, ξ)`. -/
theorem Lem23a_c {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) :
    (IsEig (GcGraph P k η) z ↔ ∃ U : HH, U ≠ 0 ∧ ∀ W, ⟪W, PcOp P k η z U⟫ = 0) ∧
    ∀ (ψ : H1) (φ : H10), ((ψ, φ), z • ((ψ, φ) : Xc)) ∈ GcGraph P k η ↔ ∃ ξ : H10, φ = (z / k : ℂ) • ξ ∧ ∀ W, ⟪W, PcOp P k η z (HH.mk ψ ξ)⟫ = 0 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hkc : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  have hk0 : ∀ U : HH, (∀ W, ⟪W, PcOp P k η z U⟫ = 0) ↔ PcOp P k η z U = 0 := fun U =>
    ⟨fun h => ext_inner_left ℂ fun W => by rw [h W, inner_zero_right], fun h W => by rw [h, inner_zero_right]⟩
  have key : ∀ x : Xc, (x, z • x) ∈ GcGraph P k η ↔ PcOp P k η z (Jc k hk.ne' z hz0 x) = 0 := fun x => kerG_iff (Gc_bridge P hk hη hz0) x
  constructor
  · constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨Jc k hk.ne' z hz0 x, fun h0 => hx ((Jc k hk.ne' z hz0).injective (h0.trans (map_zero _).symm)), (hk0 _).2 ((key x).1 h)⟩
    · rintro ⟨U, hU, h⟩
      refine ⟨(Jc k hk.ne' z hz0).symm U, fun h0 => hU ?_, (key _).2 (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact (hk0 _).1 h)⟩
      rw [← (Jc k hk.ne' z hz0).apply_symm_apply U, h0, map_zero]
  · intro ψ φ
    rw [key, Jc_apply]
    constructor
    · intro h
      exact ⟨(k / z : ℂ) • φ, by rw [smul_smul, div_mul_div_cancel₀ hkc, div_self hz0, one_smul], (hk0 _).2 h⟩
    · rintro ⟨ξ, rfl, h⟩
      have : (k / z : ℂ) • (z / k : ℂ) • ξ = ξ := by rw [smul_smul, div_mul_div_cancel₀ hz0, div_self hkc, one_smul]
      simp only [this]; exact (hk0 _).1 h

/-- **Lemma 2.2** (`lem:fredholm`). For `Re z > 0` the operator `G^c - z` is Fredholm of index zero; the spectrum in `Re z > 0` consists of isolated
eigenvalues of finite algebraic multiplicity. -/
theorem Lem22 {k η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    (∀ z : ℂ, 0 < z.re → FredZero (GcGraph P k η) z) ∧
    ∀ z : ℂ, 0 < z.re → z ∉ (Gc P.F P.V k η).resolventSet →
      IsEig (GcGraph P k η) z ∧ FinAlgMult (GcGraph P k η) z ∧ ∀ᶠ w in 𝓝[≠] z, w ∈ (Gc P.F P.V k η).resolventSet := by
  have hne : ∀ {z : ℂ}, 0 < z.re → z ≠ 0 := fun hz h => by simp [h] at hz
  refine ⟨fun z hz => fredZero_of (Gc_bridge P hk hη (hne hz)) (Lc_dense P hk hη) (PcOp_fred P hk hη hz).1 (PcOp_fred P hk hη hz).2, fun z hz hzr => ?_⟩
  have hC := P.C_pos
  set s : ℝ := 4 * C * η + 4 * C ^ 2 with hs
  have hs0 : 0 < s := by positivity
  have hres := large_real_res P hk hη hs.ge
  have hsre : 0 < ((s:ℝ):ℂ).re := by simpa using hs0
  have hopen : ∀ᶠ w in 𝓝 ((s:ℝ):ℂ), Injective (PcOp P k η w) := by
    have h := pencil_open P hk hη hsre hres
    have hc : Continuous fun w : ℂ => ((mulL P.F, mulL P.V, w) : (L2 →L[ℂ] L2) × (L2 →L[ℂ] L2) × ℂ) := by fun_prop
    exact (hc.tendsto _).eventually h
  classical
  let J : ℂ → Xc ≃L[ℂ] HH := fun w => if h : w = 0 then Jc k hk.ne' 1 one_ne_zero else Jc k hk.ne' w h
  have hJ : ∀ {w : ℂ} (h : w ≠ 0), J w = Jc k hk.ne' w h := fun h => dif_neg h
  have hinj0 : Injective (PcOp P k η ((s:ℝ):ℂ)) := (injective_iff_ker _).2 ((Gc_resolvent_iff P hk hη hsre).1 hres)
  have main := spec_struct (g := GcGraph P k η) (S := {z : ℂ | 0 < z.re}) (T := PcOp P k η) (J := J) (L := Lc P k η)
    (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_re_gt 0).isPreconnected
    (fun z hz x y => by rw [hJ (hne hz)]; exact Gc_bridge P hk hη (hne hz) x y) (Lc_dense P hk hη) (fun z hz => PcOp_fred P hk hη hz)
    hsre hopen (PcOp_bij P hk hη hsre hinj0) z hz
  refine ⟨?_, main.2, ?_⟩
  · rw [Gc_resolvent_iff P hk hη hz] at hzr
    push Not at hzr
    obtain ⟨U, hU, hU0⟩ := hzr
    exact (Lem23a_c P hk hη hz).1.2 ⟨U, hU0, hU⟩
  · have hpos : ∀ᶠ w in 𝓝[≠] z, 0 < w.re := nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
    filter_upwards [main.1, hpos] with w a b
    exact (Gc_resolvent_iff P hk hη b).2 ((injective_iff_ker _).1 a)

/-- **Lemma 2.3 (c)** for constant resistivity -/
theorem Lem23c_c {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z0 : ℂ} (hz : 0 < z0.re)
    (hone : ∃ U0 : HH, U0 ≠ 0 ∧ PcOp P k η z0 U0 = 0 ∧ ∀ U, PcOp P k η z0 U = 0 → ∃ a : ℂ, U = a • U0)
    (hfam : ¬∃ U : ℂ → HH, AnalyticAt ℂ U z0 ∧ U z0 ≠ 0 ∧ (fun z => PcOp P k η z (U z)) =O[𝓝 z0] fun z => (z - z0) ^ 2) :
    IsSimpleEig (GcGraph P k η) z0 := by
  have hz0 : z0 ≠ 0 := fun h => by simp [h] at hz
  obtain ⟨U0, hU0, hU1, hU2⟩ := hone
  set J0 := Jc k hk.ne' z0 hz0 with hJ0
  have key := fun x => kerG_iff (Gc_bridge P hk hη hz0) x
  set x1 := J0.symm U0 with hx1
  have e1 : J0 x1 = U0 := J0.apply_symm_apply U0
  have hx10 : x1 ≠ 0 := fun h => hU0 (by rw [← e1, h, map_zero])
  have m1 : (x1, z0 • x1) ∈ GcGraph P k η := (key x1).2 (by rw [← hJ0, e1]; exact hU1)
  refine simple_of_no_chain hx10 m1 (fun x hx => ?_) ?_
  · obtain ⟨a, ha⟩ := hU2 _ ((key x).1 hx)
    exact ⟨a, by rw [hx1, ← map_smul, ← ha, ← hJ0, J0.symm_apply_apply]⟩
  · rintro ⟨x2, m2⟩
    apply hfam
    refine ⟨fun z => HH.mk (x1.1 + (z - z0) • x2.1) ((k / z : ℂ) • (x1.2 + (z - z0) • x2.2)), ?_, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun z : ℂ => x1.1 + (z - z0) • x2.1) z0 := by fun_prop
      have h2 : AnalyticAt ℂ (fun z : ℂ => (k / z : ℂ) • (x1.2 + (z - z0) • x2.2)) z0 := by fun_prop (disch := exact hz0)
      have h3 : AnalyticAt ℂ (fun z : ℂ => ((x1.1 + (z - z0) • x2.1, (k / z : ℂ) • (x1.2 + (z - z0) • x2.2)) : H1 × H10)) z0 := AnalyticAt.prod h1 h2
      exact ((WithLp.prodContinuousLinearEquiv 2 ℂ H1 H10).symm : H1 × H10 →L[ℂ] HH).analyticAt _ |>.comp h3
    · have : HH.mk (x1.1 + (z0 - z0) • x2.1) ((k / z0 : ℂ) • (x1.2 + (z0 - z0) • x2.2)) = J0 x1 := by
        rw [sub_self, zero_smul, zero_smul, add_zero, add_zero]; rfl
      simp only [this, e1]; exact hU0
    · have hev : (fun z => PcOp P k η z (HH.mk (x1.1 + (z - z0) • x2.1) ((k / z : ℂ) • (x1.2 + (z - z0) • x2.2)))) =ᶠ[𝓝 z0] fun z => (z - z0) ^ 2 • Lc P k η x2 := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with z hz1
        have := (Gc_bridge P hk hη hz1 _ _).1 (chain_family m1 m2 z)
        rw [map_smul] at this
        exact this
      refine hev.trans_isBigO ?_
      refine Asymptotics.IsBigO.of_bound ‖Lc P k η x2‖ (Eventually.of_forall fun z => ?_)
      rw [norm_smul, mul_comm]

/-! ### transported resistivity -/

/-- **Lemma 2.3 (a)** for transported resistivity -/
theorem Lem23a_t (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) :
    (IsEig (GtG P.F P.V P.r k η) z ↔ ∃ U : HH, U ≠ 0 ∧ ∀ W, ⟪W, PtOp P k η z U⟫ = 0) ∧
    ∀ (ψ : H1) (ξ φ : H10), ((ψ, ξ, φ), z • ((ψ, ξ, φ) : Xt)) ∈ GtG P.F P.V P.r k η ↔ φ = (z / k : ℂ) • ξ ∧ ∀ W, ⟪W, PtOp P k η z (HH.mk ψ ξ)⟫ = 0 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have key : ∀ (ψ : H1) (ξ φ : H10), ((ψ, ξ, φ), z • ((ψ, ξ, φ) : Xt)) ∈ GtG P.F P.V P.r k η ↔ φ = (z / k : ℂ) • ξ ∧ ∀ W, ⟪W, PtOp P k η z (HH.mk ψ ξ)⟫ = 0 := fun ψ ξ φ => by
    have := Gt_weak P hP hk hη hz0 ψ ξ φ 0 0 0
    rw [show z • ((ψ, ξ, φ) : Xt) - (0, 0, 0) = z • ((ψ, ξ, φ) : Xt) from sub_zero _] at this
    rw [this]
    refine and_congr (by rw [sub_zero, smul_smul, one_div_mul_eq_div]) ⟨fun h W => ?_, fun h χ ζ => ?_⟩
    · rw [inner_PtOp]; refine (h (HH.p1 W) (HH.p2 W)).trans ?_; simp [ipk]
    · have h1 := h (HH.mk χ ζ); rw [inner_PtOp] at h1; refine Eq.trans h1 ?_; simp [ipk]
  refine ⟨⟨?_, ?_⟩, key⟩
  · rintro ⟨⟨ψ, ξ, φ⟩, hx, h⟩
    obtain ⟨h1, h2⟩ := (key ψ ξ φ).1 h
    refine ⟨HH.mk ψ ξ, fun h0 => hx ?_, h2⟩
    have a1 : ψ = 0 := congrArg HH.p1 h0
    have a2 : ξ = 0 := congrArg HH.p2 h0
    rw [h1, a1, a2, smul_zero]; rfl
  · rintro ⟨U, hU, h⟩
    refine ⟨(HH.p1 U, HH.p2 U, (z / k : ℂ) • HH.p2 U), fun h0 => hU ?_, (key _ _ _).2 ⟨rfl, h⟩⟩
    simp only [Prod.mk_eq_zero] at h0
    rw [← HH.mk_eta U, h0.1, h0.2.1]; rfl

/-- **Lemma 2.3 (c)** for transported resistivity -/
theorem Lem23c_t (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z0 : ℂ} (hz : 0 < z0.re)
    (hone : ∃ U0 : HH, U0 ≠ 0 ∧ PtOp P k η z0 U0 = 0 ∧ ∀ U, PtOp P k η z0 U = 0 → ∃ a : ℂ, U = a • U0)
    (hfam : ¬∃ U : ℂ → HH, AnalyticAt ℂ U z0 ∧ U z0 ≠ 0 ∧ (fun z => PtOp P k η z (U z)) =O[𝓝 z0] fun z => (z - z0) ^ 2) :
    IsSimpleEig (GtG P.F P.V P.r k η) z0 := by
  have hz0 : z0 ≠ 0 := fun h => by simp [h] at hz
  obtain ⟨U0, hU0, hU1, hU2⟩ := hone
  have key := (Lem23a_t P hP hk hη hz).2
  set x1 : Xt := (HH.p1 U0, HH.p2 U0, (z0 / k : ℂ) • HH.p2 U0) with hx1
  have hx10 : x1 ≠ 0 := fun h => by
    rw [hx1] at h; simp only [Prod.mk_eq_zero] at h
    exact hU0 (by rw [← HH.mk_eta U0, h.1, h.2.1]; rfl)
  have m1 : (x1, z0 • x1) ∈ GtG P.F P.V P.r k η := (key _ _ _).2 ⟨rfl, fun W => by rw [HH.mk_eta, hU1, inner_zero_right]⟩
  refine simple_of_no_chain hx10 m1 ?_ ?_
  · rintro ⟨ψ, ξ, φ⟩ hx
    obtain ⟨h1, h2⟩ := (key ψ ξ φ).1 hx
    obtain ⟨a, ha⟩ := hU2 (HH.mk ψ ξ) (ext_inner_left ℂ fun W => by rw [h2, inner_zero_right])
    have a1 : ψ = a • HH.p1 U0 := by have := congrArg HH.p1 ha; rwa [map_smul] at this
    have a2 : ξ = a • HH.p2 U0 := by have := congrArg HH.p2 ha; rwa [map_smul] at this
    exact ⟨a, by rw [h1, a1, a2, hx1]; simp only [Prod.smul_mk, smul_comm a]⟩
  · rintro ⟨⟨f1, f2, f3⟩, m2⟩
    apply hfam
    set U2 : HH := HH.mk f1 f2 with hU2'
    refine ⟨fun z => U0 + (z - z0) • U2, by fun_prop, by simpa using hU0, ?_⟩
    set R : ℂ → HH := fun z => (wL P).adjoint ((1 / η : ℂ) • mulL P.r (H1.toL2 f1 - mulL P.F (H1.toL2 (f2:H1)))) +
      (1 / k ^ 2 : ℂ) • (HH.x).adjoint (LapOp k ((z • f2 + (k:ℂ) • f3 : H10) : H1)) with hR
    have hev : (fun z => PtOp P k η z (U0 + (z - z0) • U2)) =ᶠ[𝓝 z0] fun z => (z - z0) ^ 2 • R z := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with z hz1
      have h := chain_family m1 m2 z
      have h' := ((Gt_weak P hP hk hη hz1 (HH.p1 U0 + (z - z0) • f1) (HH.p2 U0 + (z - z0) • f2) ((z0 / k : ℂ) • HH.p2 U0 + (z - z0) • f3)
        ((z - z0) ^ 2 • f1) ((z - z0) ^ 2 • f2) ((z - z0) ^ 2 • f3)).1 h).2
      apply ext_inner_left ℂ; intro W
      rw [inner_PtOp, inner_smul_right, hR]
      simp only
      rw [inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, inner_LapOp, wL_apply]
      refine (h' (HH.p1 W) (HH.p2 W)).trans ?_
      have e1 : (z • (z - z0) ^ 2 • f2 + (k:ℂ) • (z - z0) ^ 2 • f3 : H10) = (z - z0) ^ 2 • (z • f2 + (k:ℂ) • f3) := by module
      have e2 : (1 / η : ℂ) • mulL P.r (H1.toL2 ((z - z0) ^ 2 • f1) - mulL P.F (H1.toL2 (((z - z0) ^ 2 • f2 : H10) : H1))) =
          (z - z0) ^ 2 • (1 / η : ℂ) • mulL P.r (H1.toL2 f1 - mulL P.F (H1.toL2 (f2:H1))) := by
        simp only [Submodule.coe_smul, map_smul, ← smul_sub]; rw [smul_comm]
      rw [e1, e2, Submodule.coe_smul, ipk_smul_left, inner_smul_right]
      rw [HH.x_eq]
      ring
    refine hev.trans_isBigO ?_
    have hRc : ContinuousAt R z0 := by
      have : Continuous R := by
        have g1 : Continuous fun z : ℂ => ((z • f2 + (k:ℂ) • f3 : H10) : H1) := continuous_subtype_val.comp ((continuous_id.smul continuous_const).add continuous_const)
        have g2 : Continuous fun z : ℂ => (HH.x).adjoint (LapOp k ((z • f2 + (k:ℂ) • f3 : H10) : H1)) := (HH.x).adjoint.continuous.comp ((LapOp k).continuous.comp g1)
        have g3 : Continuous fun z : ℂ => (1 / k ^ 2 : ℂ) • (HH.x).adjoint (LapOp k ((z • f2 + (k:ℂ) • f3 : H10) : H1)) := Continuous.fun_const_smul g2 _
        exact continuous_const.add g3
      exact this.continuousAt
    have hb : R =O[𝓝 z0] fun _ => (1:ℂ) := hRc.isBigO_one ℂ
    have := (Asymptotics.isBigO_refl (fun z : ℂ => (z - z0) ^ 2) (𝓝 z0)).smul hb
    simpa using this

end

end Tearing
