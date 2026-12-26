import Tearing.Vtu

/-! # Theorem E for constant resistivity -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

section abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- real zero of the scalar function of a real family, by the intermediate value theorem -/
theorem real_zero (T : ℝ → H →L[ℂ] H) (ι : H →L[ℂ] ℂ) (J : H → H) (hJJ : ∀ U, J (J U) = U) (hι : ∀ U, ι (J U) = conj (ι U))
    (hJ : ∀ s U W, ⟪J W, T s (J U)⟫ = conj ⟪W, T s U⟫) {s1 s2 : ℝ} (h12 : s1 ≤ s2) (hT : ContinuousOn T (Icc s1 s2)) {Ua : H} (hUa : ι Ua = 1)
    (hd : ∀ s ∈ Icc s1 s2, ∃ d > 0, ∀ U, ι U = 0 → d * ‖U‖ ^ 2 ≤ ‖⟪U, T s U⟫‖)
    (h1 : ∀ U, ι U = 1 → (∀ W, ι W = 0 → ⟪W, T s1 U⟫ = 0) → (⟪U, T s1 U⟫).re ≤ 0)
    (h2 : ∀ U, ι U = 1 → (∀ W, ι W = 0 → ⟪W, T s2 U⟫ = 0) → 0 ≤ (⟪U, T s2 U⟫).re) :
    ∃ s ∈ Icc s1 s2, ∃ V : H, V ≠ 0 ∧ ∀ W, ⟪W, T s V⟫ = 0 := by
  obtain ⟨U, hU, hcont⟩ := solution_curve T (Icc s1 s2) hT ι hUa hd
  have m1 : s1 ∈ Icc s1 s2 := ⟨le_rfl, h12⟩
  have m2 : s2 ∈ Icc s1 s2 := ⟨h12, le_rfl⟩
  obtain ⟨s, hs, h0⟩ := intermediate_value_Icc h12 (Complex.continuous_re.comp_continuousOn hcont)
    (show (0:ℝ) ∈ Icc _ _ from ⟨h1 _ (hU s1 m1).1 (hU s1 m1).2, h2 _ (hU s2 m2).1 (hU s2 m2).2⟩)
  refine ⟨s, hs, ?_⟩
  obtain ⟨d, hd0, hd1⟩ := hd s hs
  have him : (⟪U s, T s (U s)⟫).im = 0 := by
    have e : J (U s) = U s := by
      refine constrained_unique (T s) ι hd0 hd1 (by rw [hι, (hU s hs).1, map_one]) (fun W hW => ?_) (hU s hs).2
      have := hJ s (U s) (J W)
      rw [hJJ, (hU s hs).2 _ (by rw [hι, hW, map_zero]), map_zero] at this
      exact this
    have := hJ s (U s) (U s)
    rw [e] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  exact (kernel_iff (T s) ι hd0 hd1 (hU s hs).1 (hU s hs).2).2 (Complex.ext h0 him)
theorem cont_aux {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] (j : H →L[ℂ] H') (A : ℝ → H' →L[ℂ] H')
    (hA : Continuous A) (N : H →L[ℂ] H) (f : ℝ → ℂ) (hf : Continuous f) :
    Continuous fun s => j.adjoint.comp ((A s).comp j) + f s • N :=
  (continuous_const.clm_comp (hA.clm_comp continuous_const)).add (hf.smul continuous_const)
end abstract

/-! ### conjugation on the viscous space -/

theorem HV.J_rel (U : HV) : H1.toL2 (H1.J (HV.x1 U)) = H1.d (H1.J (HH.x (HV.j U))) := by
  apply Lp.ext
  have h := HV.x1_eq U
  filter_upwards [J_toL2 (HV.x1 U), H1.J_d (HH.x (HV.j U))] with x a b
  rw [a, b, h]

def HV.J (U : HV) : HV := HV.mk (H1.J (HH.p1 (HV.j U))) ⟨H1.J (HH.x (HV.j U)), J_mem (HH.x_mem _)⟩ (H1.J (HV.x1 U)) (HV.J_rel U)
theorem HV.j_J (U : HV) : HV.j (HV.J U) = HH.J (HV.j U) := rfl
theorem HV.J_J (U : HV) : HV.J (HV.J U) = U := HV.ext_j (by rw [HV.j_J, HV.j_J, HH.J_J])
theorem HV.p0_J (U : HV) : HV.p0 (HV.J U) = conj (HV.p0 U) := HH.p0_J (HV.j U)
theorem HV.Lx_J (k : ℝ) (U : HV) : (HV.Lx k (HV.J U) : ℝ → ℂ) =ᵐ[μp] fun x => conj (HV.Lx k U x) := by
  rw [HV.Lx_apply, HV.Lx_apply]
  change (((k:ℂ) ^ 2 • H1.toL2 (H1.J (HH.x (HV.j U))) - H1.d (H1.J (HV.x1 U)) : L2) : ℝ → ℂ) =ᵐ[μp] _
  filter_upwards [Lp.coeFn_sub ((k:ℂ) ^ 2 • H1.toL2 (H1.J (HH.x (HV.j U)))) (H1.d (H1.J (HV.x1 U))), Lp.coeFn_smul ((k:ℂ) ^ 2) (H1.toL2 (H1.J (HH.x (HV.j U)))),
    Lp.coeFn_sub ((k:ℂ) ^ 2 • H1.toL2 (HH.x (HV.j U))) (H1.d (HV.x1 U)), Lp.coeFn_smul ((k:ℂ) ^ 2) (H1.toL2 (HH.x (HV.j U))),
    J_toL2 (HH.x (HV.j U)), H1.J_d (HV.x1 U)] with x a1 a2 a3 a4 a5 a6
  rw [a1, Pi.sub_apply, a2, Pi.smul_apply, a3, Pi.sub_apply, a4, Pi.smul_apply, a5, a6]; simp

variable {c C : ℝ} (P : Prof c C)

theorem PcV_J (k η ν s : ℝ) (U W : HV) : ⟪HV.J W, PcV P k η ν s (HV.J U)⟫ = conj ⟪W, PcV P k η ν s U⟫ := by
  have h1 := PcOp_J P k η (s:ℂ) (HV.j U) (HV.j W)
  rw [Complex.conj_ofReal] at h1
  rw [inner_PcV, inner_PcV, HV.j_J, HV.j_J, h1, inner_conj_ae (HV.Lx_J k W) (HV.Lx_J k U)]
  simp

theorem PcV_cont (k η ν : ℝ) : Continuous fun s : ℝ => PcV P k η ν s :=
  cont_aux HV.j (fun s : ℝ => PcOp P k η s) (PcOp_continuous P k η) (NuOp k) (fun s : ℝ => (ν * s / k ^ 2 : ℂ))
    ((continuous_const.mul Complex.continuous_ofReal).div_const _)

/-- `P^c = E + ∫ V ψ w̄_*` -/
theorem PcV_split (k η ν s : ℝ) (U W : HV) : ⟪W, PcV P k η ν s U⟫ =
    ⟪W, EmV P k (fun _ => s / η) (s ^ 2 / k ^ 2) (ν * s / k ^ 2) U⟫ + ⟪wL P (HV.j W), Vψ P (HV.j U)⟫ := by
  rw [inner_PcV, Pc_split, inner_EmV]; push_cast; ring

variable {k : ℝ} (hk : 0 < k)
include hk

theorem Vψ_bd : ∃ K, 0 < K ∧ ∀ U : HH, ‖Vψ P U‖ ≤ K * (‖HH.p0 U‖ + √(Qr P k (HH.p1 U - HH.p0 U • P.e k))) := by
  obtain ⟨K, hK, h⟩ := V_bounds P.c_pos P.C_ge k hk
  obtain ⟨KE, hKE, hEB⟩ := EB_of P.c_pos P.C_ge k hk
  have hE := (hEB P k hk le_rfl).1
  have hE0 : 0 < KE / k := by have : 0 < KE := by linarith
                              positivity
  obtain ⟨h1, h2⟩ := h P k hk le_rfl
  refine ⟨K * (KE / k) + K * (√k)⁻¹, by positivity, fun U => ?_⟩
  have a1 := h1 _ hE
  have a2 := h2 ⟨_, sub_mem (P := P) hk (HH.p1 U)⟩
  rw [Vψ_split P k U]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have b1 := Real.sqrt_nonneg (Qr P k (HH.p1 U - HH.p0 U • P.e k))
  have b2 := norm_nonneg (HH.p0 U)
  have a2 : ‖mulL P.V (H1.toL2 (HH.p1 U - HH.p0 U • P.e k))‖ ≤ K * (√k)⁻¹ * √(Qr P k (HH.p1 U - HH.p0 U • P.e k)) := a2
  calc _ ≤ ‖HH.p0 U‖ * (K * (KE / k)) + K * (√k)⁻¹ * √(Qr P k (HH.p1 U - HH.p0 U • P.e k)) := by gcongr
    _ ≤ _ := by
      have c1 : 0 ≤ K * (KE / k) * √(Qr P k (HH.p1 U - HH.p0 U • P.e k)) := by positivity
      have c2 : 0 ≤ K * (√k)⁻¹ * ‖HH.p0 U‖ := by positivity
      linarith

/-- the energy norm controls the space when `ψ(0) = 0` -/
theorem NV_coer {σ κ μ : ℝ} (hσ : 0 ≤ σ) (hκ : 0 < κ) (hμ : 0 < μ) : ∃ d > 0, ∀ U : HV, HV.p0 U = 0 → d * ‖U‖ ^ 2 ≤ NVv P k (fun _ => σ) κ μ U ^ 2 := by
  have hC := P.C_pos
  set d := min (k ^ 2 / (k ^ 2 + C) * min 1 (k ^ 2)) (κ * min 1 (k ^ 2)) with hd
  have hm : 0 < min 1 (k ^ 2) := lt_min one_pos (by positivity)
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  refine ⟨min (d / (2 + 2 * k ^ 4)) (μ / 2), lt_min (by positivity) (by positivity), fun U hU => ?_⟩
  obtain ⟨-, n2, -, -, n5⟩ := NVv_parts P hk (fun _ _ => hσ) hκ.le hμ.le U
  have hU' : HH.p0 (HV.j U) = 0 := hU
  rw [hU', zero_smul, sub_zero] at n5
  have h1 := Qr_coercive P hk ⟨HH.p1 (HV.j U), hU'⟩
  have h2 := nk2_ge (k := k) (HH.x (HV.j U))
  have h3 : ‖HV.j U‖ ^ 2 = ‖HH.p1 (HV.j U)‖ ^ 2 + ‖HH.x (HV.j U)‖ ^ 2 := HH.norm_sq _
  have h4 := HV.norm_le k U
  have h5 : d * ‖HV.j U‖ ^ 2 ≤ Qr P k (HH.p1 (HV.j U)) + κ * nk2 k (HH.x (HV.j U)) := by
    rw [h3, mul_add]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ?_
      refine le_trans ?_ h1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (nk2_ge _) (by positivity)
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
      rw [mul_assoc]; gcongr
  set t := min (d / (2 + 2 * k ^ 4)) (μ / 2) with ht
  have t0 : 0 ≤ t := (lt_min (by positivity) (by positivity)).le
  have m1 : t * (2 + 2 * k ^ 4) ≤ d := by
    have := min_le_left (d / (2 + 2 * k ^ 4)) (μ / 2); rwa [← ht, le_div_iff₀ (by positivity)] at this
  have m2 : t * 2 ≤ μ := by have := min_le_right (d / (2 + 2 * k ^ 4)) (μ / 2); rw [← ht] at this; linarith
  calc _ ≤ t * ((2 + 2 * k ^ 4) * ‖HV.j U‖ ^ 2 + 2 * ‖HV.Lx k U‖ ^ 2) := by gcongr
    _ = t * (2 + 2 * k ^ 4) * ‖HV.j U‖ ^ 2 + t * 2 * ‖HV.Lx k U‖ ^ 2 := by ring
    _ ≤ d * ‖HV.j U‖ ^ 2 + μ * ‖HV.Lx k U‖ ^ 2 := by gcongr
    _ ≤ _ := by rw [n5]; linarith

end

end Tearing
