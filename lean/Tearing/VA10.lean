import Tearing.VA9
import Tearing.ThmDbc2

/-! # Theorem D (a), constant resistivity -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- existence of a real eigenvalue, general normalisation -/
theorem exists_real_eig' (P : Prof c C) {k η s1 s2 : ℝ} (hk : 0 < k) (hη : 0 < η) (hs1 : 0 < s1) (h12 : s1 ≤ s2)
    (ι : HH →L[ℂ] ℂ) (hJ : ∀ U, ι (HH.J U) = conj (ι U)) {Ua : HH} (hUa : ι Ua = 1)
    (hd : ∀ s ∈ Icc s1 s2, ∃ d > 0, ∀ U, ι U = 0 → d * ‖U‖ ^ 2 ≤ ‖⟪U, PcOp P k η s U⟫‖)
    (h1 : ∀ U, ι U = 1 → (∀ W, ι W = 0 → ⟪W, PcOp P k η s1 U⟫ = 0) → (⟪U, PcOp P k η s1 U⟫).re ≤ 0)
    (h2 : ∀ U, ι U = 1 → (∀ W, ι W = 0 → ⟪W, PcOp P k η s2 U⟫ = 0) → 0 ≤ (⟪U, PcOp P k η s2 U⟫).re) :
    ∃ s ∈ Icc s1 s2, (s : ℂ) ∉ (Gc P.F P.V k η).resolventSet := by
  obtain ⟨U, hU, hcont⟩ := solution_curve (fun s : ℝ => PcOp P k η s) (Icc s1 s2)
    (PcOp_continuous P k η).continuousOn ι hUa hd
  have m1 : s1 ∈ Icc s1 s2 := ⟨le_rfl, h12⟩
  have m2 : s2 ∈ Icc s1 s2 := ⟨h12, le_rfl⟩
  obtain ⟨s, hs, h0⟩ := intermediate_value_Icc h12 (Complex.continuous_re.comp_continuousOn hcont)
    (show (0:ℝ) ∈ Icc _ _ from ⟨h1 _ (hU s1 m1).1 (hU s1 m1).2, h2 _ (hU s2 m2).1 (hU s2 m2).2⟩)
  have hs0 : 0 < s := hs1.trans_le hs.1
  refine ⟨s, hs, ?_⟩
  obtain ⟨d, hd0, hd1⟩ := hd s hs
  have him : (⟪U s, PcOp P k η s (U s)⟫).im = 0 := by
    have hJ2 : ∀ U W : HH, ⟪HH.J W, PcOp P k η s (HH.J U)⟫ = conj ⟪W, PcOp P k η s U⟫ := by
      intro U W; have := PcOp_J P k η (s:ℂ) U W; rwa [Complex.conj_ofReal] at this
    have e : HH.J (U s) = U s := by
      refine constrained_unique (PcOp P k η s) ι hd0 hd1 (by rw [hJ, (hU s hs).1, map_one]) (fun W hW => ?_) (hU s hs).2
      have := hJ2 (U s) (HH.J W)
      rw [HH.J_J, (hU s hs).2 _ (by rw [hJ, hW, map_zero]), map_zero] at this
      exact this
    have := hJ2 (U s) (U s)
    rw [e] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  have h3 : ⟪U s, PcOp P k η s (U s)⟫ = 0 := Complex.ext h0 him
  obtain ⟨V, hV, hk1⟩ := (kernel_iff (PcOp P k η s) ι hd0 hd1 (hU s hs).1 (hU s hs).2).2 h3
  rw [Gc_resolvent_iff P hk hη (by simpa using hs0)]
  push Not
  exact ⟨V, hk1, hV⟩

theorem iA_J (P : Prof c C) (U : HH) : iA P (HH.J U) = conj (iA P U) := by
  rw [iA_apply, iA_apply]
  change H1.f (HH.p1 (HH.J U) - HH.p0 (HH.J U) • P.e 1) 1 = conj (H1.f (HH.p1 U - HH.p0 U • P.e 1) 1)
  rw [H1.f_sub, H1.f_sub, H1.f_smul, H1.f_smul, HH.p0_J, HH.p1_J, H1.J_f _ zero_le_one, map_sub, map_mul,
    P.f_e one_pos zero_le_one, Complex.conj_ofReal]

/-- the constant weight -/
theorem VP_const (P : Prof c C) {l0 l1 M0 d1 k δ l : ℝ} (hl0 : 0 < l0) (hM0 : 0 ≤ M0) (hk : 0 < k) (hk1 : k ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ d1)
    (hl : l0 ≤ l) (hl1 : l ≤ l1) : VP P l0 l1 M0 d1 k δ l (l / δ ^ 2) ((l * P.b * δ) ^ 2) (fun _ => l / δ ^ 2) := by
  have : 0 < l / δ ^ 2 := by have := hl0.trans_le hl; positivity
  exact ⟨hk, hk1, hδ, hδ1, hl, hl1, rfl, rfl, bdd_const _, fun _ _ => this.le, fun x hx => by rw [sub_self, abs_zero]; positivity⟩

/-- comparison of norms for nearby parameters -/
theorem NV2_mono (P : Prof c C) {k σ σ' κ κ' R : ℝ} (hk : 0 < k) (hκ' : 0 ≤ κ') (hσ' : 0 ≤ σ') (hR : 1 ≤ R) (h1 : σ ≤ R * σ') (h2 : κ ≤ R * κ') (U : HH) :
    NV2 P k (fun _ => σ) κ U ≤ R * NV2 P k (fun _ => σ') κ' U := by
  unfold NV2
  rw [wq_const, wq_const]
  obtain ⟨-, -, -, n3, -⟩ := NV_parts (P := P) (m := fun _ => σ') (κ := κ') hk (fun _ _ => hσ') hκ' U
  have a1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖wL P U‖)
  have a2 := mul_le_mul_of_nonneg_right h2 (nk2_nonneg k (HH.x U))
  nlinarith

set_option maxHeartbeats 1000000 in
/-- `NV2` controls the Hilbert norm on `{ψ(0)=...}`: it vanishes only at `0` -/
theorem NV2_norm (hc : 0 < c) (hC : 1 ≤ C) {l0 l1 : ℝ} (hl0 : 0 < l0) : ∃ d1, 0 < d1 ∧ d1 ≤ 1 ∧
    ∀ (P : Prof c C) (k δ l : ℝ), 0 < k → k ≤ 1 → 0 < δ → δ ≤ d1 → l0 ≤ l → l ≤ l1 → ∃ d, 0 < d ∧ ∀ Y : HH, iA P Y = 0 →
      d * ‖Y‖ ^ 2 ≤ NV2 P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) Y := by
  obtain ⟨K, d1, hK, hd1, hd11, h1⟩ := coer0 (l1 := l1) hc hC hl0 le_rfl
  refine ⟨d1, hd1, hd11, fun P k δ l hk hk1 hδ hδ1 hl hl1 => ?_⟩
  have hv := VP_const P (M0 := 0) hl0 le_rfl hk hk1 hδ hδ1 hl hl1
  have hlp := hl0.trans_le hl
  have hb := P.b_pos
  have hσ : 0 < l / δ ^ 2 := by positivity
  have hκ : 0 < (l * P.b * δ) ^ 2 := by positivity
  obtain ⟨d, hd, hR⟩ := RR_norm P hk hσ.le hκ
  -- `Y = Y₀ + p (e₁,0)` with `Y₀` of zero trace
  set Z : HH := HH.mk (P.e 1) 0 with hZ
  set w0 := ‖wL P Z‖ with hw0
  set R := 4 * (1 + l / δ ^ 2 * (K * w0) ^ 2) / d + 2 * (K * ‖Z‖) ^ 2 with hRd
  have hRp : 0 < R := by positivity
  refine ⟨1 / (R + 1), by positivity, fun Y hY => ?_⟩
  obtain ⟨-, hp⟩ := h1 P k δ l _ _ _ hv Y hY
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := NV_parts (P := P) hk hv.hm0 hκ.le Y
  set N := NV P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) Y with hN
  have hδs : √δ ≤ 1 := by rw [Real.sqrt_le_one]; exact hδ1.trans hd11
  have hp' : ‖HH.p0 Y‖ ≤ K * N := by
    refine hp.trans ?_
    calc _ ≤ K * 1 * N := by gcongr
      _ = _ := by ring
  set Y0 := Y - HH.p0 Y • Z with hY0
  have hZ0 : HH.p0 Z = 1 := (P.outer one_pos).e0
  have h0 : HH.p0 Y0 = 0 := by rw [hY0, map_sub, map_smul, hZ0, smul_eq_mul, mul_one, sub_self]
  have e1 : HH.p1 Y0 - HH.p0 Y0 • P.e k = (chi P Y : H1) := by
    rw [h0, zero_smul, sub_zero, hY0, map_sub, map_smul]; rfl
  have e2 : HH.x Y0 = HH.x Y := by rw [hY0, map_sub, map_smul]; simp [hZ]
  have e3 : ‖wL P Y0‖ ^ 2 ≤ 2 * ‖wL P Y‖ ^ 2 + 2 * (K * w0) ^ 2 * N ^ 2 := by
    have : ‖wL P Y0‖ ≤ ‖wL P Y‖ + K * w0 * N := by
      rw [hY0, map_sub, map_smul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul]
      have : ‖HH.p0 Y‖ * w0 ≤ K * N * w0 := by gcongr
      linarith
    calc _ ≤ (‖wL P Y‖ + K * w0 * N) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖wL P Y‖ - K * w0 * N)]
  rw [wq_const] at n5
  have e4 : d * ‖Y0‖ ^ 2 ≤ 2 * (1 + l / δ ^ 2 * (K * w0) ^ 2) * N ^ 2 := by
    refine (hR Y0 h0).trans ?_
    unfold RR
    rw [e1, e2, n1]
    have q : NV2 P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) Y = Qr P k (chi P Y) + l / δ ^ 2 * ‖wL P Y‖ ^ 2 + (l * P.b * δ) ^ 2 * nk2 k (HH.x Y) := by
      unfold NV2; rw [wq_const]
    have a1 := mul_le_mul_of_nonneg_left e3 hσ.le
    rw [n1] at a1
    have a3 : 0 ≤ (l * P.b * δ) ^ 2 * nk2 k (HH.x Y) := mul_nonneg hκ.le (nk2_nonneg _ _)
    nlinarith
  have e5 : ‖Y‖ ^ 2 ≤ R * N ^ 2 := by
    have a1 : ‖Y‖ ≤ ‖Y0‖ + K * ‖Z‖ * N := by
      have : Y = Y0 + HH.p0 Y • Z := by rw [hY0]; abel
      nth_rewrite 1 [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      have : ‖HH.p0 Y‖ * ‖Z‖ ≤ K * N * ‖Z‖ := by gcongr
      linarith
    have a2 : ‖Y0‖ ^ 2 ≤ 2 * (1 + l / δ ^ 2 * (K * w0) ^ 2) * N ^ 2 / d := by rw [le_div_iff₀ hd]; linarith
    calc _ ≤ (‖Y0‖ + K * ‖Z‖ * N) ^ 2 := by gcongr
      _ ≤ 2 * ‖Y0‖ ^ 2 + 2 * (K * ‖Z‖) ^ 2 * N ^ 2 := by nlinarith [sq_nonneg (‖Y0‖ - K * ‖Z‖ * N)]
      _ ≤ 2 * (2 * (1 + l / δ ^ 2 * (K * w0) ^ 2) * N ^ 2 / d) + 2 * (K * ‖Z‖) ^ 2 * N ^ 2 := by gcongr
      _ = _ := by rw [hRd]; ring
  rw [← n1, one_div, inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg N]

/-- coercivity of the constant-resistivity pencil on `{A = 0}` -/
theorem Pc_coer0 (hc : 0 < c) (hC : 1 ≤ C) {l0 l1 : ℝ} (hl0 : 0 < l0) : ∃ K d1, 1 ≤ K ∧ 0 < d1 ∧ d1 ≤ 1 ∧
    ∀ (P : Prof c C) (k δ l η s : ℝ), 0 < k → k ≤ 1 → 0 < δ → δ ≤ d1 → l0 ≤ l → l ≤ l1 →
      s / η = l / δ ^ 2 → s ^ 2 / k ^ 2 = (l * P.b * δ) ^ 2 → ∀ Y : HH, iA P Y = 0 →
      1 / 4 * NV2 P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) Y ≤ ‖⟪Y, PcOp P k η s Y⟫‖ ∧
      ‖Vψ P Y‖ ≤ K * NV P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) Y ∧
      ‖wL P Y‖ ≤ K * δ * NV P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) Y := by
  obtain ⟨K, d1, hK, hd1, hd11, h1⟩ := coer0 (l1 := l1) hc hC hl0 le_rfl
  obtain ⟨Kv, hKv, h2⟩ := Vψ_V hc hC
  set Kw := 1 / √l0 with hKw
  have hKw0 : 0 < Kw := by positivity
  set K2 := Kv * (K + 1) + Kw with hK2
  have hK21 : 1 ≤ K2 := by nlinarith
  refine ⟨K2, min d1 (1 / (4 * K2 ^ 2)), hK21, lt_min hd1 (by positivity), (min_le_left _ _).trans hd11,
    fun P k δ l η s hk hk1 hδ hδ1 hl hl1 e1 e2 Y hY => ?_⟩
  have hv := VP_const P (M0 := 0) hl0 le_rfl hk hk1 hδ (hδ1.trans (min_le_left _ _)) hl hl1
  have hlp := hl0.trans_le hl
  have hb := P.b_pos
  have hσ : 0 < l / δ ^ 2 := by positivity
  have hκ : 0 < (l * P.b * δ) ^ 2 := by positivity
  obtain ⟨b1, hp⟩ := h1 P k δ l _ _ _ hv Y hY
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := NV_parts (P := P) hk hv.hm0 hκ.le Y
  set N := NV P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) Y with hN
  have hδs : √δ ≤ 1 := by rw [Real.sqrt_le_one]; exact hδ1.trans ((min_le_left _ _).trans hd11)
  have c1 : ‖Vψ P Y‖ ≤ K2 * N := by
    refine (h2 P k Y hk hk1).trans ?_
    rw [hY, norm_zero, add_zero]
    have : ‖HH.p0 Y‖ ≤ K * N := hp.trans (by
      calc _ ≤ K * 1 * N := by gcongr
        _ = _ := by ring)
    calc _ ≤ Kv * (K * N + N) := by gcongr
      _ = Kv * (K + 1) * N := by ring
      _ ≤ _ := by gcongr; linarith
  have c2 : ‖wL P Y‖ ≤ K2 * δ * N := by
    have : ‖wL P Y‖ ≤ Kw * δ * N := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [wq_const, ← n1] at n5
      have q : l0 / δ ^ 2 * ‖wL P Y‖ ^ 2 ≤ N ^ 2 := le_trans (by gcongr) n5
      have q2 : Kw ^ 2 = 1 / l0 := by rw [hKw, div_pow, Real.sq_sqrt hl0.le, one_pow]
      rw [mul_pow, mul_pow, q2]
      calc ‖wL P Y‖ ^ 2 = 1 / l0 * δ ^ 2 * (l0 / δ ^ 2 * ‖wL P Y‖ ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    refine this.trans ?_
    gcongr
    have : 0 ≤ Kv * (K + 1) := by positivity
    linarith
  refine ⟨?_, c1, c2⟩
  have e3 : ⟪Y, PcOp P k η s Y⟫ = (EV P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) Y : ℂ) + ⟪wL P Y, Vψ P Y⟫ := by
    rw [Pc_split, e1, e2, EV_eq P k (bdd_const _)]
  have c3 : ‖⟪wL P Y, Vψ P Y⟫‖ ≤ 1 / 4 * N ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc _ ≤ (K2 * δ * N) * (K2 * N) := by gcongr
      _ = K2 ^ 2 * δ * N ^ 2 := by ring
      _ ≤ K2 ^ 2 * (1 / (4 * K2 ^ 2)) * N ^ 2 := by gcongr; exact hδ1.trans (min_le_right _ _)
      _ = _ := by field_simp
  rw [e3]
  have c4 := norm_sub_le ((EV P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) Y : ℂ) + ⟪wL P Y, Vψ P Y⟫) ⟪wL P Y, Vψ P Y⟫
  rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at c4
  have c5 := le_abs_self (EV P k (fun _ => l / δ ^ 2) ((l * P.b * δ) ^ 2) Y)
  rw [← n1] at b1 ⊢
  linarith

end

end Tearing
