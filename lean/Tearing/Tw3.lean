import Tearing.Tw2

/-! # Lemma 3.5: the asymptotic formula (3.6) for `⟨T_ϖ f, f̃⟩` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- pairing of an `H¹` function with the layer slip -/
theorem wa_pair (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 0 < K ∧ ∀ (P : Prof c C) (k E : ℝ) (β : ℂ) (h : Sec β), 0 < k → EB P k E → 1 ≤ ‖β‖ → E ≤ √‖β‖ →
    ∀ g : H1, ‖⟪H1.toL2 g, wv P (P.e k) (xiA P h k)⟫ - conj (H1.f g 0) * (C0 * β ^ (-(1/2) : ℂ))‖ ≤ K * E * ‖β‖ ^ (-(3/4) : ℝ) * ‖g‖ := by
  obtain ⟨K3, hK3, h3⟩ := qe_six
  refine ⟨2 * K3, by positivity, fun P k E β hsec hk hEk ha1 haE g => ?_⟩
  have hE1 := hEk.E1
  have hE0 : 0 < E := by linarith
  set a := ‖β‖ with ha
  have ha0 : 0 < a := by linarith
  have hdg : ‖H1.d g‖ ≤ ‖g‖ := by
    have := H1.norm_sq g
    apply le_of_sq_le_sq _ (norm_nonneg _); nlinarith [sq_nonneg ‖H1.toL2 g‖]
  have hg0 := H1.f_norm_le g 0
  have hpt : ∀ x, 0 < x → ‖(P.er k x : ℂ) * conj (H1.f g x) - conj (H1.f g 0)‖ ≤ E * ‖g‖ * √x + E * ‖g‖ * x := by
    intro x hx
    have e : (P.er k x : ℂ) * conj (H1.f g x) - conj (H1.f g 0) = P.er k x * conj (H1.f g x - H1.f g 0) +
        ((P.er k x - 1 : ℝ) : ℂ) * conj (H1.f g 0) := by rw [map_sub]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, RCLike.norm_conj, RCLike.norm_conj]
    have q1 := hEk.e_le x hx.le
    have q2 := hEk.e_sub hk hx.le
    have q3 := (H1.f_sub_zero_le g hx.le).trans (mul_le_mul_of_nonneg_left hdg (Real.sqrt_nonneg x))
    calc _ ≤ E * (√x * ‖g‖) + E * x * ‖g‖ := by gcongr
      _ = _ := by ring
  have hwa := wv_xiA P hsec hk
  set wa := wv P (P.e k) (xiA P hsec k) with hwad
  have hiq := (qb_integrable hsec).integrableOn (s := Ioi 0)
  have hra : a ^ (-1:ℝ) ≤ a ^ (-(3/4):ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have e1 : ⟪H1.toL2 g, wa⟫ - conj (H1.f g 0) * (C0 * β ^ (-(1/2) : ℂ)) =
      ∫ x in Ioi (0:ℝ), (wa x * conj ((H1.toL2 g : ℝ → ℂ) x) - conj (H1.f g 0) * qb β x) := by
    rw [integral_sub]
    · rw [L2.inner_eq, integral_const_mul, integral_qb hsec]
    · exact (L2.integrable_inner (𝕜 := ℂ) (H1.toL2 g) wa).congr
        (Eventually.of_forall fun x => by simp [RCLike.inner_apply])
    · exact hiq.const_mul _
  rw [e1]
  have hn := norm_nonneg g
  have := h3 β E hsec hE0.le haE (fun x => wa x * conj ((H1.toL2 g : ℝ → ℂ) x) - conj (H1.f g 0) * qb β x)
    0 (E * ‖g‖) (E * ‖g‖) 0 0 0 le_rfl (by positivity) (by positivity) le_rfl le_rfl le_rfl
    (by
      filter_upwards [hwa, H1.ae_eq g, ae_μp_pos] with x b1 b2 hx
      rw [b1, b2]
      have g2 : qb β x * P.er k x * conj (H1.f g x) - conj (H1.f g 0) * qb β x =
        qb β x * (P.er k x * conj (H1.f g x) - conj (H1.f g 0)) := by ring
      rw [g2, norm_mul]
      have g3 := hpt x hx
      rw [Real.sqrt_eq_rpow] at g3
      have g4 : ‖qb β x‖ ≤ (1 + E * x) * ‖qb β x‖ := le_mul_of_one_le_left (norm_nonneg _) (by
        have : 0 ≤ E * x := by positivity
        linarith)
      calc _ ≤ ((1 + E * x) * ‖qb β x‖) * (E * ‖g‖ * x ^ (1/2:ℝ) + E * ‖g‖ * x) := by gcongr
        _ = _ := by ring)
  refine this.trans ?_
  calc _ = K3 * (E * ‖g‖ * a ^ (-(3/4):ℝ) + E * ‖g‖ * a ^ (-1:ℝ)) := by ring
    _ ≤ K3 * (E * ‖g‖ * a ^ (-(3/4):ℝ) + E * ‖g‖ * a ^ (-(3/4):ℝ)) := by gcongr
    _ = _ := by ring

/-- `β = (ϖ/b²)^{-1/2}`: relation between the layer parameter and `ϖ` -/
structure Rel (P : Prof c C) (ϖ β : ℂ) : Prop where
  sec : Sec β
  rel : ϖ * β ^ 2 = P.b ^ 2

theorem Rel.nrm {P : Prof c C} {ϖ β : ℂ} (h : Rel P ϖ β) : ‖ϖ‖ = P.b ^ 2 * ((‖β‖ ^ (-(1/2):ℝ)) ^ 4) := by
  have h1 := congrArg norm h.rel
  have ha := h.sec.norm_pos
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  have h2 : (‖β‖ ^ (-(1/2):ℝ)) ^ 4 = (‖β‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_natCast, ← Real.rpow_neg ha.le]; norm_num
  rw [h2, ← h1]; field_simp

theorem Rel.ne {P : Prof c C} {ϖ β : ℂ} (h : Rel P ϖ β) : ϖ ≠ 0 := fun h0 => by
  have := h.rel; have hb := P.b_pos
  rw [h0, zero_mul] at this
  have h1 : (P.b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  exact pow_ne_zero 2 h1 this.symm

theorem rel_real (P : Prof c C) {a : ℝ} (ha : 0 < a) : Rel P ((P.b ^ 2 * ((a ^ (-(1/2):ℝ)) ^ 4) : ℝ) : ℂ) (a : ℂ) := by
  refine ⟨⟨by simpa, by simp [abs_of_pos ha]; linarith⟩, ?_⟩
  have h2 : (a ^ (-(1/2):ℝ)) ^ 4 = (a ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_natCast, ← Real.rpow_neg ha.le]; norm_num
  rw [h2]; push_cast; field_simp

/-- `⟨T_ϖ e, g⟩ = C₀ β^{-1/2} ḡ(0) + O(|β|^{-3/4})` -/
theorem Tw_e (hc : 0 < c) (hC : 1 ≤ C) {ka kb : ℝ} (hka : 0 < ka) (hkab : ka ≤ kb) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ) (ϖ β : ℂ), ka ≤ k → k ≤ kb →
    Rel P ϖ β → 0 ≤ ϖ.re → K ≤ ‖β‖ → ∀ g : H1,
      ‖⟪H1.toL2 g, Tw P k ϖ (H1.toL2 (P.e k))⟫ - conj (H1.f g 0) * (C0 * β ^ (-(1/2) : ℂ))‖ ≤ K * ‖β‖ ^ (-(3/4) : ℝ) * ‖g‖ := by
  have hkb := hka.trans_le hkab
  have hC0 : 0 < C := by linarith
  obtain ⟨KE, hKE, hEB⟩ := EB_of hc hC kb hkb
  obtain ⟨K1, hK1, h1⟩ := kin_res hc hC kb hkb
  obtain ⟨K2, hK2, h2⟩ := wa_pair hc hC
  set E := KE / ka with hE
  have hE0 : 0 < E := by positivity
  set M := K1 * E * (1 + C ^ 2 * (1 + (√ka)⁻¹)) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨K2 * E + 2 * M / c + 1 + E ^ 2, by have := sq_nonneg E; have : 0 < K2 * E := by positivity
                                             have : 0 < 2 * M / c := by positivity
                                             linarith, fun P k ϖ β hka' hkb' hr hϖ hβ g => ?_⟩
  have hk := hka.trans_le hka'
  have hsec := hr.sec
  have hn2 := sq_nonneg E
  have p1 : 0 < K2 * E := by positivity
  have p2 : 0 < 2 * M / c := by positivity
  have hb := P.b_pos; have hbc := P.b_ge; have hbC := P.b_le
  set a := ‖β‖ with ha
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have haE : E ≤ √a := by rw [← Real.sqrt_sq hE0.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hEk : EB P k E := (hEB P k hk hkb').1.mono (by rw [hE]; exact div_le_div_of_nonneg_left (by linarith) hka hka')
  have t1 := h2 P k E β hsec hk hEk ha1 haE g
  have hs : ‖ϖ‖ = P.b ^ 2 * a ^ (-2:ℝ) := by
    have : (a ^ (-(1/2):ℝ)) ^ 4 = a ^ (-2:ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
    rw [hr.nrm, ← ha, this]
  have hs0 : 0 < ‖ϖ‖ := by rw [hs]; positivity
  set ξ := xiT P k ϖ (H1.toL2 (P.e k)) with hξ
  set δ : H10 := xiA P hsec k - ξ with hδ
  -- the residual equation for δ
  have q1 := h1 P k E β 1 ϖ hsec hk hkb' ha1 hEk (by rw [one_mul]; exact hr.rel) δ
  have q2 : ϖ * ipk k (xiA P hsec k : H1) δ - 1 * ⟪H1.toL2 (δ:H1), mulL P.F (wv P (P.e k) (xiA P hsec k))⟫ = ⟪δ, AT P k ϖ δ⟫ := by
    have r1 := xiT_weak P hk hϖ hr.ne (H1.toL2 (P.e k)) δ
    have r2 : wv P (P.e k) (xiA P hsec k) = H1.toL2 (P.e k) - FH P (xiA P hsec k) := rfl
    rw [Tw_apply, ← hξ] at r1
    rw [inner_AT, r2, one_mul, ← mulL_symm P.bddF, ← FH_apply]
    have r3 : ipk k (xiA P hsec k : H1) δ = ipk k (δ : H1) δ + ipk k (ξ : H1) δ := by
      rw [← ipk_add_left]; congr 1; rw [hδ]; simp
    have r4 : FH P δ = FH P (xiA P hsec k) - FH P ξ := by rw [hδ, map_sub]
    have r5 : ⟪FH P δ, FH P δ⟫ = ⟪FH P δ, FH P (xiA P hsec k)⟫ - ⟪FH P δ, FH P ξ⟫ := by rw [← inner_sub_right, ← r4]
    rw [r3, mul_add, ← r1, r5]
    simp only [inner_sub_right]; ring
  rw [q2] at q1
  have q3 := half_le (sq_nonneg ‖FH P δ‖) (nk2_nonneg k (δ : H1)) hϖ
  rw [← AT_self] at q3
  have hN := nk_nonneg k (δ : H1)
  set N := nk k (δ : H1) with hNd
  rw [← nk_sq, ← hNd] at q3
  have hbr : ‖(1:ℂ)‖ * a ^ (-(7/4) : ℝ) + ‖ϖ‖ * (a ^ ((1/4) : ℝ) + (√k)⁻¹) ≤ (1 + C ^ 2 * (1 + (√ka)⁻¹)) * a ^ (-(7/4):ℝ) := by
    rw [norm_one, one_mul, hs]
    have g1 : a ^ (-2:ℝ) * a ^ ((1/4):ℝ) = a ^ (-(7/4):ℝ) := by rw [← Real.rpow_add ha0]; norm_num
    have g2 : a ^ (-2:ℝ) ≤ a ^ (-(7/4):ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    have g3 : (√k)⁻¹ ≤ (√ka)⁻¹ := inv_anti₀ (Real.sqrt_pos.2 hka) (Real.sqrt_le_sqrt hka')
    have g4 : 0 ≤ (√k)⁻¹ := by positivity
    calc _ = a ^ (-(7/4):ℝ) + P.b ^ 2 * (a ^ (-2:ℝ) * a ^ ((1/4):ℝ) + a ^ (-2:ℝ) * (√k)⁻¹) := by ring
      _ ≤ a ^ (-(7/4):ℝ) + C ^ 2 * (a ^ (-(7/4):ℝ) + a ^ (-(7/4):ℝ) * (√ka)⁻¹) := by rw [g1]; gcongr
      _ = _ := by ring
  have q4 : ‖⟪δ, AT P k ϖ δ⟫‖ ≤ M * a ^ (-(7/4):ℝ) * N := by
    refine q1.trans ((mul_le_mul_of_nonneg_left hbr (by positivity)).trans (le_of_eq ?_))
    rw [hM]; ring
  set r := M * a ^ (-(7/4):ℝ) with hrr
  have hr0 : 0 < r := by positivity
  have q5 : ‖FH P δ‖ ^ 2 + ‖ϖ‖ * N ^ 2 ≤ 2 * (r * N) := q3.trans (by gcongr)
  have q6 : ‖FH P δ‖ ^ 2 ≤ r ^ 2 / ‖ϖ‖ := by
    rw [le_div_iff₀ hs0]; nlinarith [sq_nonneg (‖ϖ‖ * N - r)]
  have q7 : ‖FH P δ‖ ≤ M / c * a ^ (-(3/4):ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    refine q6.trans ?_
    rw [div_le_iff₀ hs0, hs, hrr]
    have g1 : a ^ (-(7/4):ℝ) = a ^ (-(3/4):ℝ) * a ^ (-1:ℝ) := by rw [← Real.rpow_add ha0]; norm_num
    have g2 : a ^ (-2:ℝ) = (a ^ (-1:ℝ)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
    rw [g1, g2]
    have g3 : 1 ≤ (P.b / c) ^ 2 := one_le_pow₀ (by rw [le_div_iff₀ hc]; linarith)
    calc _ = (M * a ^ (-(3/4):ℝ) * a ^ (-1:ℝ)) ^ 2 * 1 := by ring
      _ ≤ (M * a ^ (-(3/4):ℝ) * a ^ (-1:ℝ)) ^ 2 * (P.b / c) ^ 2 := by gcongr
      _ = _ := by field_simp
  have e2 : Tw P k ϖ (H1.toL2 (P.e k)) = wv P (P.e k) (xiA P hsec k) + FH P δ := by
    rw [Tw_apply, ← hξ, hδ, map_sub]; unfold wv; rw [← FH_apply]; abel
  rw [e2, inner_add_right]
  have t2 : ‖⟪H1.toL2 g, FH P δ⟫‖ ≤ ‖g‖ * (M / c * a ^ (-(3/4):ℝ)) := by
    refine (norm_inner_le_norm _ _).trans ?_
    have : ‖H1.toL2 g‖ ≤ ‖g‖ := by
      have := H1.norm_sq g
      apply le_of_sq_le_sq _ (norm_nonneg _); nlinarith [sq_nonneg ‖H1.d g‖]
    gcongr
  have hg := norm_nonneg g
  have hap : 0 < a ^ (-(3/4):ℝ) := by positivity
  calc _ = ‖(⟪H1.toL2 g, wv P (P.e k) (xiA P hsec k)⟫ - conj (H1.f g 0) * (C0 * β ^ (-(1/2) : ℂ))) + ⟪H1.toL2 g, FH P δ⟫‖ := by congr 1; ring
    _ ≤ K2 * E * a ^ (-(3/4) : ℝ) * ‖g‖ + ‖g‖ * (M / c * a ^ (-(3/4):ℝ)) := (norm_add_le _ _).trans (add_le_add t1 t2)
    _ = (K2 * E + M / c) * (a ^ (-(3/4) : ℝ) * ‖g‖) := by ring
    _ ≤ (K2 * E + 2 * M / c + 1 + E ^ 2) * (a ^ (-(3/4) : ℝ) * ‖g‖) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 0 < M / c := by positivity
      have e : 2 * M / c = 2 * (M / c) := by ring
      linarith
    _ = _ := by ring

theorem norm_pow_half {β : ℂ} (h : Sec β) : ‖β ^ (-(1/2) : ℂ)‖ = ‖β‖ ^ (-(1/2):ℝ) := by
  have h0 : β ≠ 0 := norm_pos_iff.1 h.norm_pos
  have := Complex.norm_cpow_of_ne_zero h0 (-(1/2) : ℂ)
  rw [this]; simp

/-- **Lemma 3.5**, asymptotic formula, with the rate `O(ℓ_ϖ^{3/2})` in place of `o(ℓ_ϖ)`; here
`β^{-1/2} = (ϖ/b²)^{1/4}` and `ℓ_ϖ = |β|^{-1/2}`. -/
theorem Tw_asym (hc : 0 < c) (hC : 1 ≤ C) {ka kb : ℝ} (hka : 0 < ka) (hkab : ka ≤ kb) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ) (ϖ β : ℂ), ka ≤ k → k ≤ kb →
    Rel P ϖ β → 0 ≤ ϖ.re → K ≤ ‖β‖ → ∀ f g : H1,
      ‖⟪H1.toL2 g, Tw P k ϖ (H1.toL2 f)⟫ - H1.f f 0 * conj (H1.f g 0) * (C0 * β ^ (-(1/2) : ℂ))‖ ≤ K * ‖β‖ ^ (-(3/4) : ℝ) * (‖f‖ * ‖g‖) := by
  have hkb := hka.trans_le hkab
  have hC0 : 0 < C := by linarith
  obtain ⟨K1, hK1, h1⟩ := Tw_e hc hC hka hkab
  obtain ⟨K2, hK2, h2⟩ := JT_H10 hc hC kb hkb
  obtain ⟨K3, c3, hK3, -, h3⟩ := compact_k (C := C) hc hC hka hkab
  have hC0p := C0_pos
  set M := K3 * (C0 + K1) + 1 with hM
  have hM0 : 1 ≤ M := by have : 0 < K3 * (C0 + K1) := by positivity
                         linarith
  set Q := 2 * (√M * (√K2 * (1 + K3))) with hQ
  have hQ0 : 0 < Q := by positivity
  set R := 2 * ((√K2 * (1 + K3)) * (√K2 * (1 + K3))) with hR
  have hR0 : 0 < R := by positivity
  refine ⟨K1 + 2 * Q * K3 + Q + R + 1, by nlinarith, fun P k ϖ β hka' hkb' hr hϖ hβ f g => ?_⟩
  have hk := hka.trans_le hka'
  set a := ‖β‖ with ha
  have hQK : 0 < Q * K3 := by positivity
  have ha1 : K1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have ha2 : 1 ≤ a := by linarith
  have hen := (h3 P k hka' hkb').2.1
  set l := a ^ (-(1/2):ℝ) with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha2 (by norm_num)
  have hnm := hr.nrm
  rw [← ha, ← hl] at hnm
  -- the real quadratic form at `e`
  have je : JT P k ‖ϖ‖ (H1.toL2 (P.e k)) (xiT P k (‖ϖ‖:ℝ) (H1.toL2 (P.e k))) ≤ M * l := by
    have hs0 : 0 < ‖ϖ‖ := norm_pos_iff.2 hr.ne
    have r1 := (Tw_min P hk hs0 (H1.toL2 (P.e k))).1
    have rr := rel_real P ha0
    rw [← hl, ← hnm] at rr
    have r2 := h1 P k _ _ hka' hkb' rr (by rw [Complex.ofReal_re]; exact hs0.le) (by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]; exact ha1) (P.e k)
    have nn : ‖((a:ℝ):ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
    rw [r1, (P.outer hk).e0, map_one, one_mul, nn] at r2
    have r3 : ‖(C0:ℂ) * (a:ℂ) ^ (-(1/2) : ℂ)‖ = C0 * l := by
      rw [norm_mul, norm_pow_half rr.sec, nn, Complex.norm_real, Real.norm_of_nonneg hC0p.le]
    have r4 := norm_le_norm_add_norm_sub' (JT P k ‖ϖ‖ (H1.toL2 (P.e k)) (xiT P k (‖ϖ‖:ℝ) (H1.toL2 (P.e k))) : ℂ) ((C0:ℂ) * (a:ℂ) ^ (-(1/2) : ℂ))
    rw [r3, Complex.norm_real, Real.norm_of_nonneg (JT_nonneg P k hs0.le _ _)] at r4
    have r5 : a ^ (-(3/4):ℝ) ≤ l := Real.rpow_le_rpow_of_exponent_le ha2 (by norm_num)
    calc _ ≤ C0 * l + K1 * l * K3 := r4.trans (by gcongr; exact r2.trans (by gcongr))
      _ ≤ K3 * (C0 * l) + K1 * l * K3 := add_le_add_left (le_mul_of_one_le_left (by positivity) hK3) _
      _ ≤ _ := by rw [hM]; linarith
  have je' : √(JT P k ‖ϖ‖ (H1.toL2 (P.e k)) (xiT P k (‖ϖ‖:ℝ) (H1.toL2 (P.e k)))) ≤ √M * √l := by
    rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt je
  -- the real quadratic form on `H¹₀`
  have jx : ∀ u : H1, ∃ ζ : H10, √(JT P k ‖ϖ‖ (H1.toL2 (u - H1.f u 0 • P.e k)) ζ) ≤ √K2 * (1 + K3) * l * ‖u‖ := by
    intro u
    obtain ⟨ζ, hζ⟩ := h2 P k l hk hkb' hl0 hl1 ⟨u - H1.f u 0 • P.e k, sub_mem hk u⟩
    refine ⟨ζ, ?_⟩
    rw [hnm]
    have q1 : ‖u - H1.f u 0 • P.e k‖ ≤ (1 + K3) * ‖u‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul]
      have := H1.f_norm_le u 0
      calc _ ≤ ‖u‖ + ‖u‖ * K3 := by gcongr
        _ = _ := by ring
    apply Real.sqrt_le_iff.2 ⟨by positivity, hζ.trans ?_⟩
    calc _ ≤ K2 * l ^ 2 * ((1 + K3) * ‖u‖) ^ 2 := by gcongr
      _ = _ := by rw [show (√K2 * (1 + K3) * l * ‖u‖) ^ 2 = √K2 ^ 2 * ((1 + K3) * l * ‖u‖) ^ 2 by ring, Real.sq_sqrt hK2.le]; ring
  obtain ⟨ζf, hζf⟩ := jx f
  obtain ⟨ζg, hζg⟩ := jx g
  have hl32 : √l * l = a ^ (-(3/4):ℝ) := by
    rw [Real.sqrt_eq_rpow, hl, ← Real.rpow_mul ha0.le, ← Real.rpow_add ha0]; norm_num
  have hl2 : l * l ≤ a ^ (-(3/4):ℝ) := by
    rw [hl, ← Real.rpow_add ha0]; exact Real.rpow_le_rpow_of_exponent_le ha2 (by norm_num)
  set χf := f - H1.f f 0 • P.e k with hχf
  set χg := g - H1.f g 0 • P.e k with hχg
  have t1 := h1 P k ϖ β hka' hkb' hr hϖ ha1 g
  have t2 : ‖⟪H1.toL2 (P.e k), Tw P k ϖ (H1.toL2 χf)⟫‖ ≤ Q * a ^ (-(3/4):ℝ) * ‖f‖ := by
    refine (Tw_pair P hk hϖ hr.ne _ _ ζf (xiT P k (‖ϖ‖:ℝ) (H1.toL2 (P.e k)))).trans ?_
    calc _ ≤ 2 * ((√K2 * (1 + K3) * l * ‖f‖) * (√M * √l)) := by gcongr
      _ = Q * (√l * l) * ‖f‖ := by rw [hQ]; ring
      _ = _ := by rw [hl32]
  have t3 : ‖⟪H1.toL2 χg, Tw P k ϖ (H1.toL2 χf)⟫‖ ≤ R * a ^ (-(3/4):ℝ) * (‖f‖ * ‖g‖) := by
    refine (Tw_pair P hk hϖ hr.ne _ _ ζf ζg).trans ?_
    calc _ ≤ 2 * ((√K2 * (1 + K3) * l * ‖f‖) * (√K2 * (1 + K3) * l * ‖g‖)) := by gcongr
      _ = R * (l * l) * (‖f‖ * ‖g‖) := by rw [hR]; ring
      _ ≤ _ := by gcongr
  have hff : f = H1.f f 0 • P.e k + χf := by rw [hχf]; abel
  have hgg : g = H1.f g 0 • P.e k + χg := by rw [hχg]; abel
  have e1 : ⟪H1.toL2 g, Tw P k ϖ (H1.toL2 f)⟫ = H1.f f 0 * ⟪H1.toL2 g, Tw P k ϖ (H1.toL2 (P.e k))⟫ +
      conj (H1.f g 0) * ⟪H1.toL2 (P.e k), Tw P k ϖ (H1.toL2 χf)⟫ + ⟪H1.toL2 χg, Tw P k ϖ (H1.toL2 χf)⟫ := by
    have g1 : Tw P k ϖ (H1.toL2 f) = H1.f f 0 • Tw P k ϖ (H1.toL2 (P.e k)) + Tw P k ϖ (H1.toL2 χf) := by
      rw [← map_smul, ← map_smul, ← map_add, ← map_add, ← hff]
    have g2 : H1.toL2 g = H1.f g 0 • H1.toL2 (P.e k) + H1.toL2 χg := by rw [← map_smul, ← map_add, ← hgg]
    rw [g1, inner_add_right, inner_smul_right, add_assoc]
    nth_rewrite 2 [g2]
    rw [inner_add_left, inner_smul_left]
  have e2 : ⟪H1.toL2 g, Tw P k ϖ (H1.toL2 f)⟫ - H1.f f 0 * conj (H1.f g 0) * (C0 * β ^ (-(1/2) : ℂ)) =
      H1.f f 0 * (⟪H1.toL2 g, Tw P k ϖ (H1.toL2 (P.e k))⟫ - conj (H1.f g 0) * (C0 * β ^ (-(1/2) : ℂ))) +
      conj (H1.f g 0) * ⟪H1.toL2 (P.e k), Tw P k ϖ (H1.toL2 χf)⟫ + ⟪H1.toL2 χg, Tw P k ϖ (H1.toL2 χf)⟫ := by rw [e1]; ring
  rw [e2]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  have f1 := H1.f_norm_le f 0; have f2 := H1.f_norm_le g 0
  have hap : 0 < a ^ (-(3/4):ℝ) := by positivity
  calc _ ≤ ‖f‖ * (K1 * a ^ (-(3/4):ℝ) * ‖g‖) + ‖g‖ * (Q * a ^ (-(3/4):ℝ) * ‖f‖) + R * a ^ (-(3/4):ℝ) * (‖f‖ * ‖g‖) := by gcongr
    _ = (K1 + Q + R) * (a ^ (-(3/4):ℝ) * (‖f‖ * ‖g‖)) := by ring
    _ ≤ (K1 + 2 * Q * K3 + Q + R + 1) * (a ^ (-(3/4):ℝ) * (‖f‖ * ‖g‖)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    _ = _ := by ring

end

end Tearing
