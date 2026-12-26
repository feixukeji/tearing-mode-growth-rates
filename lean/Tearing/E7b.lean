import Tearing.E7a

/-! # The scalar equation at `k = k_c` when `V e = P j` (Proposition 3.7) -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem mulH_bd {m m' : ℝ → ℝ} (h : C1b m m') : ∃ K, 0 < K ∧ ∀ u : H1, ‖mulH h u‖ ≤ K * ‖u‖ := by
  refine ⟨2 * ‖mulL m‖ + ‖mulL m'‖ + 1, by positivity, fun u => ?_⟩
  have h1 := H1.norm_sq (mulH h u)
  have hu := H1.norm_sq u
  have n1 : ‖H1.toL2 u‖ ≤ ‖u‖ := by apply le_of_sq_le_sq _ (norm_nonneg _); nlinarith [sq_nonneg ‖H1.d u‖]
  have n2 : ‖H1.d u‖ ≤ ‖u‖ := by apply le_of_sq_le_sq _ (norm_nonneg _); nlinarith [sq_nonneg ‖H1.toL2 u‖]
  have a1 : ‖H1.toL2 (mulH h u)‖ ≤ ‖mulL m‖ * ‖u‖ := by
    rw [mulH_toL2]; exact ((mulL m).le_opNorm _).trans (by gcongr)
  have a2 : ‖H1.d (mulH h u)‖ ≤ ‖mulL m'‖ * ‖u‖ + ‖mulL m‖ * ‖u‖ := by
    rw [mulH_dL2]
    exact (norm_add_le _ _).trans (add_le_add (((mulL m').le_opNorm _).trans (by gcongr)) (((mulL m).le_opNorm _).trans (by gcongr)))
  have p1 := norm_nonneg (H1.toL2 (mulH h u)); have p2 := norm_nonneg (H1.d (mulH h u))
  have : ‖mulH h u‖ ≤ ‖H1.toL2 (mulH h u)‖ + ‖H1.d (mulH h u)‖ := by
    apply le_of_sq_le_sq _ (by positivity); nlinarith
  have := norm_nonneg u
  nlinarith

/-- elimination of the displacement: the reduced equation -/
theorem reduce (P : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) {U : HH}
    (h : ∀ ζ : H10, ⟪HH.mk 0 ζ, PcOp P k η z U⟫ = 0) :
    (HH.p1 U = 0 → U = 0) ∧ ∀ χ : H1, ⟪HH.mk χ 0, PcOp P k η z U⟫ = Qs P k (HH.p1 U) χ +
      ⟪H1.toL2 χ, Tw P k (η * z / k ^ 2) ((z / η : ℂ) • H1.toL2 (HH.p1 U) + mulL P.V (H1.toL2 (HH.p1 U)))⟫ := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hϖ0 : (η * z / k ^ 2 : ℂ) ≠ 0 := by positivity
  have hϖ : 0 ≤ (η * z / k ^ 2 : ℂ).re := by
    rw [show (η * z / k ^ 2 : ℂ) = ((η / k ^ 2 : ℝ) : ℂ) * z by push_cast; ring, Complex.re_ofReal_mul]; positivity
  set f := (z / η : ℂ) • H1.toL2 (HH.p1 U) + mulL P.V (H1.toL2 (HH.p1 U)) with hf
  have e1 : (z / η : ℂ) • wv P (HH.p1 U) (HH.x U) + mulL P.V (H1.toL2 (HH.p1 U)) = f - FH P ((z / η : ℂ) • HH.p2 U) := by
    rw [map_smul, FH_apply, ← HH.x_eq, hf, wv, smul_sub]; abel
  have h1 : (z / η : ℂ) • HH.p2 U = xiT P k (η * z / k ^ 2) f := by
    refine xiT_unique P hk hϖ hϖ0 fun ζ => ?_
    have := h ζ
    rw [inner_PcOp] at this
    simp only [Pc, HH.p1_mk, HH.x_mk] at this
    rw [e1, Qs_zero_right, zero_add, show wv P 0 (ζ:H1) = -FH P ζ by unfold wv; rw [map_zero, zero_sub]; rfl, inner_neg_left] at this
    rw [Submodule.coe_smul, ipk_smul_left, ← HH.x_eq]
    have e : (η * z / k ^ 2 * (z / η * ipk k (HH.x U) ζ) : ℂ) = z ^ 2 / k ^ 2 * ipk k (HH.x U) ζ := by field_simp
    rw [e]; linear_combination -this
  have h2 : (z / η : ℂ) • wv P (HH.p1 U) (HH.x U) + mulL P.V (H1.toL2 (HH.p1 U)) = Tw P k (η * z / k ^ 2) f := by
    rw [e1, h1, Tw_apply]
  refine ⟨fun h0 => ?_, fun χ => ?_⟩
  · have hf0 : f = 0 := by rw [hf, h0]; simp
    rw [hf0] at h1
    have : (z / η : ℂ) • HH.p2 U = 0 := by rw [h1]; unfold xiT; simp
    have h3 : HH.p2 U = 0 := (smul_eq_zero.1 this).resolve_left (div_ne_zero hz0 hηc)
    refine HH.ext' (by rw [h0, map_zero]) ?_
    rw [HH.x_eq, h3]; simp
  · rw [inner_PcOp]
    simp only [Pc, HH.p1_mk, HH.x_mk]
    rw [h2, show wv P χ ((0:H10):H1) = H1.toL2 χ by unfold wv; simp, show ipk k (HH.x U) ((0:H10):H1) = 0 by unfold ipk; simp]
    ring

theorem JT_e (hc : 0 < c) (hC : 1 ≤ C) {k : ℝ} (hk : 0 < k) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (ϖ β : ℂ), Rel P ϖ β → 0 ≤ ϖ.re → K ≤ ‖β‖ →
    ∃ ζ : H10, √(JT P k ‖ϖ‖ (H1.toL2 (P.e k)) ζ) ≤ K * ‖β‖ ^ (-(1/4):ℝ) := by
  obtain ⟨K1, hK1, h1⟩ := Tw_e hc hC hk le_rfl
  obtain ⟨K3, c3, hK3, -, h3⟩ := compact_k (C := C) hc hC hk le_rfl
  have hC0p := C0_pos
  set M := C0 + K1 * K3 with hM
  have hM1 : 1 ≤ M := by nlinarith
  refine ⟨K1 + √M, by have := Real.sqrt_nonneg M; linarith, fun P ϖ β hr hϖ hβ => ?_⟩
  have hsM := Real.sqrt_nonneg M
  set a := ‖β‖ with ha
  have ha1 : K1 ≤ a := by linarith
  have ha2 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hen := (h3 P k le_rfl le_rfl).2.1
  have hs0 : 0 < ‖ϖ‖ := norm_pos_iff.2 hr.ne
  have hnm := hr.nrm
  have r1 := (Tw_min P hk hs0 (H1.toL2 (P.e k))).1
  have rr := rel_real P ha0
  rw [← hnm] at rr
  have nn : ‖((a:ℝ):ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have r2 := h1 P k _ _ le_rfl le_rfl rr (by rw [Complex.ofReal_re]; exact hs0.le) (by rw [nn]; exact ha1) (P.e k)
  rw [r1, (P.outer hk).e0, map_one, one_mul, nn] at r2
  have r3 : ‖(C0:ℂ) * (a:ℂ) ^ (-(1/2) : ℂ)‖ = C0 * a ^ (-(1/2):ℝ) := by
    rw [norm_mul, norm_pow_half rr.sec, nn, Complex.norm_real, Real.norm_of_nonneg hC0p.le]
  have r4 := norm_le_norm_add_norm_sub' (JT P k ‖ϖ‖ (H1.toL2 (P.e k)) (xiT P k (‖ϖ‖:ℝ) (H1.toL2 (P.e k))) : ℂ) ((C0:ℂ) * (a:ℂ) ^ (-(1/2) : ℂ))
  rw [r3, Complex.norm_real, Real.norm_of_nonneg (JT_nonneg P k hs0.le _ _)] at r4
  have r5 : a ^ (-(3/4):ℝ) ≤ a ^ (-(1/2):ℝ) := Real.rpow_le_rpow_of_exponent_le ha2 (by norm_num)
  refine ⟨xiT P k (‖ϖ‖:ℝ) (H1.toL2 (P.e k)), Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
  have r6 : (a ^ (-(1/4):ℝ)) ^ 2 = a ^ (-(1/2):ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
  rw [mul_pow, r6]
  calc _ ≤ C0 * a ^ (-(1/2):ℝ) + K1 * a ^ (-(1/2):ℝ) * K3 := r4.trans (add_le_add_right (r2.trans (by gcongr)) _)
    _ = √M ^ 2 * a ^ (-(1/2):ℝ) := by rw [Real.sq_sqrt (by linarith), hM]; ring
    _ ≤ _ := by gcongr; linarith

theorem βz_Rel (P : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) : Rel P (η * z / k ^ 2) (βz P.b k η z) := by
  refine ⟨βz_sec P.b_pos hk hη hz, ?_⟩
  have h := βz_rel (b := P.b) hk hη hz
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have : (z / η : ℂ) * (η * z / k ^ 2 * βz P.b k η z ^ 2) = z / η * P.b ^ 2 := by rw [← h]; field_simp
  exact mul_left_cancel₀ (div_ne_zero hz0 hηc) this

set_option maxHeartbeats 1000000 in
theorem est7 (P : Prof c C) {V1 : ℝ → ℝ} (hV : C1b P.V V1) {k : ℝ} (hk : 0 < k) (hD : P.D k = 0) {j : L2}
    (hj : Pk P k j = mulL P.V (H1.toL2 (P.e k))) {Z2 : ℝ} (hZ2 : 0 < Z2) :
    ∃ K η1, 0 < K ∧ 0 < η1 ∧ η1 ≤ 1 ∧ ∀ (η : ℝ) (z t : ℂ) (U : HH), 0 < η → η ≤ η1 → 0 < z.re → ‖z‖ ≤ Z2 * η ^ 7 →
      (∀ W, ⟪W, PcOp P k η z U⟫ = t * conj (HH.p0 W)) → (HH.p0 U = 0 → U = 0) ∧
      ‖t - HH.p0 U * (C0 * (βz P.b k η z ^ (-(1/2) : ℂ) * (z / η)) + η * z / k ^ 2 * ⟪H1.toL2 (P.e k), j⟫)‖ ≤ K * η ^ 9 * ‖HH.p0 U‖ := by
  have hc := P.c_pos; have hC := P.C_ge
  obtain ⟨K1, hK1, h1⟩ := Tw_asym hc hC hk le_rfl
  obtain ⟨K5, hK5, h5⟩ := JT_e hc hC hk
  obtain ⟨K3, c0, hK3, hc0, h3⟩ := compact_k (C := C) hc hC hk le_rfl
  obtain ⟨-, -, -, hcoer⟩ := h3 P k le_rfl le_rfl
  obtain ⟨Kv, hKv, hKvb⟩ := mulH_bd hV
  have hb := P.b_pos
  set Ke := ‖P.e k‖ with hKe
  set J := ‖j‖ with hJ
  have hKe0 : 0 ≤ Ke := norm_nonneg _
  have hJ0 : 0 ≤ J := norm_nonneg _
  set a0 := P.b * k / √Z2 with ha0d
  have ha0 : 0 < a0 := by positivity
  set L := a0 ^ (-(3/4):ℝ) with hL
  set L1 := a0 ^ (-(1/4):ℝ) with hL1
  have hL0 : 0 < L := by positivity
  have hL10 : 0 < L1 := by positivity
  set M6 := 2 / c0 * (Z2 * K1 * L * Ke + 3 * Z2 / k ^ 2 * J) with hM6
  have hM60 : 0 ≤ M6 := by positivity
  set S := 2 * Z2 + K1 * L * Kv with hS
  have hS0 : 0 < S := by positivity
  set K := Z2 * K1 * L * Ke ^ 2 + Z2 / k ^ 2 * (2 * J * (K5 * L1)) + K1 * L * (Z2 + Kv) * Ke * M6 with hK
  have hK0 : 0 ≤ K := by positivity
  set η1 := min 1 (min (a0 / (K1 + K5)) (c0 / (2 * S))) with hη1
  refine ⟨K + 1, η1, by positivity, lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, fun η z t U hη hηs hz hzn hU => ?_⟩
  have e1 : η ≤ 1 := hηs.trans (min_le_left _ _)
  have e2 : η ≤ a0 / (K1 + K5) := hηs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : η ≤ c0 / (2 * S) := hηs.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at e2 e3
  have hr := βz_Rel P hk hη hz
  have hβn := βz_norm (η := η) (z := z) hb hk
  set β := βz P.b k η z with hβ
  set ϖ : ℂ := η * z / k ^ 2 with hϖd
  have hz0 : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hϖ : 0 ≤ ϖ.re := by
    rw [hϖd, show (η * z / k ^ 2 : ℂ) = ((η / k ^ 2 : ℝ) : ℂ) * z by push_cast; ring, Complex.re_ofReal_mul]; positivity
  have hϖn : ‖ϖ‖ ≤ Z2 / k ^ 2 * η ^ 8 := by
    rw [hϖd, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hη.le, Real.norm_of_nonneg hk.le]
    calc _ ≤ η * (Z2 * η ^ 7) / k ^ 2 := by gcongr
      _ = _ := by ring
  set σ : ℂ := z / η with hσ
  have hσn : ‖σ‖ ≤ Z2 * η ^ 6 := by
    rw [hσ, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le, div_le_iff₀ hη]; linarith
  set a := ‖β‖ with ha
  have haη : a0 / η ^ 4 ≤ a := by
    rw [hβn, ha0d, div_div]
    have : √(‖z‖ * η) ≤ √Z2 * η ^ 4 := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hZ2.le]
      calc _ ≤ Z2 * η ^ 7 * η := by gcongr
        _ = _ := by ring
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by positivity)) this
  have ha1 : K1 + K5 ≤ a := by
    refine le_trans ?_ haη
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ (K1 + K5) * η := by gcongr; exact pow_le_of_le_one hη.le e1 (by norm_num)
      _ ≤ _ := by linarith
  have hapos : 0 < a := by linarith
  have a34 : a ^ (-(3/4):ℝ) ≤ L * η ^ 3 := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) haη (by norm_num)).trans (le_of_eq ?_)
    rw [Real.div_rpow ha0.le (by positivity), Real.rpow_neg (by positivity : (0:ℝ) ≤ η ^ 4), ← Real.rpow_natCast, ← Real.rpow_mul hη.le, div_inv_eq_mul, hL, ← Real.rpow_natCast]; norm_num
  have a14 : a ^ (-(1/4):ℝ) ≤ L1 * η := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) haη (by norm_num)).trans (le_of_eq ?_)
    rw [Real.div_rpow ha0.le (by positivity), Real.rpow_neg (by positivity : (0:ℝ) ≤ η ^ 4), ← Real.rpow_natCast, ← Real.rpow_mul hη.le, div_inv_eq_mul, hL1]; norm_num
  obtain ⟨red0, red⟩ := reduce P hk hη hz (U := U) (fun ζ => by rw [hU]; simp [HH.p0_apply])
  set ψ := HH.p1 U with hψ
  set p := HH.p0 U with hp
  have hp1 : p = H1.f ψ 0 := HH.p0_apply U
  set e := P.e k with he
  have he0 : H1.f e 0 = 1 := (P.outer hk).e0
  set χ : H1 := ψ - p • e with hχ
  have hχ0 : H1.f χ 0 = 0 := by rw [hχ, H1.f_sub, H1.f_smul, he0, hp1]; ring
  have hχm : χ ∈ H10 := hχ0
  set T := Tw P k ϖ with hT
  set g : H1 := σ • χ + mulH hV χ with hg
  have hg0 : H1.f g 0 = 0 := by rw [hg, H1.f_add, H1.f_smul, mulH_f _ _ le_rfl, hχ0]; ring
  have hgn : ‖g‖ ≤ (Z2 + Kv) * ‖χ‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, add_mul]
    refine add_le_add ?_ (hKvb χ)
    have : Z2 * η ^ 6 ≤ Z2 := mul_le_of_le_one_right hZ2.le (pow_le_one₀ hη.le e1)
    gcongr; linarith
  have toL : ∀ u : H1, ‖H1.toL2 u‖ ≤ ‖u‖ := fun u => by
    have := H1.norm_sq u
    apply le_of_sq_le_sq _ (norm_nonneg _); nlinarith [sq_nonneg ‖H1.d u‖]
  have b2 : ∀ u v : L2, ‖⟪u, T v⟫‖ ≤ 2 * (‖v‖ * ‖u‖) := fun u v => by
    have := Tw_pair P hk hϖ hr.ne v u 0 0
    rwa [JT_zero, JT_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
  have b1 : ∀ u v : H1, H1.f u 0 * conj (H1.f v 0) = 0 → ‖⟪H1.toL2 v, T (H1.toL2 u)⟫‖ ≤ K1 * (L * η ^ 3) * (‖u‖ * ‖v‖) := fun u v h => by
    have := h1 P k ϖ β le_rfl le_rfl hr hϖ (by linarith) u v
    rw [h, zero_mul, sub_zero] at this
    exact this.trans (by gcongr)
  have b3 : T (mulL P.V (H1.toL2 e)) = ϖ • (j - T j) := by rw [← hj]; exact Tw_Pk P hk hϖ hr.ne j
  have b5 : ‖⟪H1.toL2 e, T j⟫‖ ≤ 2 * J * (K5 * L1) * η := by
    obtain ⟨ζ, hζ⟩ := h5 P ϖ β hr hϖ (by linarith)
    have := Tw_pair P hk hϖ hr.ne j (H1.toL2 e) 0 ζ
    rw [JT_zero, Real.sqrt_sq (norm_nonneg _)] at this
    calc _ ≤ 2 * (J * (K5 * a ^ (-(1/4):ℝ))) := this.trans (by gcongr)
      _ ≤ 2 * (J * (K5 * (L1 * η))) := by gcongr
      _ = _ := by ring
  have hψe : ψ = p • e + χ := by rw [hχ]; abel
  have hf : σ • H1.toL2 ψ + mulL P.V (H1.toL2 ψ) = (p * σ) • H1.toL2 e + p • mulL P.V (H1.toL2 e) + H1.toL2 g := by
    rw [hψe, hg]; simp only [map_add, map_smul, mulH_toL2, smul_add, smul_smul]
    rw [mul_comm σ p]; abel
  have hTf : ∀ u : L2, ⟪u, T (σ • H1.toL2 ψ + mulL P.V (H1.toL2 ψ))⟫ = p * σ * ⟪u, T (H1.toL2 e)⟫ + p * (ϖ * (⟪u, j⟫ - ⟪u, T j⟫)) + ⟪u, T (H1.toL2 g)⟫ := fun u => by
    rw [hf, map_add, map_add, map_smul, map_smul, b3, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_sub_right]
  -- test with `χ`
  have t1 := red χ
  rw [hU, show HH.p0 (HH.mk χ 0) = 0 by rw [HH.p0_apply, HH.p1_mk, hχ0], map_zero, mul_zero, hTf] at t1
  have hQ : Qs P k ψ χ = (Qr P k χ : ℂ) := by
    rw [← Qs_self]; nth_rewrite 1 [hψe]
    rw [Qs_add_left, Qs_smul_left, Qs_e P hk, hD]; simp
  rw [hQ] at t1
  have hn := norm_nonneg χ
  have hpn := norm_nonneg p
  have hcχ := hcoer χ hχm
  have q1 : Qr P k χ ≤ ‖p‖ * (Z2 * η ^ 6) * (K1 * (L * η ^ 3) * (Ke * ‖χ‖)) + ‖p‖ * ((Z2 / k ^ 2 * η ^ 8) * (‖χ‖ * J + 2 * (J * ‖χ‖))) +
      (2 * (Z2 * η ^ 6) + K1 * (L * η ^ 3) * Kv) * ‖χ‖ ^ 2 := by
    have i0 : (Qr P k χ : ℂ) = -(p * σ * ⟪H1.toL2 χ, T (H1.toL2 e)⟫ + p * (ϖ * (⟪H1.toL2 χ, j⟫ - ⟪H1.toL2 χ, T j⟫)) + ⟪H1.toL2 χ, T (H1.toL2 g)⟫) := by linear_combination -t1
    have i1 : Qr P k χ ≤ ‖(Qr P k χ : ℂ)‖ := by rw [Complex.norm_real]; exact Real.le_norm_self _
    refine i1.trans ?_
    rw [i0, norm_neg]
    refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · rw [norm_mul, norm_mul]; gcongr; exact b1 e χ (by rw [hχ0]; simp)
    · rw [norm_mul, norm_mul]
      have l1 := toL χ
      have l2 : ‖⟪H1.toL2 χ, j⟫ - ⟪H1.toL2 χ, T j⟫‖ ≤ ‖χ‖ * J + 2 * (J * ‖χ‖) :=
        (norm_sub_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans (by gcongr)) ((b2 _ _).trans (by gcongr)))
      gcongr
    · rw [hg, map_add, map_smul, map_add, map_smul, inner_add_right, inner_smul_right]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, add_mul]
      have l1 := toL χ
      refine add_le_add ?_ ?_
      · calc _ ≤ Z2 * η ^ 6 * (2 * (‖χ‖ * ‖χ‖)) := by gcongr; exact (b2 _ _).trans (by gcongr)
          _ = _ := by ring
      · refine (b1 _ χ (by rw [hχ0]; simp)).trans ?_
        calc _ ≤ K1 * (L * η ^ 3) * (Kv * ‖χ‖ * ‖χ‖) := by gcongr; exact hKvb χ
          _ = _ := by ring
  have q2 : 2 * (Z2 * η ^ 6) + K1 * (L * η ^ 3) * Kv ≤ c0 / 2 := by
    have i1 : η ^ 6 ≤ η := pow_le_of_le_one hη.le e1 (by norm_num)
    have i2 : η ^ 3 ≤ η := pow_le_of_le_one hη.le e1 (by norm_num)
    calc _ ≤ 2 * (Z2 * η) + K1 * (L * η) * Kv := by gcongr
      _ = S * η := by rw [hS]; ring
      _ ≤ _ := by linarith
  have q3 : c0 / 2 * ‖χ‖ ^ 2 ≤ (c0 / 2 * (M6 * η ^ 8 * ‖p‖)) * ‖χ‖ := by
    have i1 := mul_le_mul_of_nonneg_right q2 (sq_nonneg ‖χ‖)
    have i2 : ‖p‖ * (Z2 * η ^ 6) * (K1 * (L * η ^ 3) * (Ke * ‖χ‖)) ≤ ‖p‖ * (Z2 * K1 * L * Ke) * η ^ 8 * ‖χ‖ := by
      have : η ^ 9 ≤ η ^ 8 := pow_le_pow_of_le_one hη.le e1 (by norm_num)
      calc _ = ‖p‖ * (Z2 * K1 * L * Ke) * η ^ 9 * ‖χ‖ := by ring
        _ ≤ _ := by gcongr
    have i3 : (c0 / 2 * (M6 * η ^ 8 * ‖p‖)) * ‖χ‖ = ‖p‖ * (Z2 * K1 * L * Ke) * η ^ 8 * ‖χ‖ + ‖p‖ * ((Z2 / k ^ 2 * η ^ 8) * (‖χ‖ * J + 2 * (J * ‖χ‖))) := by
      rw [hM6]; field_simp; ring
    rw [i3]; linarith
  have hχle : ‖χ‖ ≤ M6 * η ^ 8 * ‖p‖ := by
    rcases hn.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_left ?_ (by positivity : 0 < c0 / 2 * ‖χ‖)
      calc _ = c0 / 2 * ‖χ‖ ^ 2 := by ring
        _ ≤ _ := q3
        _ = _ := by ring
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, norm_zero, mul_zero] at hχle
    have : χ = 0 := norm_eq_zero.1 (le_antisymm hχle hn)
    apply red0; rw [hψe, h0, this]; simp
  -- test with `e`
  have t2 := red e
  have hQe : Qs P k ψ e = 0 := by
    rw [← Qs_conj, Qs_e P hk, hD]; simp
  rw [hU, show HH.p0 (HH.mk e 0) = 1 by rw [HH.p0_apply, HH.p1_mk, he0], map_one, mul_one, hTf, hQe, zero_add] at t2
  have t3 := h1 P k ϖ β le_rfl le_rfl hr hϖ (by linarith) e e
  rw [he0, map_one, one_mul, one_mul] at t3
  have t4 := b1 g e (by rw [hg0, zero_mul])
  have e5 : t - p * (C0 * (β ^ (-(1/2) : ℂ) * σ) + ϖ * ⟪H1.toL2 e, j⟫) = p * (σ * (⟪H1.toL2 e, T (H1.toL2 e)⟫ - C0 * β ^ (-(1/2) : ℂ))) -
      p * (ϖ * ⟪H1.toL2 e, T j⟫) + ⟪H1.toL2 e, T (H1.toL2 g)⟫ := by rw [t2]; ring
  rw [e5]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have f1 : ‖p‖ * (‖σ‖ * ‖⟪H1.toL2 e, T (H1.toL2 e)⟫ - C0 * β ^ (-(1/2) : ℂ)‖) ≤ ‖p‖ * ((Z2 * η ^ 6) * (K1 * (L * η ^ 3) * (Ke * Ke))) := by
    gcongr; exact t3.trans (by gcongr)
  have f2 : ‖p‖ * (‖ϖ‖ * ‖⟪H1.toL2 e, T j⟫‖) ≤ ‖p‖ * ((Z2 / k ^ 2 * η ^ 8) * (2 * J * (K5 * L1) * η)) := by gcongr
  have f3 : ‖⟪H1.toL2 e, T (H1.toL2 g)⟫‖ ≤ K1 * L * (Z2 + Kv) * Ke * M6 * η ^ 9 * ‖p‖ := by
    have : η ^ 11 ≤ η ^ 9 := pow_le_pow_of_le_one hη.le e1 (by norm_num)
    calc _ ≤ K1 * (L * η ^ 3) * ((Z2 + Kv) * (M6 * η ^ 8 * ‖p‖) * Ke) := t4.trans (by gcongr; exact hgn.trans (by gcongr))
      _ = K1 * L * (Z2 + Kv) * Ke * M6 * η ^ 11 * ‖p‖ := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ _ := add_le_add (add_le_add f1 f2) f3
    _ = K * η ^ 9 * ‖p‖ := by rw [hK]; ring
    _ ≤ _ := by gcongr; linarith

end

end Tearing
