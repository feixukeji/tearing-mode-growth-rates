import Tearing.EigB

/-! # Lemmas 3.2 and 3.3: bounds on the unstable spectrum (constant resistivity) -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- constants for `k` in a compact set -/
theorem compact_k (hc : 0 < c) (hC : 1 ≤ C) {ka kb : ℝ} (hka : 0 < ka) (hkab : ka ≤ kb) : ∃ K c0, 1 ≤ K ∧ 0 < c0 ∧
    ∀ (P : Prof c C) (k : ℝ), ka ≤ k → k ≤ kb → |P.D k| ≤ K ∧ ‖P.e k‖ ≤ K ∧
      (∀ U : HH, ‖Vψ P U‖ ≤ K * (‖HH.p0 U‖ + √(Qr P k (HH.p1 U - HH.p0 U • P.e k)))) ∧
      ∀ χ : H1, χ ∈ H10 → c0 * ‖χ‖ ^ 2 ≤ Qr P k χ := by
  have hkb : 0 < kb := hka.trans_le hkab
  have hC0 : 0 < C := by linarith
  obtain ⟨KE, hKE, hEB⟩ := EB_of hc hC kb hkb
  obtain ⟨Kv, hKv, hV⟩ := V_bounds hc hC kb hkb
  have hKE0 : 0 < KE := by linarith
  have hska : 0 < √ka := Real.sqrt_pos.2 hka
  refine ⟨1 + KE / ka + (KE / ka / √ka + KE / ka) + Kv * (KE / ka) + Kv * (√ka)⁻¹,
    ka ^ 2 / (ka ^ 2 + C) * min 1 (ka ^ 2), ?_, by
      exact mul_pos (by positivity) (lt_min one_pos (by positivity)), fun P k h1 h2 => ?_⟩
  · have a1 : 0 ≤ KE / ka := by positivity
    have a2 : 0 ≤ KE / ka / √ka := by positivity
    have a3 : 0 ≤ Kv * (KE / ka) := by positivity
    have a4 : 0 ≤ Kv * (√ka)⁻¹ := by positivity
    linarith
  have a1 : 0 ≤ KE / ka := by positivity
  have a2 : 0 ≤ KE / ka / √ka := by positivity
  have a3 : 0 ≤ Kv * (KE / ka) := by positivity
  have a4 : 0 ≤ Kv * (√ka)⁻¹ := by positivity
  have hk : 0 < k := hka.trans_le h1
  have hsk : √ka ≤ √k := Real.sqrt_le_sqrt h1
  have hEk : KE / k ≤ KE / ka := by gcongr
  obtain ⟨hE, -, hD⟩ := hEB P k hk h2
  obtain ⟨v1, v2⟩ := hV P k hk h2
  refine ⟨hD.trans (hEk.trans (by linarith)), ?_, fun U => ?_, fun χ hχ => ?_⟩
  · refine (H1_norm_le _).trans ?_
    have b1 : ‖H1.toL2 (P.e k)‖ ≤ KE / ka / √ka := by
      rw [le_div_iff₀ hska]
      calc _ ≤ ‖H1.toL2 (P.e k)‖ * √k := by gcongr
        _ = √k * ‖H1.toL2 (P.e k)‖ := mul_comm _ _
        _ ≤ _ := hE.L2_le.trans hEk
    have b2 := hE.d_le.trans hEk
    linarith
  · rw [Vψ_split P k]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have b1 := (v1 _ hE).trans (mul_le_mul_of_nonneg_left hEk hKv.le)
    have b2 := v2 ⟨_, sub_mem (P := P) hk (HH.p1 U)⟩
    have b3 : (√k)⁻¹ ≤ (√ka)⁻¹ := inv_anti₀ hska hsk
    have hs := Real.sqrt_nonneg (Qr P k (HH.p1 U - HH.p0 U • P.e k))
    have b4 : ‖mulL P.V (H1.toL2 (HH.p1 U - HH.p0 U • P.e k))‖ ≤ Kv * (√ka)⁻¹ * √(Qr P k (HH.p1 U - HH.p0 U • P.e k)) :=
      b2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b3 hKv.le) hs)
    have b5 : ‖HH.p0 U‖ * ‖mulL P.V (H1.toL2 (P.e k))‖ ≤ ‖HH.p0 U‖ * (Kv * (KE / ka)) := by gcongr
    have hp := norm_nonneg (HH.p0 U)
    rw [mul_add]
    refine (add_le_add b5 b4).trans (add_le_add ?_ ?_)
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hp
    · exact mul_le_mul_of_nonneg_right (by linarith) hs
  · have b1 := Qr_coercive P hk ⟨χ, hχ⟩
    have b2 := nk2_ge (k := k) χ
    have b3 : ka ^ 2 / (ka ^ 2 + C) ≤ k ^ 2 / (k ^ 2 + C) := by
      have : ka ^ 2 ≤ k ^ 2 := by gcongr
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have b4 : min 1 (ka ^ 2) ≤ min 1 (k ^ 2) := min_le_min le_rfl (by gcongr)
    have b5 : 0 ≤ min 1 (ka ^ 2) := le_min zero_le_one (sq_nonneg _)
    calc _ = ka ^ 2 / (ka ^ 2 + C) * (min 1 (ka ^ 2) * ‖χ‖ ^ 2) := by ring
      _ ≤ k ^ 2 / (k ^ 2 + C) * (min 1 (k ^ 2) * ‖χ‖ ^ 2) := by gcongr
      _ ≤ k ^ 2 / (k ^ 2 + C) * nk2 k χ := by gcongr
      _ ≤ _ := b1

theorem U_zero (P : Prof c C) {k κ : ℝ} (hk : 0 < k) (hκ : 0 < κ) {U : HH} (h0 : HH.p0 U = 0)
    (h1 : Qr P k (HH.p1 U - HH.p0 U • P.e k) ≤ 0) (h2 : κ * nk2 k (HH.x U) ≤ 0) : U = 0 := by
  obtain ⟨d, hd, hdn⟩ := RR_norm P (σ := 0) (κ := κ) hk le_rfl hκ
  have h3 := hdn U h0
  have h4 : ‖U‖ ^ 2 ≤ 0 := by
    by_contra h; push Not at h; have := mul_pos hd h
    unfold RR at h3; linarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))

/-- a-priori bounds of eigenvectors, normalised by the flux at the neutral line -/
structure EB3 (P : Prof c C) (k η B : ℝ) (z : ℂ) (U : HH) : Prop where
  p_pos : 0 < ‖HH.p0 U‖
  S_le : ‖Vψ P U‖ ≤ B * ‖HH.p0 U‖
  Q_le : Qr P k (HH.p1 U - HH.p0 U • P.e k) ≤ B * ‖HH.p0 U‖ ^ 2
  K_le : ‖z‖ ^ 2 / k ^ 2 * nk2 k (HH.x U) ≤ B * (1 + η / ‖z‖) * ‖HH.p0 U‖ ^ 2
  w_le : (‖z‖ * ‖wL P U‖) ^ 2 ≤ B * (z.re * η + η ^ 2) * ‖HH.p0 U‖ ^ 2

theorem arA {D K p Q0 KK X d0 m : ℝ} (h1 : -D * p ^ 2 + Q0 + KK + X ≤ m * (p ^ 2 + Q0)) (h2 : m ≤ 1 / 2)
    (h3 : m ≤ d0 / 2) (h4 : D ≤ K) (h5 : 0 ≤ Q0) (h6 : 0 ≤ KK) (h7 : 0 ≤ X) (h8 : 0 < d0) :
    Q0 ≤ (2 * K + 1) * p ^ 2 ∧ KK ≤ (K + 1 / 2) * p ^ 2 ∧ X ≤ (K + 1 / 2) * p ^ 2 ∧ 0 ≤ (D + d0 / 2) * p ^ 2 := by
  have a1 := mul_le_mul_of_nonneg_right h2 h5
  have a2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg p)
  have a3 := mul_le_mul_of_nonneg_right h3 (sq_nonneg p)
  have a4 := mul_le_mul_of_nonneg_right h4 (sq_nonneg p)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem arB {D K p Q0 KK X T η a y S : ℝ} (h1 : a * (-D * p ^ 2 + Q0 + KK) + X / η = -y) (hy : -(√X * S) ≤ y) (hX : 0 ≤ X)
    (h0 : -D * p ^ 2 + Q0 + KK ≤ 0) (hη : 0 < η) (ha : 0 < a) (h4 : D ≤ K) (h5 : 0 ≤ Q0) (h6 : 0 ≤ KK) (hS0 : 0 ≤ S)
    (hS : S ≤ T * p) (hKT : 2 * K ≤ T ^ 2) :
    X ≤ T ^ 2 * (a * η + η ^ 2) * p ^ 2 := by
  have a4 := mul_le_mul_of_nonneg_right h4 (sq_nonneg p)
  have b1 : a * (-D * p ^ 2 + Q0 + KK) ≥ a * (-(K * p ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) ha.le
  have b2 : X / η ≤ a * (K * p ^ 2) + √X * S := by linarith
  have b3 : X ≤ a * η * (K * p ^ 2) + √X * (η * S) := by
    rw [div_le_iff₀ hη] at b2; linarith
  have b4 := Real.sq_sqrt hX
  have b5 : √X * (η * S) ≤ X / 2 + (η * S) ^ 2 / 2 := by nlinarith [sq_nonneg (√X - η * S)]
  have b6 : (η * S) ^ 2 ≤ T ^ 2 * η ^ 2 * p ^ 2 := by
    calc _ ≤ (η * (T * p)) ^ 2 := by gcongr
      _ = _ := by ring
  have b7 : 2 * K * (a * η * p ^ 2) ≤ T ^ 2 * (a * η * p ^ 2) := by gcongr
  linarith

set_option maxHeartbeats 1600000 in
theorem eig_caseC (P : Prof c C) {ka k η d0 K c0 Kt T B ε1 δ : ℝ} {z : ℂ} {U : HH} (hka : 0 < ka) (hka' : ka ≤ k)
    (hd0 : 0 < d0) (hη : 0 < η) (hz : 0 < z.re) (hK : 1 ≤ K) (hc0 : 0 < c0) (hKt : 0 < Kt)
    (hT : T = 4 * K ^ 2 + 3 * K + 3) (hT1 : 1 ≤ T) (hB : B = 1 + T ^ 2 * (1 + 1 / ka ^ 2)) (hBT : T ^ 2 ≤ B)
    (hε10 : 0 < ε1) (e1a : ε1 ≤ √c0 / (2 * K)) (e1b : ε1 ≤ d0 / (4 * K ^ 2)) (hδ0 : 0 < δ) (hδs : √δ ≤ ε1 / (4 * Kt))
    (hen : ‖P.e k‖ ≤ K)
    (hSS : ‖Vψ P U‖ ≤ K * (‖HH.p0 U‖ + √(Qr P k (HH.p1 U - HH.p0 U • P.e k))))
    (hcoer : ∀ χ : H1, χ ∈ H10 → c0 * ‖χ‖ ^ 2 ≤ Qr P k χ)
    (hnt : ∀ χ : H1, ‖⟪H1.toL2 χ, (z / η) • wL P U + Vψ P U⟫‖ ≤
        Kt * (√δ * ‖(z / η) • wL P U + Vψ P U‖ + 1 / δ ^ 2 * (‖z‖ ^ 2 / k ^ 2 * nk k (HH.x U))) * ‖χ‖)
    (hzs : 2 * (‖z‖ ^ 2 / ka ^ 4 + ‖z‖ * η / ka ^ 2) ≤ (δ ^ 2 * ε1 / (2 * Kt)) ^ 2)
    (hU : ∀ W, ⟪W, PcOp P k η z U⟫ = 0) (hU0 : U ≠ 0) (hw : ‖z‖ / η * ‖wL P U‖ ≤ ‖Vψ P U‖) :
    -d0 < P.D k ∧ EB3 P k η B z U := by
  have hC0 := P.C_pos
  have hK0 : 0 < K := by linarith
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hBT
  have hsc : 0 < √c0 := Real.sqrt_pos.2 hc0
  have hk : 0 < k := hka.trans_le hka'
  have hz0 : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  set p := ‖HH.p0 U‖ with hp
  set χ0 := HH.p1 U - HH.p0 U • P.e k with hχ0
  have hχm : χ0 ∈ H10 := sub_mem hk (HH.p1 U)
  set Q0 := Qr P k χ0 with hQ0
  set S := ‖Vψ P U‖ with hS
  set W := ‖wL P U‖ with hW
  have hp0 : 0 ≤ p := norm_nonneg _
  have hS0 : 0 ≤ S := norm_nonneg _
  have hW0 : 0 ≤ W := norm_nonneg _
  have hQ00 : 0 ≤ Q0 := le_trans (by positivity) (hcoer χ0 hχm)
  have hκ : 0 < ‖z‖ ^ 2 / k ^ 2 := by positivity
  set KK := ‖z‖ ^ 2 / k ^ 2 * nk2 k (HH.x U) with hKK
  have hKK0 : 0 ≤ KK := mul_nonneg hκ.le (nk2_nonneg _ _)
  have hzW : ‖z‖ * W ≤ η * S := by
    calc _ = η * (‖z‖ / η * W) := by field_simp
      _ ≤ _ := by gcongr
  have hW' : W ≤ η / ‖z‖ * S := by rw [div_mul_eq_mul_div, le_div_iff₀ hz0]; linarith
  set g := (z / η) • wL P U + Vψ P U with hg
  have hgS : ‖g‖ ≤ 2 * S := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le]; linarith
  -- `‖ψ‖ ≤ S/k²`
  have hψ : k ^ 2 * ‖H1.toL2 (HH.p1 U)‖ ≤ S := by
    have h1 := (Pc_tests P hU).1 (HH.p1 U)
    rw [ipk_self] at h1
    have h2 : nk2 k (HH.p1 U) ≤ ‖H1.toL2 (HH.p1 U)‖ * S := by
      have : ‖((nk2 k (HH.p1 U) : ℝ) : ℂ)‖ = ‖z / η * ⟪H1.toL2 (HH.p1 U), wL P U⟫‖ := by
        rw [eq_neg_of_add_eq_zero_left h1, norm_neg]
      rw [Complex.norm_real, Real.norm_of_nonneg (nk2_nonneg _ _), norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hη.le] at this
      rw [this]
      calc _ ≤ ‖z‖ / η * (‖H1.toL2 (HH.p1 U)‖ * ‖wL P U‖) := by gcongr; exact norm_inner_le_norm _ _
        _ = ‖H1.toL2 (HH.p1 U)‖ * (‖z‖ / η * ‖wL P U‖) := by ring
        _ ≤ _ := by gcongr
    have h3 : k ^ 2 * ‖H1.toL2 (HH.p1 U)‖ ^ 2 ≤ nk2 k (HH.p1 U) := by
      unfold nk2; exact le_add_of_nonneg_left (sq_nonneg _)
    rcases (norm_nonneg (H1.toL2 (HH.p1 U))).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact hS0
    · exact le_of_mul_le_mul_right (by nlinarith : (k ^ 2 * ‖H1.toL2 (HH.p1 U)‖) * ‖H1.toL2 (HH.p1 U)‖ ≤ S * ‖H1.toL2 (HH.p1 U)‖) h0
  have hψ' : ‖H1.toL2 (HH.p1 U)‖ ≤ 1 / ka ^ 2 * S := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc _ ≤ ‖H1.toL2 (HH.p1 U)‖ * k ^ 2 := by gcongr
      _ ≤ _ := by linarith
  have hKKb : KK ≤ 2 * S ^ 2 * (1 / ka ^ 2 + η / ‖z‖) := by
    have h1 := (Pc_tests P hU).2.2
    have h2 : KK = ‖⟪mulL P.F (H1.toL2 (HH.x U)), g⟫‖ := by
      rw [h1, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hk.le, Real.norm_of_nonneg (nk2_nonneg _ _)]
    have h3 : mulL P.F (H1.toL2 (HH.x U)) = H1.toL2 (HH.p1 U) - wL P U := by rw [wL_apply, wv]; abel
    rw [h2]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [h3]
    calc _ ≤ (1 / ka ^ 2 * S + η / ‖z‖ * S) * (2 * S) := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add hψ' hW')
      _ = _ := by ring
  -- the small term
  have hsm : ‖z‖ ^ 2 / k ^ 2 * nk k (HH.x U) ≤ δ ^ 2 * ε1 / (2 * Kt) * S := by
    have h1 : (‖z‖ ^ 2 / k ^ 2 * nk k (HH.x U)) ^ 2 ≤ (δ ^ 2 * ε1 / (2 * Kt)) ^ 2 * S ^ 2 := by
      have h2 : (‖z‖ ^ 2 / k ^ 2 * nk k (HH.x U)) ^ 2 = ‖z‖ ^ 2 / k ^ 2 * KK := by
        rw [mul_pow, nk_sq, hKK]; ring
      rw [h2]
      have h3 : ‖z‖ ^ 2 / k ^ 2 ≤ ‖z‖ ^ 2 / ka ^ 2 := by gcongr
      calc _ ≤ ‖z‖ ^ 2 / ka ^ 2 * (2 * S ^ 2 * (1 / ka ^ 2 + η / ‖z‖)) := by gcongr
        _ = 2 * (‖z‖ ^ 2 / ka ^ 4 + ‖z‖ * η / ka ^ 2) * S ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    have h2 : 0 ≤ δ ^ 2 * ε1 / (2 * Kt) * S := by positivity
    rw [← mul_pow] at h1
    exact le_of_sq_le_sq h1 h2
  have htest : ∀ χ : H1, ‖⟪H1.toL2 χ, g⟫‖ ≤ ε1 * S * ‖χ‖ := by
    intro χ
    refine (hnt χ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg χ))
    calc Kt * (√δ * ‖g‖ + 1 / δ ^ 2 * (‖z‖ ^ 2 / k ^ 2 * nk k (HH.x U))) ≤ Kt * (ε1 / (4 * Kt) * (2 * S) + 1 / δ ^ 2 * (δ ^ 2 * ε1 / (2 * Kt) * S)) := by gcongr
      _ = _ := by field_simp; ring
  have hQt : ∀ χ : H1, Qs P k (HH.p1 U) χ = -⟪H1.toL2 χ, g⟫ := by
    intro χ
    have := (Pc_tests P hU).1 χ
    rw [Qs, hg, inner_add_right, inner_smul_right, Vψ]
    linear_combination this
  have hQ0e : (Q0 : ℂ) = Qs P k (HH.p1 U) χ0 := by
    have e1 : Qs P k (P.e k) χ0 = 0 := by rw [Qs_e P hk, show H1.f χ0 0 = 0 from hχm]; simp
    have e2 : HH.p1 U = HH.p0 U • P.e k + χ0 := by rw [hχ0]; abel
    rw [e2, Qs_add_left, Qs_smul_left, e1, Qs_self]; simp [hQ0]
  have hQ0b : Q0 ≤ ε1 * S * ‖χ0‖ := by
    have : ‖(Q0:ℂ)‖ = Q0 := by rw [Complex.norm_real, Real.norm_of_nonneg hQ00]
    rw [← this, hQ0e, hQt, norm_neg]; exact htest χ0
  have hsQ : √Q0 ≤ ε1 * S / √c0 := by
    have h1 := hcoer χ0 hχm
    have h2 : √c0 * ‖χ0‖ ≤ √Q0 := by
      apply Real.le_sqrt_of_sq_le; rw [mul_pow, Real.sq_sqrt hc0.le]; exact h1
    rw [le_div_iff₀ hsc]
    rcases (Real.sqrt_nonneg Q0).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; positivity
    · have : (√Q0 * √c0) * √Q0 ≤ (ε1 * S) * √Q0 := by
        calc _ = √c0 * (√Q0 * √Q0) := by ring
          _ = √c0 * Q0 := by rw [Real.mul_self_sqrt hQ00]
          _ ≤ √c0 * (ε1 * S * ‖χ0‖) := by gcongr
          _ = (ε1 * S) * (√c0 * ‖χ0‖) := by ring
          _ ≤ _ := by gcongr
      exact le_of_mul_le_mul_right this h0
  have hSp : S ≤ 2 * K * p := by
    have h1 : K * √Q0 ≤ 1 / 2 * S := by
      calc _ ≤ K * ((√c0 / (2 * K)) * S / √c0) := by gcongr; exact hsQ.trans (by gcongr)
        _ = _ := by field_simp
    linarith
  have hppp : 0 < p := by
    rcases hp0.eq_or_lt with h0 | h0
    · exfalso
      rw [← h0, mul_zero] at hSp
      have hS00 : S = 0 := le_antisymm hSp hS0
      apply hU0
      rw [hS00] at hsQ hKKb
      refine U_zero P hk hκ (norm_eq_zero.1 h0.symm) ?_ ?_
      · have : √Q0 = 0 := le_antisymm (by simpa using hsQ) (Real.sqrt_nonneg _)
        rw [Real.sqrt_eq_zero hQ00] at this; exact this.le
      · simpa using hKKb
    · exact h0
  have hQp : Q0 ≤ T ^ 2 * p ^ 2 := by
    have h1 : √Q0 ≤ p := by
      calc _ ≤ (√c0 / (2 * K)) * (2 * K * p) / √c0 := hsQ.trans (by gcongr)
        _ = _ := by field_simp
    calc Q0 = √Q0 ^ 2 := (Real.sq_sqrt hQ00).symm
      _ ≤ p ^ 2 := by gcongr
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hT1)
  constructor
  · have h1 : |P.D k| * p ≤ ε1 * S * K := by
      have h2 := hQt (P.e k)
      rw [← Qs_conj, Qs_e P hk] at h2
      have h3 := congrArg norm h2
      rw [RCLike.norm_conj, norm_mul, RCLike.norm_conj, norm_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h3
      calc _ = _ := h3
        _ ≤ ε1 * S * ‖P.e k‖ := htest _
        _ ≤ _ := by gcongr
    have h2 : |P.D k| * p ≤ d0 / 2 * p := by
      calc _ ≤ d0 / (4 * K ^ 2) * (2 * K * p) * K := h1.trans (by gcongr)
        _ = _ := by field_simp; norm_num
    have h3 := le_of_mul_le_mul_right h2 hppp
    linarith [(abs_le.1 h3).1]
  · refine ⟨hppp, ?_, hQp.trans (by gcongr), ?_, ?_⟩
    · refine hSp.trans ?_
      gcongr
      refine le_trans ?_ hBT; rw [hT]; nlinarith
    · refine hKKb.trans ?_
      have h1 : 1 / ka ^ 2 + η / ‖z‖ ≤ (1 + 1 / ka ^ 2) * (1 + η / ‖z‖) := by
        have : 0 ≤ η / ‖z‖ := by positivity
        have : 0 ≤ 1 / ka ^ 2 := by positivity
        nlinarith
      have h2 : 8 * K ^ 2 ≤ T ^ 2 := by rw [hT]; nlinarith
      calc _ ≤ 2 * (2 * K * p) ^ 2 * ((1 + 1 / ka ^ 2) * (1 + η / ‖z‖)) := by gcongr
        _ = 8 * K ^ 2 * (1 + 1 / ka ^ 2) * (1 + η / ‖z‖) * p ^ 2 := by ring
        _ ≤ T ^ 2 * (1 + 1 / ka ^ 2) * (1 + η / ‖z‖) * p ^ 2 := by gcongr
        _ ≤ _ := by gcongr; rw [hB]; linarith
    · calc _ ≤ (η * S) ^ 2 := by gcongr
        _ ≤ (η * (2 * K * p)) ^ 2 := by gcongr
        _ = (2 * K) ^ 2 * η ^ 2 * p ^ 2 := by ring
        _ ≤ B * (z.re * η + η ^ 2) * p ^ 2 := by
            have h2 : (2 * K) ^ 2 ≤ B := by refine le_trans ?_ hBT; rw [hT]; nlinarith
            have h3 : 0 ≤ z.re * η := by positivity
            gcongr
            linarith

set_option maxHeartbeats 1600000 in
theorem eig_core (hc : 0 < c) (hC : 1 ≤ C) (P : Prof c C) {ka kb d0 : ℝ} (hka : 0 < ka)
    (hkab : ka ≤ kb) (hd0 : 0 < d0) : ∃ B A0 τ, 1 ≤ B ∧ 0 < A0 ∧ 0 < τ ∧ ∀ (k η : ℝ) (z : ℂ) (U : HH), ka ≤ k → k ≤ kb →
      0 < η → η ≤ 1 → 0 < z.re → (∀ W, ⟪W, PcOp P k η z U⟫ = 0) → U ≠ 0 →
      (z.re ≤ A0 * η → ¬ (τ ≤ ‖z‖ ∧ ‖z‖ / η * ‖wL P U‖ ≤ ‖Vψ P U‖)) →
      -d0 < P.D k ∧ EB3 P k η B z U := by
  have hkb : 0 < kb := hka.trans_le hkab
  have hC0 : 0 < C := by linarith
  obtain ⟨K, c0, hK, hc0, hKk⟩ := compact_k (C := C) hc hC hka hkab
  obtain ⟨Kt, hKt, hnt⟩ := near_test hc hC kb hkb
  have hK0 : 0 < K := by linarith
  -- threshold for `Re z / η`
  set A0 := 2 * K ^ 2 * (1 + 1 / d0) with hA0
  have hA00 : 0 < A0 := by positivity
  -- smallness of the test
  set ε1 := min (√c0 / (2 * K)) (d0 / (4 * K ^ 2)) with hε1
  have hsc : 0 < √c0 := Real.sqrt_pos.2 hc0
  have hε10 : 0 < ε1 := lt_min (by positivity) (by positivity)
  have e1a : ε1 ≤ √c0 / (2 * K) := min_le_left _ _
  have e1b : ε1 ≤ d0 / (4 * K ^ 2) := min_le_right _ _
  set δ := min 1 ((ε1 / (4 * Kt)) ^ 2) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδs : √δ ≤ ε1 / (4 * Kt) := by
    rw [Real.sqrt_le_left (by positivity)]; exact min_le_right _ _
  -- `τ`
  set q0 := (δ ^ 2 * ε1 / (2 * Kt)) ^ 2 with hq0
  have hq00 : 0 < q0 := by positivity
  set τ := min 1 (q0 * min 1 (ka ^ 4) / 4) with hτ
  have hm1 : 0 < min 1 (ka ^ 4) := lt_min one_pos (by positivity)
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  refine ⟨1 + (4 * K ^ 2 + 3 * K + 3) ^ 2 * (1 + 1 / ka ^ 2), A0, τ, ?_, hA00, hτ0,
    fun k η z U hka' hkb' hη hη1' hz hU hU0 hnl => ?_⟩
  · have : 0 ≤ (4 * K ^ 2 + 3 * K + 3) ^ 2 * (1 + 1 / ka ^ 2) := by positivity
    linarith
  set T := 4 * K ^ 2 + 3 * K + 3 with hT
  have hT1 : 1 ≤ T := by rw [hT]; nlinarith
  have hTT : T ≤ T ^ 2 := by nlinarith
  set B := 1 + T ^ 2 * (1 + 1 / ka ^ 2) with hB
  have hBT : T ^ 2 ≤ B := by
    have : 0 ≤ T ^ 2 * (1 / ka ^ 2) := by positivity
    rw [hB]; nlinarith
  have hB0 : 0 < B := by positivity
  have hk : 0 < k := hka.trans_le hka'
  obtain ⟨hD, hen, hSV, hcoer⟩ := hKk P k hka' hkb'
  have hz0 : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hzre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  set p := ‖HH.p0 U‖ with hp
  set χ0 := HH.p1 U - HH.p0 U • P.e k with hχ0
  have hχm : χ0 ∈ H10 := sub_mem hk (HH.p1 U)
  set Q0 := Qr P k χ0 with hQ0
  set S := ‖Vψ P U‖ with hS
  set W := ‖wL P U‖ with hW
  have hp0 : 0 ≤ p := norm_nonneg _
  have hS0 : 0 ≤ S := norm_nonneg _
  have hW0 : 0 ≤ W := norm_nonneg _
  have hQ00 : 0 ≤ Q0 := le_trans (by positivity) (hcoer χ0 hχm)
  have hQs : Qr P k (HH.p1 U) = -P.D k * p ^ 2 + Q0 := Q_split P hk (HH.p1 U)
  have hκ : 0 < ‖z‖ ^ 2 / k ^ 2 := by positivity
  have hKin : Kin k z U = ‖z‖ ^ 2 / k ^ 2 * nk2 k (HH.x U) := rfl
  set KK := ‖z‖ ^ 2 / k ^ 2 * nk2 k (HH.x U) with hKK
  have hKK0 : 0 ≤ KK := mul_nonneg hκ.le (nk2_nonneg _ _)
  have hSS : S ≤ K * (p + √Q0) := hSV U
  have hS2 : S ^ 2 ≤ 2 * K ^ 2 * (p ^ 2 + Q0) := by
    calc _ ≤ (K * (p + √Q0)) ^ 2 := by gcongr
      _ = K ^ 2 * (p + √Q0) ^ 2 := by ring
      _ ≤ K ^ 2 * (2 * (p ^ 2 + √Q0 ^ 2)) := by gcongr; nlinarith [sq_nonneg (p - √Q0)]
      _ = _ := by rw [Real.sq_sqrt hQ00]; ring
  have hppos : (Q0 + KK ≤ T ^ 2 * p ^ 2) → 0 < p := by
    intro h
    rcases hp0.eq_or_lt with h0 | h0
    · exfalso; apply hU0
      rw [← h0] at h
      exact U_zero P hk hκ (norm_eq_zero.1 h0.symm) (by linarith) (by linarith)
    · exact h0
  have hrat : 1 ≤ 1 + η / ‖z‖ := le_add_of_nonneg_right (by positivity)
  have fin : Q0 ≤ T ^ 2 * p ^ 2 → KK ≤ T ^ 2 * p ^ 2 → (‖z‖ * W) ^ 2 ≤ T ^ 2 * (z.re * η + η ^ 2) * p ^ 2 → 0 < p →
      S ≤ T ^ 2 * p → EB3 P k η B z U := by
    intro h1 h2 h3 h4 h5
    refine ⟨h4, h5.trans (by gcongr), h1.trans (by gcongr), ?_, h3.trans (by gcongr)⟩
    calc KK ≤ T ^ 2 * p ^ 2 := h2
      _ ≤ B * (1 + η / ‖z‖) * p ^ 2 := by
        gcongr; nlinarith
  have hKT3 : 3 * K + 2 ≤ T ^ 2 := by rw [hT]; nlinarith
  have hSfin' : Q0 ≤ (2 * K + 1) * p ^ 2 → S ≤ T * p := by
    intro h
    have : √Q0 ≤ (2 * K + 1) * p := by
      rw [Real.sqrt_le_left (by positivity)]
      calc _ ≤ _ := h
        _ ≤ _ := by rw [mul_pow]; gcongr; nlinarith
    calc S ≤ K * (p + (2 * K + 1) * p) := hSS.trans (by gcongr)
      _ = (2 * K ^ 2 + 2 * K) * p := by ring
      _ ≤ T * p := by gcongr; rw [hT]; nlinarith
  have hSfin : Q0 ≤ (2 * K + 1) * p ^ 2 → S ≤ T ^ 2 * p := by
    intro h
    have : √Q0 ≤ (2 * K + 1) * p := by
      rw [Real.sqrt_le_left (by positivity)]
      calc _ ≤ _ := h
        _ ≤ _ := by rw [mul_pow]; gcongr; nlinarith
    calc S ≤ K * (p + (2 * K + 1) * p) := hSS.trans (by gcongr)
      _ = (2 * K ^ 2 + 2 * K) * p := by ring
      _ ≤ T * p := by gcongr; rw [hT]; nlinarith
      _ ≤ _ := by gcongr
  have hDle : P.D k ≤ K := (abs_le.1 hD).2
  have hKT : 2 * K + 1 ≤ T ^ 2 := by rw [hT]; nlinarith
  have hdiv1 : 0 ≤ ‖z‖ ^ 2 / (z.re * η) * W ^ 2 := by positivity
  rcases le_or_gt (A0 * η) z.re with hA | hA
  · -- Case A
    have h1 := energy2 P hη hz hU (θ := 1/2) (by norm_num)
    rw [hKin, hQs, ← hS, ← hW] at h1
    have h2 : η / (4 * (1/2) * z.re) * S ^ 2 ≤ min (1/2) (d0 / 2) * (p ^ 2 + Q0) := by
      have h3 : η / (4 * (1/2) * z.re) * (2 * K ^ 2) ≤ min (1/2) (d0/2) := by
        have h4 : η / (4 * (1/2) * z.re) * (2 * K ^ 2) = K ^ 2 * η / z.re := by field_simp; ring
        have h5 : 0 ≤ K ^ 2 * η := by positivity
        have h6 : A0 * η = 2 * (K ^ 2 * η) + 2 * (K ^ 2 * η) / d0 := by rw [hA0]; field_simp
        have h7 : 0 ≤ 2 * (K ^ 2 * η) / d0 := by positivity
        rw [h4]
        apply le_min
        · rw [div_le_iff₀ hz]; linarith
        · rw [div_le_iff₀ hz]
          have h8 : 2 * (K ^ 2 * η) / d0 ≤ z.re := by linarith
          rw [div_le_iff₀ hd0] at h8; linarith
      calc _ ≤ η / (4 * (1/2) * z.re) * (2 * K ^ 2 * (p ^ 2 + Q0)) := by gcongr
        _ = η / (4 * (1/2) * z.re) * (2 * K ^ 2) * (p ^ 2 + Q0) := by ring
        _ ≤ _ := by gcongr
    obtain ⟨hQb, hKb, hXb, hDb⟩ := arA (X := (1 - 1 / 2) * (‖z‖ ^ 2 / (z.re * η)) * W ^ 2) (h1.trans h2)
      (min_le_left _ _) (min_le_right _ _) hDle hQ00 hKK0 (by linarith) hd0
    have hsum : Q0 + KK ≤ T ^ 2 * p ^ 2 := by
      have := mul_le_mul_of_nonneg_right hKT3 (sq_nonneg p); have := sq_nonneg p; linarith
    have hppp := hppos hsum
    refine ⟨?_, fin (by linarith) (by linarith) ?_ hppp (hSfin hQb)⟩
    · have : 0 ≤ P.D k + d0 / 2 := by
        by_contra hneg; push Not at hneg
        have := mul_neg_of_neg_of_pos hneg (pow_pos hppp 2); linarith
      linarith
    · have h4 : ‖z‖ ^ 2 / (z.re * η) * W ^ 2 ≤ (2 * K + 1) * p ^ 2 := by linarith
      calc (‖z‖ * W) ^ 2 = (z.re * η) * (‖z‖ ^ 2 / (z.re * η) * W ^ 2) := by field_simp
        _ ≤ (z.re * η) * ((2 * K + 1) * p ^ 2) := by gcongr
        _ = (2 * K + 1) * (z.re * η) * p ^ 2 := by ring
        _ ≤ T ^ 2 * (z.re * η + η ^ 2) * p ^ 2 := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
  have hE1 := energy1 P hη hU
  rw [hKin, hQs, ← hW] at hE1
  have hRe : -(‖z‖ * W * S) ≤ (conj z * ⟪wL P U, Vψ P U⟫).re := by
    have : ‖conj z * ⟪wL P U, Vψ P U⟫‖ ≤ ‖z‖ * W * S := by
      rw [norm_mul, RCLike.norm_conj, mul_assoc]; gcongr; exact norm_inner_le_norm _ _
    linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans this)]
  rcases le_or_gt (-P.D k * p ^ 2 + Q0 + KK) 0 with hB' | hB'
  · -- Case B
    have hDp : P.D k * p ^ 2 ≤ K * p ^ 2 := by gcongr
    have hp2 := sq_nonneg p
    have hKp : 0 ≤ K * p ^ 2 := by positivity
    have hQb : Q0 ≤ (2 * K + 1) * p ^ 2 := by linarith
    have hKb : KK ≤ (2 * K + 1) * p ^ 2 := by linarith
    have hsum : Q0 + KK ≤ T ^ 2 * p ^ 2 := by
      have := mul_le_mul_of_nonneg_right hKT (sq_nonneg p); linarith
    have hppp := hppos hsum
    have hDD : 0 ≤ P.D k := by
      by_contra hneg; push Not at hneg
      have := mul_neg_of_neg_of_pos hneg (pow_pos hppp 2); linarith
    have hsX : √((‖z‖ * W) ^ 2) = ‖z‖ * W := Real.sqrt_sq (by positivity)
    refine ⟨by linarith, fin (by linarith) (by linarith) (arB (S := S) (D := P.D k) (K := K) (Q0 := Q0) (KK := KK)
      (y := (conj z * ⟪wL P U, Vψ P U⟫).re) ?_ (by rw [hsX]; exact hRe) (sq_nonneg _) hB' hη hz hDle hQ00 hKK0 hS0
      (hSfin' hQb) (by linarith)) hppp (hSfin hQb)⟩
    have : ‖z‖ ^ 2 / η * W ^ 2 = (‖z‖ * W) ^ 2 / η := by ring
    rw [this] at hE1; linarith
  · -- Case C
    have hw : ‖z‖ / η * W ≤ S := by
      have h3 : ‖z‖ ^ 2 / η * W ^ 2 ≤ ‖z‖ * W * S := by
        have := mul_pos hz hB'; linarith
      rcases hW0.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]; exact hS0
      · have h4 : (‖z‖ / η * W) * (‖z‖ * W) ≤ S * (‖z‖ * W) := by
          calc _ = ‖z‖ ^ 2 / η * W ^ 2 := by ring
            _ ≤ _ := h3
            _ = _ := by ring
        exact le_of_mul_le_mul_right h4 (by positivity)
    have hzτ : ‖z‖ < τ := by
      by_contra hcon; push Not at hcon
      exact hnl hA.le ⟨hcon, hw⟩
    refine eig_caseC P hka hka' hd0 hη hz hK hc0 hKt hT hT1 hB hBT hε10 e1a e1b hδ0 hδs hen (hSV U) hcoer
      (fun χ => hnt P k η δ z U hk hkb' hδ0 (min_le_left _ _) hU χ) ?_ hU hU0 hw
    have hq1 : τ ≤ q0 * min 1 (ka ^ 4) / 4 := min_le_right _ _
    have hz1 : ‖z‖ ≤ 1 := hzτ.le.trans hτ1
    have hka4 : min 1 (ka ^ 4) * (1 / ka ^ 4 + 1 / ka ^ 2) ≤ 2 := by
      have k1 : min 1 (ka ^ 4) * (1 / ka ^ 4) ≤ 1 := by
        calc _ ≤ ka ^ 4 * (1 / ka ^ 4) := by gcongr; exact min_le_right _ _
          _ = 1 := by field_simp
      have k2 : min 1 (ka ^ 4) * (1 / ka ^ 2) ≤ 1 := by
        rcases le_total ka 1 with h | h
        · calc _ ≤ ka ^ 4 * (1 / ka ^ 2) := by gcongr; exact min_le_right _ _
            _ = ka ^ 2 := by field_simp
            _ ≤ 1 := pow_le_one₀ hka.le h
        · calc _ ≤ 1 * (1 / ka ^ 2) := by gcongr; exact min_le_left _ _
            _ ≤ 1 := by rw [one_mul, div_le_one (by positivity)]; exact one_le_pow₀ h
      linarith
    calc 2 * (‖z‖ ^ 2 / ka ^ 4 + ‖z‖ * η / ka ^ 2) = 2 * (‖z‖ * (‖z‖ * (1 / ka ^ 4) + η * (1 / ka ^ 2))) := by ring
      _ ≤ 2 * (q0 * min 1 (ka ^ 4) / 4 * (1 * (1 / ka ^ 4) + 1 * (1 / ka ^ 2))) := by
          gcongr; exact hzτ.le.trans hq1
      _ = q0 / 2 * (min 1 (ka ^ 4) * (1 / ka ^ 4 + 1 / ka ^ 2)) := by ring
      _ ≤ q0 / 2 * 2 := by gcongr
      _ = q0 := by ring

/-- bounds on the unstable spectrum under the level set condition -/
theorem eig_bounds (hc : 0 < c) (hC : 1 ≤ C) (P : Prof c C) (hP : P.Lev) {ka kb d0 : ℝ} (hka : 0 < ka)
    (hkab : ka ≤ kb) (hd0 : 0 < d0) : ∃ B η0, 1 ≤ B ∧ 0 < η0 ∧ ∀ (k η : ℝ) (z : ℂ) (U : HH), ka ≤ k → k ≤ kb →
      0 < η → η ≤ η0 → 0 < z.re → (∀ W, ⟪W, PcOp P k η z U⟫ = 0) → U ≠ 0 →
      -d0 < P.D k ∧ EB3 P k η B z U := by
  obtain ⟨B, A0, τ, hB, hA0, hτ, h⟩ := eig_core hc hC P hka hkab hd0
  obtain ⟨η1, hη1, hnl⟩ := no_large_z (kb := kb) hc hC P hP hka hτ hA0.le
  refine ⟨B, min η1 1, hB, lt_min hη1 one_pos, fun k η z U h1 h2 hη h3 hz hU hU0 => ?_⟩
  exact h k η z U h1 h2 hη (h3.trans (min_le_right _ _)) hz hU hU0 fun h4 h5 =>
    hU0 (hnl k η z U h1 h2 hη (h3.trans (min_le_left _ _)) h5.1 (by rw [abs_of_pos hz]; exact h4) hU h5.2)

/-- without any condition on the level sets: bounds for `Re z > A₀ η` -/
theorem eig_bounds_gt (hc : 0 < c) (hC : 1 ≤ C) (P : Prof c C) {ka kb d0 : ℝ} (hka : 0 < ka)
    (hkab : ka ≤ kb) (hd0 : 0 < d0) : ∃ B A0, 1 ≤ B ∧ 0 < A0 ∧ ∀ (k η : ℝ) (z : ℂ) (U : HH), ka ≤ k → k ≤ kb →
      0 < η → η ≤ 1 → A0 * η < z.re → (∀ W, ⟪W, PcOp P k η z U⟫ = 0) → U ≠ 0 →
      -d0 < P.D k ∧ EB3 P k η B z U := by
  obtain ⟨B, A0, τ, hB, hA0, hτ, h⟩ := eig_core hc hC P hka hkab hd0
  exact ⟨B, A0, hB, hA0, fun k η z U h1 h2 hη h3 hz hU hU0 =>
    h k η z U h1 h2 hη h3 ((mul_pos hA0 hη).trans hz) hU hU0 fun h4 => absurd h4 (not_le.2 hz)⟩

end

end Tearing
