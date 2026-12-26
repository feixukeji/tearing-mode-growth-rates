import Tearing.SupK
import Tearing.Uniq

/-! # Lemma 8.1: the inequality at one instant -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- the coercivity constants of the energy, as delivered by `XC_coer2` -/
def Coer (c C kb t0 C1 K : ℝ) : Prop := ∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ kb → ∀ ψ : H1,
      0 ≤ XC P k (t0 * k) C1 ψ ∧ ‖mnL (t0 * k) (H1.toL2 ψ)‖ ≤ K * √(k * XC P k (t0 * k) C1 ψ) ∧
      (∀ x, 0 ≤ x → ‖H1.f ψ x‖ ≤ K * √(XC P k (t0 * k) C1 ψ / k) * (1 + √x)) ∧
      ‖mulL P.V (H1.toL2 ψ)‖ ≤ K * √(XC P k (t0 * k) C1 ψ / k) ∧ nk2 k ψ ≤ K / k * XC P k (t0 * k) C1 ψ

/-- `Q(LN w, χ) = ⟨χ, w - V LN w⟩` -/
theorem Qs_LN (P : Prof c C) {k : ℝ} (hk : 0 < k) (w χ : H1) : Qs P k (LN k w) χ = ⟪H1.toL2 χ, H1.toL2 w - mulL P.V (H1.toL2 (LN k w))⟫ := by
  unfold Qs; rw [ipk_LN hk, inner_sub_right]

set_option maxHeartbeats 1000000 in
/-- an additional term in the flux equation -/
theorem src_y {kb t0 C1 K : ℝ} (ht0 : 0 < t0) (hC1 : 0 < C1) (hK : 1 ≤ K) (hco : Coer c C kb t0 C1 K) (P : Prof c C) {k : ℝ} (hk : 0 < k) (hkk : k ≤ kb)
    (w u : H1) (g f : L2) (hu : H1.toL2 u = g + f) (φ : H10) {G : ℝ} (hG : ‖g‖ ≤ G) :
    ‖NB P k (t0 * k) C1 u 0 (LN k w) φ‖ ≤ (G + ‖f‖) * (‖H1.toL2 w‖ + K * √(XC P k (t0 * k) C1 (LN k w) / k)) +
      C1 / k * (((√(t0 * k))⁻¹ * G + ‖mnL (t0 * k) f‖) * (K * √(k * XC P k (t0 * k) C1 (LN k w)))) := by
  obtain ⟨x0, x1, -, x3, -⟩ := hco P k hk hkk (LN k w)
  have ha0 : 0 < t0 * k := by positivity
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  have e : NB P k (t0 * k) C1 u 0 (LN k w) φ = Qs P k u (LN k w) + ((C1 / k : ℝ) : ℂ) * (mnL (t0 * k) (H1.toL2 u) * conj (mnL (t0 * k) (H1.toL2 (LN k w)))) := by
    unfold NB; simp [ipk]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Qs_conj, RCLike.norm_conj, Qs_LN P hk]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hu]
    gcongr
    · exact (norm_add_le _ _).trans (by gcongr)
    · exact (norm_sub_le _ _).trans (by gcongr)
  · rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu, map_add]
    gcongr
    exact (norm_add_le _ _).trans (by gcongr; exact (mnL_le ha0 g).trans (by gcongr))

/-- dissipation: `Re ⟨G^c U, U⟩_N ≤ -(3/8) η‖Lχ‖² + K k² N²` -/
theorem NB_diss2 (hc : 0 < c) (hC : 1 ≤ C) {kb t0 C1 K C2 : ℝ} (hkb : 0 < kb) (ht0 : 0 < t0) (hC1 : 0 < C1) (hK : 1 ≤ K) (hC2 : 0 < C2)
    (hco : Coer c C kb t0 C1 K) : ∃ K', 0 < K' ∧ ∀ (P : Prof c C) (k η : ℝ), 0 < k → k ≤ kb → 0 < η → η ≤ C2 * k ^ 4 → ∀ (w : H1) (z : H10),
      (NB P k (t0 * k) C1 (-((η:ℂ) • w) + AO k P.F P.F1 z) (BO k P.F P.F1 (LN k w)) (LN k w) z).re ≤
        -(3 / 8 * (η * ‖H1.toL2 w‖ ^ 2)) + K' * k ^ 2 * NN P k (t0 * k) C1 (LN k w) z := by
  obtain ⟨K', hK', h⟩ := NB_diss hc hC hkb ht0 hC1 hK hC2 hco
  refine ⟨K' + 2 * K ^ 2 * C2 * kb + 2 * C1 ^ 2 * K ^ 2 / t0 * C2, by positivity, fun P k η hk hkk hη hηk w z => ?_⟩
  obtain ⟨x0, x1, -, x3, -⟩ := hco P k hk hkk (LN k w)
  have h1 := h P k (η / 2) hk hkk (by positivity) (by linarith) w z
  set y := LN k w with hy
  set a := t0 * k with ha
  have ha0 : 0 < a := by positivity
  set X := XC P k a C1 y with hX
  set l := ‖H1.toL2 w‖ with hl
  have hl0 : 0 ≤ l := norm_nonneg _
  have hZ0 : 0 ≤ nk2 k (z:H1) := nk2_nonneg _ _
  have hNN : NN P k a C1 y z = X + nk2 k (z:H1) := rfl
  have e1 : NB P k a C1 (-((η:ℂ) • w) + AO k P.F P.F1 z) (BO k P.F P.F1 y) y z =
      NB P k a C1 (-(((η / 2 : ℝ):ℂ) • w) + AO k P.F P.F1 z) (BO k P.F P.F1 y) y z - ((η / 2 : ℝ):ℂ) * (Qs P k w y + ((C1 / k : ℝ) : ℂ) * (mnL a (H1.toL2 w) * conj (mnL a (H1.toL2 y)))) := by
    unfold NB
    simp only [map_add, map_neg, map_smul, smul_eq_mul, Qs_add_left, ← neg_smul, Qs_smul_left]
    push_cast; ring
  have e2 : (Qs P k w y).re = l ^ 2 - (⟪mulL P.V (H1.toL2 y), H1.toL2 w⟫).re := by
    rw [← Qs_conj, Qs_LN P hk, inner_conj_symm, inner_sub_left, inner_self_eq_norm_sq_to_K, Complex.sub_re]
    congr 1
    rw [hl, RCLike.ofReal_eq_complex_ofReal]; norm_cast
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hsk2 : √k ^ 2 = k := Real.sq_sqrt hk.le
  have hst : 0 < √t0 := Real.sqrt_pos.2 ht0
  have hst2 : √t0 ^ 2 = t0 := Real.sq_sqrt ht0.le
  have hsX2 : √X ^ 2 = X := Real.sq_sqrt x0
  have hsX : 0 ≤ √X := Real.sqrt_nonneg _
  have t1 : (⟪mulL P.V (H1.toL2 y), H1.toL2 w⟫).re ≤ K * √(X / k) * l :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by gcongr))
  have t2 : -(C1 / k * (((√a)⁻¹ * l) * (K * √(k * X)))) ≤ (((C1 / k : ℝ) : ℂ) * (mnL a (H1.toL2 w) * conj (mnL a (H1.toL2 y)))).re := by
    refine neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr; exact mnL_le ha0 _
  rw [Real.sqrt_mul hk.le] at t2
  rw [Real.sqrt_div x0] at t1
  have ea : √a = √t0 * √k := Real.sqrt_mul ht0.le _
  have u1 : K * (√X / √k) * l ≤ l ^ 2 / 8 + 2 * K ^ 2 * (X / k) := by
    have : (√X / √k) ^ 2 = X / k := by rw [div_pow, hsX2, hsk2]
    rw [← this]; nlinarith [sq_nonneg (l / 4 - K * (√X / √k))]
  have u2 : C1 / k * (((√a)⁻¹ * l) * (K * (√k * √X))) ≤ l ^ 2 / 8 + 2 * C1 ^ 2 * K ^ 2 / t0 * (X / k ^ 2) := by
    have e0 : C1 / k * (((√a)⁻¹ * l) * (K * (√k * √X))) = l * (C1 * K * √X / (k * √t0)) := by rw [ea]; field_simp
    have e3 : (C1 * K * √X / (k * √t0)) ^ 2 = C1 ^ 2 * K ^ 2 / t0 * (X / k ^ 2) := by rw [div_pow, mul_pow, mul_pow, mul_pow, hsX2, hst2]; field_simp
    rw [e0, show 2 * C1 ^ 2 * K ^ 2 / t0 * (X / k ^ 2) = 2 * (C1 ^ 2 * K ^ 2 / t0 * (X / k ^ 2)) by ring, ← e3]
    nlinarith [sq_nonneg (l / 4 - C1 * K * √X / (k * √t0))]
  rw [e1, Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re, e2]
  have u3 : η / 2 * (3 / 4 * l ^ 2 - 2 * K ^ 2 * (X / k) - 2 * C1 ^ 2 * K ^ 2 / t0 * (X / k ^ 2)) ≤
      η / 2 * (l ^ 2 - (⟪mulL P.V (H1.toL2 y), H1.toL2 w⟫).re + (((C1 / k : ℝ) : ℂ) * (mnL a (H1.toL2 w) * conj (mnL a (H1.toL2 y)))).re) := by
    gcongr; linarith
  have u4 : η / 2 * (2 * K ^ 2 * (X / k)) ≤ 2 * K ^ 2 * C2 * kb * k ^ 2 * X := by
    calc _ ≤ C2 * k ^ 4 * (2 * K ^ 2 * (X / k)) := by gcongr; linarith
      _ = 2 * K ^ 2 * C2 * k * k ^ 2 * X := by field_simp
      _ ≤ _ := by gcongr
  have u5 : η / 2 * (2 * C1 ^ 2 * K ^ 2 / t0 * (X / k ^ 2)) ≤ 2 * C1 ^ 2 * K ^ 2 / t0 * C2 * k ^ 2 * X := by
    calc _ ≤ C2 * k ^ 4 * (2 * C1 ^ 2 * K ^ 2 / t0 * (X / k ^ 2)) := by gcongr; linarith
      _ = _ := by field_simp
  have u6 : 0 ≤ (2 * K ^ 2 * C2 * kb * k ^ 2 + 2 * C1 ^ 2 * K ^ 2 / t0 * C2 * k ^ 2) * nk2 k (z:H1) := by positivity
  rw [hNN] at h1 ⊢
  linarith

/-- `𝓔_σ χ`, with `ψ = Rχ` -/
theorem Es_bd {P Q : Prof c C} {k s M : ℝ} (hk : 0 < k) (hM : ∀ x > 0, |rat P Q x - 1| ≤ M) (hM1 : M ≤ 1) {y ψ : H1} (hψ : ψ = mulH (rat_C1b P Q) y) :
    nk k ((BO k Q.F Q.F1 ψ - BO k P.F P.F1 y : H10) : H1) ≤ k * (3 * M) * (‖mulL P.F1 (H1.toL2 y) - mulL P.F (H1.d y)‖ + k * ‖mulL P.F (H1.toL2 y)‖) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 one_pos)
  set E := BO k Q.F Q.F1 ψ - BO k P.F P.F1 y with hE
  set D := mulL P.F1 (H1.toL2 y) - mulL P.F (H1.d y) with hD
  set m : ℝ → ℝ := fun x => rat P Q x ^ 2 - 1 with hm
  have hmb : BddM m := by
    refine .of_continuous (((rat_cont P Q).pow 2).sub continuous_const) ⟨3 * M, fun x hx => ?_⟩
    have := hM x hx
    have e : rat P Q x ^ 2 - 1 = (rat P Q x - 1) * ((rat P Q x - 1) + 2) := by ring
    simp only [hm]; rw [e, abs_mul]
    calc _ ≤ M * (M + 2) := by gcongr; exact (abs_add_le _ _).trans (by rw [abs_two]; gcongr)
      _ ≤ M * 3 := by gcongr; linarith
      _ = _ := by ring
  have hmle : ∀ x > 0, |m x| ≤ 3 * M := fun x hx => by
    have := hM x hx
    have e : m x = (rat P Q x - 1) * ((rat P Q x - 1) + 2) := by simp only [hm]; ring
    rw [e, abs_mul]
    calc _ ≤ M * (M + 2) := by gcongr; exact (abs_add_le _ _).trans (by rw [abs_two]; gcongr)
      _ ≤ M * 3 := by gcongr; linarith
      _ = _ := by ring
  have id1 : (mulL Q.F1 (H1.toL2 ψ) - mulL Q.F (H1.d ψ)) - D = mulL m D := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (mulL Q.F1 (H1.toL2 ψ) - mulL Q.F (H1.d ψ)) D, Lp.coeFn_sub (mulL Q.F1 (H1.toL2 ψ)) (mulL Q.F (H1.d ψ)),
      Lp.coeFn_sub (mulL P.F1 (H1.toL2 y)) (mulL P.F (H1.d y)), mulL_ae Q.bddF1 (H1.toL2 ψ), mulL_ae Q.bddF (H1.d ψ), mulL_ae P.bddF1 (H1.toL2 y), mulL_ae P.bddF (H1.d y),
      mulL_ae hmb D, H1.ae_eq ψ, H1.ae_eq y, mulH_d (rat_C1b P Q) y, ae_μp_pos] with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hx
    rw [a1, Pi.sub_apply, a2, Pi.sub_apply, a8, a3, Pi.sub_apply, a4, a5, a6, a7, a9, a10, hψ, a11, mulH_f _ _ hx.le]
    have hF : (P.F x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (P.F_pos hx).ne'
    have hF' : (Q.F x : ℂ) = rat P Q x * P.F x := by rw [rat_of hx]; push_cast; field_simp
    have hF1 : (Q.F1 x : ℂ) = rat1 P Q x * P.F x + rat P Q x * P.F1 x := by rw [rat_of hx, rat1_of hx]; push_cast; field_simp; ring
    rw [hF1, hF']; simp only [hm]; push_cast; ring
  have id2 : mulL Q.F (H1.toL2 ψ) - mulL P.F (H1.toL2 y) = mulL m (mulL P.F (H1.toL2 y)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (mulL Q.F (H1.toL2 ψ)) (mulL P.F (H1.toL2 y)), mulL_ae Q.bddF (H1.toL2 ψ), mulL_ae P.bddF (H1.toL2 y), mulL_ae hmb (mulL P.F (H1.toL2 y)),
      H1.ae_eq ψ, H1.ae_eq y, ae_μp_pos] with x a1 a2 a3 a4 a5 a6 hx
    rw [a1, Pi.sub_apply, a4, a2, a3, a5, a6, hψ, mulH_f _ _ hx.le]
    have hF : (P.F x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (P.F_pos hx).ne'
    have hF' : (Q.F x : ℂ) = rat P Q x * P.F x := by rw [rat_of hx]; push_cast; field_simp
    rw [hF']; simp only [hm]; push_cast; ring
  have key : ∀ v : H10, ipk k (E:H1) v = (k:ℂ) * ⟪H1.d (v:H1), mulL m D⟫ - (k:ℂ) ^ 3 * ⟪H1.toL2 (v:H1), mulL m (mulL P.F (H1.toL2 y))⟫ := fun v => by
    rw [hE, Submodule.coe_sub, ipk_sub_left, ipk_BO hk, ipk_BO hk, ← id1, ← id2]; simp only [hD, inner_sub_right]; ring
  have hE2 : nk k (E:H1) ^ 2 ≤ (k * (3 * M) * (‖D‖ + k * ‖mulL P.F (H1.toL2 y)‖)) * nk k (E:H1) := by
    have h1 := key E
    rw [ipk_self] at h1
    have h2 : nk k (E:H1) ^ 2 = ‖((nk2 k (E:H1) : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (nk2_nonneg _ _), nk_sq]
    rw [h2, h1]
    refine (norm_sub_le _ _).trans ?_
    have n1 : ‖mulL m D‖ ≤ 3 * M * ‖D‖ := mulL_norm_le hmb (by positivity) hmle _
    have n2 : ‖mulL m (mulL P.F (H1.toL2 y))‖ ≤ 3 * M * ‖mulL P.F (H1.toL2 y)‖ := mulL_norm_le hmb (by positivity) hmle _
    have n3 := d_le_nk k (E:H1)
    have n4 := L2_le_nk hk (E:H1)
    have n0 := nk_nonneg k (E:H1)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
    calc _ ≤ k * (nk k (E:H1) * (3 * M * ‖D‖)) + k ^ 3 * (‖H1.toL2 (E:H1)‖ * (3 * M * ‖mulL P.F (H1.toL2 y)‖)) := by
          gcongr
          · exact (norm_inner_le_norm _ _).trans (by gcongr)
          · exact (norm_inner_le_norm _ _).trans (by gcongr)
      _ = k * (nk k (E:H1) * (3 * M * ‖D‖)) + k ^ 2 * ((k * ‖H1.toL2 (E:H1)‖) * (3 * M * ‖mulL P.F (H1.toL2 y)‖)) := by ring
      _ ≤ k * (nk k (E:H1) * (3 * M * ‖D‖)) + k ^ 2 * (nk k (E:H1) * (3 * M * ‖mulL P.F (H1.toL2 y)‖)) := by gcongr
      _ = _ := by ring
  rcases (nk_nonneg k (E:H1)).eq_or_lt with h | h
  · rw [← h]; positivity
  · rw [sq] at hE2; exact le_of_mul_le_mul_right hE2 h

end

end Tearing
