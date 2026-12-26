import Tearing.SupG
import Tearing.Uniq

/-! # Lemma 4.1 -/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Tearing

noncomputable section

variable {c C : ℝ}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem Gk_zero (P : Prof c C) {k : ℝ} (hk : 0 < k) : H1.f (Gk P hk) 0 = 0 := by
  rw [Gk_f P hk le_rfl, Gkf, gluo, if_pos zero_le_one, P.F0]; simp
theorem Gk_one (P : Prof c C) {k : ℝ} (hk : 0 < k) : H1.f (Gk P hk) 1 = ((P.F 1 / P.b : ℝ) : ℂ) := by
  rw [Gk_f P hk zero_le_one, Gkf, gluo, if_pos le_rfl]

theorem d_le_nk' (k : ℝ) (v : H1) : ‖H1.d v‖ ≤ nk k v := by
  unfold nk; refine Real.le_sqrt_of_sq_le ?_
  unfold nk2; have : 0 ≤ k ^ 2 * ‖H1.toL2 v‖ ^ 2 := by positivity
  linarith

/-- the cross term `Q(G_k, χ)` -/
theorem Qs_Gk_le (P : Prof c C) {k : ℝ} (hk : 0 < k) {χ : H1} (h0 : H1.f χ 0 = 0) (h1 : H1.f χ 1 = 0) :
    ‖Qs P k (Gk P hk) χ‖ ≤ k ^ 2 * (C / c) * nk k χ := by
  have hb := P.b_pos; have hbc := P.b_ge; have hc := P.c_pos; have hC := P.C_pos
  rw [Qs_Gk P hk, h0, h1, map_zero, neg_zero, mul_zero, zero_add, zero_add, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le, mul_assoc]
  gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := fun x => ((P.F x / P.b : ℝ) : ℂ) * conj (H1.f χ x)) (C := C / c * nk k χ)
    (fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      have h2 := H1.f_sub_zero_le χ hx.1.le
      rw [h0, sub_zero] at h2
      have h3 : √x ≤ 1 := Real.sqrt_le_one.2 hx.2
      have h4 := P.F_nonneg hx.1.le
      rw [norm_mul, Complex.norm_real, RCLike.norm_conj, Real.norm_of_nonneg (by positivity)]
      gcongr
      · exact P.F_le x hx.1.le
      · calc _ ≤ √x * ‖H1.d χ‖ := h2
          _ ≤ 1 * nk k χ := by gcongr; exact d_le_nk' k χ
          _ = _ := one_mul _)
  simpa using this

theorem Qr_expand2 (P : Prof c C) {k : ℝ} (hk : 0 < k) (A : ℂ) {χ : H1} (h0 : H1.f χ 0 = 0) (h1 : H1.f χ 1 = 0) :
    |Qr P k (A • Gk P hk + χ) - (Qr P k (Gk P hk) * ‖A‖ ^ 2 + Qr P k χ)| ≤ 2 * ‖A‖ * (k ^ 2 * (C / c) * nk k χ) := by
  have h2 := Qs_Gk_le P hk h0 h1
  have e : ((Qr P k (A • Gk P hk + χ) - (Qr P k (Gk P hk) * ‖A‖ ^ 2 + Qr P k χ) : ℝ) : ℂ) = A * Qs P k (Gk P hk) χ + conj (A * Qs P k (Gk P hk) χ) := by
    have e1 : Qs P k (A • Gk P hk + χ) (A • Gk P hk + χ) = (A * conj A) * Qs P k (Gk P hk) (Gk P hk) + Qs P k χ χ + A * Qs P k (Gk P hk) χ + conj A * Qs P k χ (Gk P hk) := by
      simp only [Qs_add_left, Qs_add_right, Qs_smul_left, Qs_smul_right]; ring
    rw [Qs_self, Qs_self, Qs_self, Complex.mul_conj, Complex.normSq_eq_norm_sq] at e1
    push_cast at e1 ⊢
    rw [e1, map_mul, Qs_conj]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
  refine (norm_add_le _ _).trans ?_
  rw [RCLike.norm_conj, norm_mul]
  have := mul_le_mul_of_nonneg_left h2 (norm_nonneg A)
  linarith

theorem nk2_eq_sq (k : ℝ) (v : H1) : nk2 k v = nk k v ^ 2 := (Real.sq_sqrt (nk2_nonneg k v)).symm

theorem split_one (P : Prof c C) {k : ℝ} (hk : 0 < k) (v : H1) (h0 : H1.f v 0 = 0) : ∃ (A : ℂ) (χ : H1), A = P.b * H1.f v 1 / P.F 1 ∧ v = A • Gk P hk + χ ∧ H1.f χ 0 = 0 ∧ H1.f χ 1 = 0 := by
  have hb := P.b_pos; have hF1 := P.F_pos one_pos
  refine ⟨P.b * H1.f v 1 / P.F 1, v - (P.b * H1.f v 1 / P.F 1 : ℂ) • Gk P hk, rfl, by abel, ?_, ?_⟩
  · rw [H1.f_sub, H1.f_smul, Gk_zero, h0]; ring
  · rw [H1.f_sub, H1.f_smul, Gk_one]
    have : (P.b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    have : (P.F 1:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hF1.ne'
    push_cast; field_simp; ring

theorem k_trace {k : ℝ} (hk : 0 < k) (v : H1) : k * ‖H1.f v 1‖ ^ 2 ≤ nk2 k v := by
  have h := H1.f_norm_sq_le v zero_le_one
  unfold nk2
  have := mul_le_mul_of_nonneg_left h hk.le
  nlinarith [sq_nonneg (‖H1.d v‖ - k * ‖H1.toL2 v‖)]

/-- `Q(v) ≥ κ k |v(1)|²` on `H¹₀`, uniformly for `0 < k ≤ k̄` -/
theorem Q_trace1 (hc : 0 < c) (hC : 1 ≤ C) {kb : ℝ} (hkb : 0 < kb) : ∃ κ, 0 < κ ∧ ∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ kb → ∀ v : H10,
    κ * k * ‖H1.f (v:H1) 1‖ ^ 2 ≤ Qr P k v := by
  obtain ⟨K0, hK0, h0⟩ := nk2_le_Q hc hC
  obtain ⟨K1, hK1, h1⟩ := Jk_low hc hC
  have hC0 : 0 < C := by linarith
  set a0 := c ^ 2 / C ^ 2 with ha0
  have ha0p : 0 < a0 := by positivity
  set S := K1 + K0 * kb ^ 2 * (C / c) ^ 2 with hS
  have hS0 : 0 < S := by positivity
  set k1 := a0 / (2 * S) with hk1
  have hk1p : 0 < k1 := by positivity
  refine ⟨min (a0 / 2 * a0) (k1 ^ 2 / (k1 ^ 2 + C)), lt_min (by positivity) (by positivity), fun P k hk hkk v => ?_⟩
  have hb := P.b_pos; have hF1 := P.F_pos one_pos; have hB := P.B_pos
  have hF1C := P.F_le 1 zero_le_one
  have hv1 : 0 ≤ k * ‖H1.f (v:H1) 1‖ ^ 2 := by positivity
  rcases le_total k k1 with h | h
  · obtain ⟨A, χ, hA, hv, χ0, χ1⟩ := split_one P hk v v.2
    have q1 := (abs_le.1 (Qr_expand2 P hk A χ0 χ1)).1
    have q2 := h0 P k ⟨χ, χ0⟩
    simp only [χ1, norm_zero] at q2
    rw [zero_pow two_ne_zero, add_zero, nk2_eq_sq] at q2
    have q3 := h1 P k hk
    rw [← hv] at q1
    set n := nk k χ
    set J := Qr P k (Gk P hk)
    have q4 : n ^ 2 / K0 ≤ Qr P k χ := by rw [div_le_iff₀ (by linarith)]; linarith
    have q5 : 2 * ‖A‖ * (k ^ 2 * (C / c) * n) ≤ n ^ 2 / K0 + K0 * (‖A‖ * (k ^ 2 * (C / c))) ^ 2 := by
      have : n ^ 2 / K0 + K0 * (‖A‖ * (k ^ 2 * (C / c))) ^ 2 - 2 * ‖A‖ * (k ^ 2 * (C / c) * n) = K0 * (n / K0 - ‖A‖ * (k ^ 2 * (C / c))) ^ 2 := by field_simp; ring
      have : 0 ≤ K0 * (n / K0 - ‖A‖ * (k ^ 2 * (C / c))) ^ 2 := by positivity
      linarith
    have q6 : a0 * k ≤ k * P.B ^ 2 / P.b ^ 2 := by
      rw [ha0, mul_div_assoc, mul_comm]; gcongr; exacts [P.B_ge, P.b_le]
    have q7 : (a0 * k - K1 * k ^ 2) * ‖A‖ ^ 2 ≤ J * ‖A‖ ^ 2 := by gcongr; linarith
    have q8 : K0 * (‖A‖ * (k ^ 2 * (C / c))) ^ 2 ≤ K0 * kb ^ 2 * (C / c) ^ 2 * k ^ 2 * ‖A‖ ^ 2 := by
      calc _ = K0 * k ^ 2 * (C / c) ^ 2 * k ^ 2 * ‖A‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
    have q9 : S * k ≤ a0 / 2 := by
      calc _ ≤ S * k1 := by gcongr
        _ = _ := by rw [hk1]; field_simp
    have q10 : a0 / 2 * (k * ‖A‖ ^ 2) ≤ Qr P k v := by
      have : S * k * (k * ‖A‖ ^ 2) ≤ a0 / 2 * (k * ‖A‖ ^ 2) := by gcongr
      have e : S * k * (k * ‖A‖ ^ 2) = K1 * k ^ 2 * ‖A‖ ^ 2 + K0 * kb ^ 2 * (C / c) ^ 2 * k ^ 2 * ‖A‖ ^ 2 := by rw [hS]; ring
      linarith
    have q11 : a0 * ‖H1.f (v:H1) 1‖ ^ 2 ≤ ‖A‖ ^ 2 := by
      rw [hA, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg hF1.le, div_pow, mul_pow, ha0, mul_div_right_comm]
      gcongr; exact P.b_ge
    calc _ ≤ a0 / 2 * a0 * k * ‖H1.f (v:H1) 1‖ ^ 2 := by gcongr; exact min_le_left _ _
      _ = a0 / 2 * (k * (a0 * ‖H1.f (v:H1) 1‖ ^ 2)) := by ring
      _ ≤ a0 / 2 * (k * ‖A‖ ^ 2) := by gcongr
      _ ≤ _ := q10
  · have q1 := Qr_coercive P hk v
    have q2 := k_trace hk (v:H1)
    have q3 : k1 ^ 2 / (k1 ^ 2 + C) ≤ k ^ 2 / (k ^ 2 + C) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : k1 ^ 2 ≤ k ^ 2 := by gcongr
      nlinarith
    calc _ ≤ k1 ^ 2 / (k1 ^ 2 + C) * k * ‖H1.f (v:H1) 1‖ ^ 2 := by gcongr; exact min_le_right _ _
      _ = k1 ^ 2 / (k1 ^ 2 + C) * (k * ‖H1.f (v:H1) 1‖ ^ 2) := by ring
      _ ≤ k ^ 2 / (k ^ 2 + C) * nk2 k (v:H1) := by gcongr
      _ ≤ _ := q1

/-- `Q(AG_k + χ) ≥ c (k|A|² + ‖χ‖_k²)` -/
theorem Q_AG (hc : 0 < c) (hC : 1 ≤ C) {kb : ℝ} (hkb : 0 < kb) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ) (hk : 0 < k), k ≤ kb → ∀ (A : ℂ) (χ : H1),
    H1.f χ 0 = 0 → H1.f χ 1 = 0 → k * ‖A‖ ^ 2 + nk2 k χ ≤ K * Qr P k (A • Gk P hk + χ) := by
  obtain ⟨K0, hK0, h0⟩ := nk2_le_Q hc hC
  obtain ⟨κ, hκ, h1⟩ := Q_trace1 hc hC hkb
  have hC0 : 0 < C := by linarith
  set T := (C / c) ^ 2 / κ with hT
  have hT0 : 0 < T := by positivity
  refine ⟨1 + T + 2 * K0 * (1 + 2 * K0 * (C / c) ^ 2 * kb ^ 3 * T), by have : 0 ≤ T + 2 * K0 * (1 + 2 * K0 * (C / c) ^ 2 * kb ^ 3 * T) := by positivity
                                                                       linarith, fun P k hk hkk A χ χ0 χ1 => ?_⟩
  have hb := P.b_pos; have hF1 := P.F_pos one_pos; have hbC := P.b_le
  have hF1c : c ≤ P.F 1 := by simpa using P.F_ge 1 zero_le_one
  set v := A • Gk P hk + χ with hv
  have v0 : H1.f v 0 = 0 := by rw [hv, H1.f_add, H1.f_smul, Gk_zero, χ0]; ring
  have v1 : ‖A‖ ≤ C / c * ‖H1.f v 1‖ := by
    rw [hv, H1.f_add, H1.f_smul, Gk_one, χ1, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : 1 ≤ C / c * (P.F 1 / P.b) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
      calc _ = P.b * c := mul_comm _ _
        _ ≤ C * P.F 1 := by gcongr
    calc ‖A‖ = 1 * ‖A‖ := (one_mul _).symm
      _ ≤ C / c * (P.F 1 / P.b) * ‖A‖ := by gcongr
      _ = _ := by ring
  have q1 := h1 P k hk hkk ⟨v, v0⟩
  simp only at q1
  have hQ : 0 ≤ Qr P k v := le_trans (by positivity) q1
  have q2 : k * ‖A‖ ^ 2 ≤ T * Qr P k v := by
    calc _ ≤ k * (C / c * ‖H1.f v 1‖) ^ 2 := by gcongr
      _ = T * (κ * k * ‖H1.f v 1‖ ^ 2) := by rw [hT]; field_simp
      _ ≤ _ := by gcongr
  have q3 := (abs_le.1 (Qr_expand2 P hk A χ0 χ1)).1
  rw [← hv] at q3
  have q4 := h0 P k ⟨χ, χ0⟩
  simp only [χ1, norm_zero] at q4
  rw [zero_pow two_ne_zero, add_zero] at q4
  have hJ : 0 ≤ Qr P k (Gk P hk) := le_trans (by positivity) (Qr_ge P k ⟨_, Gk_zero P hk⟩)
  have hJA : 0 ≤ Qr P k (Gk P hk) * ‖A‖ ^ 2 := by positivity
  rw [nk2_eq_sq] at q4 ⊢
  set n := nk k χ
  have q5 : 2 * ‖A‖ * (k ^ 2 * (C / c) * n) ≤ n ^ 2 / (2 * K0) + 2 * K0 * (‖A‖ * (k ^ 2 * (C / c))) ^ 2 := by
    have : n ^ 2 / (2 * K0) + 2 * K0 * (‖A‖ * (k ^ 2 * (C / c))) ^ 2 - 2 * ‖A‖ * (k ^ 2 * (C / c) * n) = 2 * K0 * (n / (2 * K0) - ‖A‖ * (k ^ 2 * (C / c))) ^ 2 := by field_simp; ring
    have : 0 ≤ 2 * K0 * (n / (2 * K0) - ‖A‖ * (k ^ 2 * (C / c))) ^ 2 := by positivity
    linarith
  have q6 : 2 * K0 * (‖A‖ * (k ^ 2 * (C / c))) ^ 2 ≤ 2 * K0 * (C / c) ^ 2 * kb ^ 3 * (T * Qr P k v) := by
    calc _ = 2 * K0 * (C / c) ^ 2 * k ^ 3 * (k * ‖A‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  have q7 : n ^ 2 / K0 ≤ Qr P k χ := by rw [div_le_iff₀ (by linarith)]; linarith
  have q8 : n ^ 2 / (2 * K0) ≤ Qr P k v + 2 * K0 * (C / c) ^ 2 * kb ^ 3 * (T * Qr P k v) := by
    have : n ^ 2 / K0 = n ^ 2 / (2 * K0) + n ^ 2 / (2 * K0) := by field_simp; ring
    linarith
  rw [div_le_iff₀ (by linarith)] at q8
  nlinarith

/-- `G_k/F` as an element of `H¹`, with `‖G_k/F‖_k² ≤ J_k/c² + k²/c²` -/
theorem GF_bound (P : Prof c C) {k : ℝ} (hk : 0 < k) : ∃ E : H1, (∀ x > 0, H1.f E x = ((Gkf P k x / P.F x : ℝ) : ℂ)) ∧
    nk2 k E ≤ (Qr P k (Gk P hk) + k ^ 2) / c ^ 2 := by
  have hb := P.b_pos; have he := P.er_pos hk (zero_le_one); have hc := P.c_pos; have hF1 := P.F_pos one_pos
  have hbc := P.b_ge
  set m := P.F 1 / (P.b * P.er k 1) with hm
  have hF : ∀ x, 1 ≤ x → c ≤ P.F x := fun x hx => by have := P.F_ge x (by linarith); rwa [min_eq_right hx, mul_one] at this
  have hF0 : ∀ x ∈ Ici (1:ℝ), P.F x ≠ 0 := fun x hx => (hc.trans_le (hF x hx)).ne'
  have cv : ContinuousOn (fun x => m * P.er k x / P.F x) (Ici 1) := (continuous_const.mul (P.er_cont k)).continuousOn.div P.F_cont.continuousOn hF0
  have cv1 : ContinuousOn (fun x => (m * P.er1 k x * P.F x - m * P.er k x * P.F1 x) / P.F x ^ 2) (Ici 1) :=
    (((continuous_const.mul (P.er1_cont k)).mul P.F_cont).sub ((continuous_const.mul (P.er_cont k)).mul P.F1_cont)).continuousOn.div (P.F_cont.pow 2).continuousOn
      fun x hx => pow_ne_zero _ (hF0 x hx)
  have hms : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici 1) → AEStronglyMeasurable (fun x => ((g x : ℝ) : ℂ)) (volume.restrict (Ioi 1)) := fun hg =>
    Complex.continuous_ofReal.comp_aestronglyMeasurable ((hg.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  have m1 : MemLp (fun x => ((m * P.er k x / P.F x : ℝ) : ℂ)) 2 (volume.restrict (Ioi 1)) := by
    refine MemLp.of_le_mul (c := |m| / c) (mem_rest (er_mem P hk)) (hms cv) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_))
    have := hF x (le_of_lt hx)
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hc.trans_le this), div_mul_eq_mul_div]
    gcongr
  have m2 : MemLp (fun x => (((m * P.er1 k x * P.F x - m * P.er k x * P.F1 x) / P.F x ^ 2 : ℝ) : ℂ)) 2 (volume.restrict (Ioi 1)) := by
    have h1 : MemLp (fun x => ((|m| * C / c ^ 2 : ℝ) : ℂ) * ((|P.er1 k x| + |P.er k x| : ℝ) : ℂ)) 2 (volume.restrict (Ioi 1)) := by
      refine (mem_rest ?_).const_mul _
      refine ((er1_mem P hk).norm.ofReal.add (er_mem P hk).norm.ofReal).ae_eq (Eventually.of_forall fun x => ?_)
      rw [Pi.add_apply, Complex.norm_real, Complex.norm_real]; push_cast; rfl
    refine h1.mono (hms cv1) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_))
    have h2 := hF x (le_of_lt hx)
    have hx0 : 0 ≤ x := zero_le_one.trans (le_of_lt hx)
    have h3 := P.F1_le hx0; have h4 := P.F_le x hx0; have h5 := P.F_nonneg hx0; have hC := P.C_pos
    have key : |m * P.er1 k x * P.F x - m * P.er k x * P.F1 x| ≤ |m| * C * (|P.er1 k x| + |P.er k x|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg h5]
      calc _ ≤ |m| * |P.er1 k x| * C + |m| * |P.er k x| * C := by gcongr
        _ = _ := by ring
    rw [← Complex.ofReal_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_div, abs_of_nonneg (sq_nonneg (P.F x))]
    calc _ ≤ |m| * C * (|P.er1 k x| + |P.er k x|) / c ^ 2 := div_le_div₀ (by positivity) key (by positivity) (by gcongr)
      _ = _ := by ring
  obtain ⟨E, Ef, Ed⟩ := gluo_H1 (u := fun _ => 1 / P.b) (u1 := fun _ => 0) (v := fun x => m * P.er k x / P.F x)
    (v1 := fun x => (m * P.er1 k x * P.F x - m * P.er k x * P.F1 x) / P.F x ^ 2) continuous_const continuous_const (fun x _ => hasDerivAt_const x _) cv cv1
    (fun x hx => ((P.er_deriv hk (zero_lt_one.trans hx)).const_mul m).fun_div (P.hF x (zero_lt_one.trans hx)) (hF0 x (le_of_lt hx)))
    (show 1 / P.b = m * P.er k 1 / P.F 1 by rw [hm]; field_simp) m1 m2
  have hE : ∀ x > 0, gluo (fun _ => 1 / P.b) (fun x => m * P.er k x / P.F x) x = Gkf P k x / P.F x := fun x hx => by
    have := P.F_pos hx
    simp only [Gkf, gluo]; split_ifs with h
    · field_simp
    · rw [hm]; field_simp
  refine ⟨E, fun x hx => by rw [Ef x (le_of_lt hx), hE x hx], ?_⟩
  -- the two parts
  have g0 := ground_state P k ⟨_, Gk_zero P hk⟩
  simp only at g0
  have b1 : ‖H1.d E‖ ^ 2 ≤ 1 / c ^ 2 * SSq P (Gk P hk) := by
    rw [L2.norm_sq, SSq, ← integral_const_mul]
    refine integral_mono_ae (L2.memLp _).norm.integrable_sq (g0.1.const_mul _) ?_
    filter_upwards [Ed, Gk_d P hk, ae_μp_pos] with x a b hx
    have hFx := P.F_pos hx
    rw [a, b, Gk_f P hk hx.le, Gkf]
    rcases le_or_gt x 1 with h | h
    · simp only [gluo, if_pos h]; rw [Complex.ofReal_zero, norm_zero, zero_pow two_ne_zero]; positivity
    · simp only [gluo, if_neg (not_le.2 h)]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have e : (m * P.er1 k x * P.F x - m * P.er k x * P.F1 x) / P.F x ^ 2 = (P.F 1 * P.er1 k x / (P.b * P.er k 1) - P.g x * (P.F 1 * P.er k x / (P.b * P.er k 1))) / P.F x := by
        rw [hm]; unfold Prof.g; field_simp
      rw [e, div_pow, one_div, div_eq_inv_mul]
      gcongr; exact hF x h.le
  have b2 : ‖H1.toL2 E‖ ^ 2 ≤ 1 / c ^ 2 * (1 + ‖H1.toL2 (Gk P hk)‖ ^ 2) := by
    have i1 : IntegrableOn ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ))) (Ioi 0) := by
      have : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) := by simp
      exact ((integrable_indicator_iff measurableSet_Ioc).2 this).integrableOn
    have i2 := (H1.f_memLp (Gk P hk)).norm.integrable_sq
    have e1 : (1:ℝ) = ∫ x in Ioi (0:ℝ), (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_sub]; simp
    have e2 := integral_add i1 i2
    rw [H1.norm_toL2_sq, H1.norm_toL2_sq]
    nth_rewrite 2 [e1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e2.le (by positivity))
    rw [← integral_const_mul]
    refine setIntegral_mono_on (H1.f_memLp E).norm.integrable_sq ((i1.add i2).const_mul _) measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hFx := P.F_pos hx0
    rcases le_or_gt x 1 with h | h
    · rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx0, h⟩), Ef x hx0.le, gluo, if_pos h, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow]
      have h1 : 1 / P.b ^ 2 ≤ 1 / c ^ 2 := by gcongr
      have h2 : 0 ≤ 1 / c ^ 2 * ‖H1.f (Gk P hk) x‖ ^ 2 := by positivity
      linarith
    · rw [Ef x hx0.le, hE x hx0, Gk_f P hk hx0.le, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, indicator_of_notMem (fun h' : x ∈ Ioc (0:ℝ) 1 => not_le.2 h h'.2), zero_add, div_pow, one_div, div_eq_inv_mul]
      gcongr; exact hF x h.le
  rw [g0.2]
  unfold nk2
  have b3 := mul_le_mul_of_nonneg_left b2 (sq_nonneg k)
  refine (add_le_add b1 b3).trans (le_of_eq ?_)
  simp only [SSq]; ring

end

end Tearing
