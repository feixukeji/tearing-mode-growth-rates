import Tearing.SupH

/-! # Lemma 4.1, complete statement -/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Tearing

noncomputable section

variable {c C : ℝ}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

set_option maxHeartbeats 1000000 in
/-- **Lemma 4.1** (`lem:outerdec`). `θ` is the fixed cut-off `ϑ` (any real function in `H¹(0,∞)` with `ϑ(0) = 1` and `ϑ = 0` on `[1/4,∞)`, in particular
every smooth cut-off as in the paper); `Gk P hk` is `G_k` and `J_k = Q(G_k)`. The constant `K` depends on the profile only through `(c, C)`, on `k̄` and on `ϑ`.
In order: the unique decomposition (4.1), the expansion (4.2), the asymptotics of `J_k`, the two lower bounds, and the bounds of `G_k` and `G_k/F`. -/
theorem Lem41 (hc : 0 < c) (hC : 1 ≤ C) {kb : ℝ} (hkb : 0 < kb) (θ : H1) (θ0 : H1.f θ 0 = 1) (θs : ∀ x, 1 / 4 ≤ x → H1.f θ x = 0)
    (θr : ∀ x, 0 ≤ x → conj (H1.f θ x) = H1.f θ x) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (k : ℝ) (hk : 0 < k), k ≤ kb →
    (∀ (ψ : H1) (p A : ℂ) (χ : H1), (ψ = p • θ + A • Gk P hk + χ ∧ H1.f χ 0 = 0 ∧ H1.f χ 1 = 0) ↔
      (p = H1.f ψ 0 ∧ A = P.b * H1.f ψ 1 / P.F 1 ∧ χ = ψ - p • θ - A • Gk P hk)) ∧
    (∃ ρ : ℝ, |ρ| ≤ K * k ^ 2 ∧ ∀ (p A : ℂ) (χ : H1), H1.f χ 0 = 0 → H1.f χ 1 = 0 →
      |Qr P k (p • θ + A • Gk P hk + χ) - (Qr P k (Gk P hk) * ‖A‖ ^ 2 - 2 * (1 + ρ) * (conj p * A).re + Qr P k χ)| ≤
        K * ‖p‖ ^ 2 + K * ((‖p‖ + k ^ 2 * ‖A‖) * nk k χ)) ∧
    |Qr P k (Gk P hk) - k * P.B ^ 2 / P.b ^ 2| ≤ K * k ^ 2 ∧
    (∀ χ : H1, H1.f χ 0 = 0 → H1.f χ 1 = 0 → nk k χ ^ 2 ≤ K * Qr P k χ) ∧
    (∀ (A : ℂ) (χ : H1), H1.f χ 0 = 0 → H1.f χ 1 = 0 → k * ‖A‖ ^ 2 + nk k χ ^ 2 ≤ K * Qr P k (A • Gk P hk + χ)) ∧
    nk k (Gk P hk) ≤ K ∧ ∃ E : H1, (∀ x > 0, H1.f E x = ((Gkf P k x / P.F x : ℝ) : ℂ)) ∧ nk k E ^ 2 ≤ K * k := by
  obtain ⟨K0, hK0, h0⟩ := nk2_le_Q hc hC
  obtain ⟨K1, hK1, h1⟩ := Jk_low hc hC
  obtain ⟨K2, hK2, h2⟩ := Jk_up hc hC
  obtain ⟨K3, hK3, h3⟩ := Q_AG hc hC hkb
  have hC0 : 0 < C := by linarith
  set t := ‖θ‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  set M4 := t ^ 2 * (1 + kb ^ 2) + C * t ^ 2 with hM4
  set M5 := 2 * (t * (1 + kb) + C * t) + 2 * (C / c) with hM5
  set M6 := C / c * t with hM6
  set Jb := kb * C ^ 2 / c ^ 2 + K2 * kb ^ 2 with hJb
  set M7 := K0 * (Jb + (C / c) ^ 2) with hM7
  set M8 := (C ^ 2 / c ^ 2 + K2 * kb + kb) / c ^ 2 with hM8
  have m4 : 0 ≤ M4 := by positivity
  have m5 : 0 ≤ M5 := by positivity
  have m6 : 0 ≤ M6 := by positivity
  have m7 : 0 ≤ M7 := by positivity
  have m8 : 0 ≤ M8 := by positivity
  refine ⟨1 + K0 + K1 + K2 + K3 + M4 + M5 + M6 + M7 + M8, by linarith, fun P k hk hkk => ?_⟩
  set K := 1 + K0 + K1 + K2 + K3 + M4 + M5 + M6 + M7 + M8 with hK
  have hb := P.b_pos; have hF1 := P.F_pos one_pos; have hbC := P.b_le; have hbc := P.b_ge
  have hbC' : (P.b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have hFC' : (P.F 1:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hF1.ne'
  have θ1 : H1.f θ 1 = 0 := θs 1 (by norm_num)
  have hJ := h2 P k hk
  have hBb : P.B ^ 2 / P.b ^ 2 ≤ C ^ 2 / c ^ 2 := by have := P.B_pos; have := P.B_le; gcongr
  have hθf : ∀ x, ‖H1.f θ x‖ ≤ t := H1.f_norm_le θ
  have hθn := H1.norm_sq θ
  have hθL : ‖H1.toL2 θ‖ ≤ t := by refine le_of_sq_le_sq ?_ ht0; rw [ht, hθn]; nlinarith [sq_nonneg ‖H1.d θ‖]
  have hθd : ‖H1.d θ‖ ≤ t := by refine le_of_sq_le_sq ?_ ht0; rw [ht, hθn]; nlinarith [sq_nonneg ‖H1.toL2 θ‖]
  have hnθ2 : nk2 k θ ≤ t ^ 2 * (1 + kb ^ 2) := by
    unfold nk2
    calc _ ≤ t ^ 2 + kb ^ 2 * t ^ 2 := by gcongr
      _ = _ := by ring
  have hnθ : nk k θ ≤ t * (1 + kb) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← nk2_eq_sq]; refine hnθ2.trans ?_
    rw [mul_pow]; gcongr; nlinarith
  refine ⟨fun ψ p A χ => ⟨?_, ?_⟩, ?_, ?_, fun χ χ0 χ1 => ?_, fun A χ χ0 χ1 => ?_, ?_, ?_⟩
  · rintro ⟨rfl, χ0, χ1⟩
    refine ⟨?_, ?_, by abel⟩
    · rw [H1.f_add, H1.f_add, H1.f_smul, H1.f_smul, θ0, Gk_zero, χ0]; ring
    · rw [H1.f_add, H1.f_add, H1.f_smul, H1.f_smul, θ1, Gk_one, χ1]; push_cast; field_simp; ring
  · rintro ⟨hp, hA, rfl⟩
    refine ⟨by abel, ?_, ?_⟩
    · rw [H1.f_sub, H1.f_sub, H1.f_smul, H1.f_smul, θ0, Gk_zero, hp]; ring
    · rw [H1.f_sub, H1.f_sub, H1.f_smul, H1.f_smul, θ1, Gk_one, hA]; push_cast; field_simp; ring
  · -- the expansion
    set s : ℝ := ∫ x in (0:ℝ)..1, P.F x / P.b * (H1.f θ x).re with hs
    have hsb : |s| ≤ M6 := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := fun x => P.F x / P.b * (H1.f θ x).re) (C := C / c * t)
        (fun x hx => by
          rw [uIoc_of_le zero_le_one] at hx
          have h4 := P.F_nonneg hx.1.le
          rw [norm_mul, Real.norm_of_nonneg (by positivity)]
          gcongr
          · exact P.F_le x hx.1.le
          · exact (Complex.abs_re_le_norm _).trans (hθf x))
      simpa using this
    have hGθ : Qs P k (Gk P hk) θ = ((-1 + k ^ 2 * s : ℝ) : ℂ) := by
      rw [Qs_Gk P hk, θ0, θ1]
      have : (∫ x in (0:ℝ)..1, ((P.F x / P.b : ℝ) : ℂ) * conj (H1.f θ x)) = (s : ℂ) := by
        rw [hs, ← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le zero_le_one] at hx
        rw [θr x hx.1]
        have : H1.f θ x = ((H1.f θ x).re : ℂ) := (Complex.conj_eq_iff_re.1 (θr x hx.1)).symm
        nth_rewrite 1 [this]; push_cast; ring
      rw [this]; simp
    have hθχ : ∀ χ : H1, H1.f χ 0 = 0 → ‖Qs P k θ χ‖ ≤ (t * (1 + kb) + C * t) * nk k χ := fun χ χ0 => by
      have hn : 0 ≤ nk k χ := Real.sqrt_nonneg _
      have a1 : ‖ipk k θ χ‖ ≤ t * (1 + kb) * nk k χ := (ipk_le k θ χ).trans (mul_le_mul_of_nonneg_right hnθ hn)
      have a2 : ‖⟪H1.toL2 χ, mulL P.V (H1.toL2 θ)⟫‖ ≤ C * t * nk k χ := by
        rw [mulL_add_inner P.bddV]
        have i1 : IntegrableOn ((Ioc (0:ℝ) 1).indicator (fun _ => C * t * nk k χ)) (Ioi 0) := by
          have : IntegrableOn (fun _ : ℝ => C * t * nk k χ) (Ioc 0 1) := continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
          exact ((integrable_indicator_iff measurableSet_Ioc).2 this).integrableOn
        refine (norm_integral_le_of_norm_le i1 ?_).trans (le_of_eq ?_)
        · filter_upwards [H1.ae_eq θ, H1.ae_eq χ, ae_μp_pos] with x a b hx
          rw [a, b]
          rcases le_or_gt x 1 with h | h
          · rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx, h⟩), norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj, mul_assoc]
            have h5 := H1.f_sub_zero_le χ hx.le
            rw [χ0, sub_zero] at h5
            have h6 : √x ≤ 1 := Real.sqrt_le_one.2 h
            have h7 : ‖H1.f χ x‖ ≤ nk k χ := by
              calc _ ≤ √x * ‖H1.d χ‖ := h5
                _ ≤ 1 * nk k χ := by gcongr; exact d_le_nk' k χ
                _ = _ := one_mul _
            gcongr
            exacts [P.V_le hx.le, hθf x]
          · rw [θs x (by linarith)]; simp only [zero_mul, mul_zero, norm_zero]
            exact indicator_nonneg (fun _ _ => mul_nonneg (by positivity) hn) _
        · rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_sub]; simp
      unfold Qs
      refine (norm_sub_le _ _).trans ?_
      linarith
    have hθθ : |Qr P k θ| ≤ M4 := by
      have := Vq_abs_le P θ
      have h5 : |Qr P k θ| ≤ nk2 k θ + |Vq P θ| := by
        unfold Qr; refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg (nk2_nonneg k θ)]
      have : C * ‖H1.toL2 θ‖ ^ 2 ≤ C * t ^ 2 := by gcongr
      linarith
    refine ⟨-(k ^ 2 * s), ?_, fun p A χ χ0 χ1 => ?_⟩
    · rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg k), mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg k)
    have hGχ := Qs_Gk_le P hk χ0 χ1
    have hn : 0 ≤ nk k χ := Real.sqrt_nonneg _
    have e : ((Qr P k (p • θ + A • Gk P hk + χ) - (Qr P k (Gk P hk) * ‖A‖ ^ 2 - 2 * (1 + -(k ^ 2 * s)) * (conj p * A).re + Qr P k χ) : ℝ) : ℂ) =
        ((‖p‖ ^ 2 * Qr P k θ : ℝ) : ℂ) + (p * Qs P k θ χ + conj (p * Qs P k θ χ)) + (A * Qs P k (Gk P hk) χ + conj (A * Qs P k (Gk P hk) χ)) := by
      have e1 : Qs P k (p • θ + A • Gk P hk + χ) (p • θ + A • Gk P hk + χ) = (p * conj p) * Qs P k θ θ + (A * conj A) * Qs P k (Gk P hk) (Gk P hk) + Qs P k χ χ +
          (A * conj p * Qs P k (Gk P hk) θ + p * conj A * Qs P k θ (Gk P hk)) +
          (p * Qs P k θ χ + conj p * Qs P k χ θ) + (A * Qs P k (Gk P hk) χ + conj A * Qs P k χ (Gk P hk)) := by
        simp only [Qs_add_left, Qs_add_right, Qs_smul_left, Qs_smul_right]; ring
      have e2 : Qs P k θ (Gk P hk) = ((-1 + k ^ 2 * s : ℝ) : ℂ) := by rw [← Qs_conj, hGθ, Complex.conj_ofReal]
      rw [Qs_self, Qs_self, Qs_self, Qs_self, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.normSq_eq_norm_sq, hGθ, e2] at e1
      have e3 : (((conj p * A).re : ℝ) : ℂ) = (conj p * A + p * conj A) / 2 := by
        rw [Complex.re_eq_add_conj, map_mul, Complex.conj_conj]
      push_cast at e1 ⊢
      rw [e1, e3, map_mul, map_mul, Qs_conj, Qs_conj]; ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    have n1 : ‖((‖p‖ ^ 2 * Qr P k θ : ℝ) : ℂ)‖ ≤ M4 * ‖p‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖p‖), mul_comm]; gcongr
    have n2 : ‖p * Qs P k θ χ + conj (p * Qs P k θ χ)‖ ≤ 2 * (t * (1 + kb) + C * t) * (‖p‖ * nk k χ) := by
      refine (norm_add_le _ _).trans ?_
      rw [RCLike.norm_conj, norm_mul]
      have := mul_le_mul_of_nonneg_left (hθχ χ χ0) (norm_nonneg p)
      linarith
    have n3 : ‖A * Qs P k (Gk P hk) χ + conj (A * Qs P k (Gk P hk) χ)‖ ≤ 2 * (C / c) * (k ^ 2 * ‖A‖ * nk k χ) := by
      refine (norm_add_le _ _).trans ?_
      rw [RCLike.norm_conj, norm_mul]
      have := mul_le_mul_of_nonneg_left hGχ (norm_nonneg A)
      linarith
    have n4 : 2 * (t * (1 + kb) + C * t) * (‖p‖ * nk k χ) ≤ M5 * (‖p‖ * nk k χ) := by
      gcongr; rw [hM5]; have : 0 ≤ 2 * (C / c) := by positivity
      linarith
    have n5 : 2 * (C / c) * (k ^ 2 * ‖A‖ * nk k χ) ≤ M5 * (k ^ 2 * ‖A‖ * nk k χ) := by
      gcongr; rw [hM5]; have : 0 ≤ 2 * (t * (1 + kb) + C * t) := by positivity
      linarith
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3).trans ?_)
    have n6 : M4 * ‖p‖ ^ 2 ≤ K * ‖p‖ ^ 2 := by gcongr; linarith
    have n7 : M5 * ((‖p‖ + k ^ 2 * ‖A‖) * nk k χ) ≤ K * ((‖p‖ + k ^ 2 * ‖A‖) * nk k χ) := by gcongr; linarith
    have n8 : M5 * ((‖p‖ + k ^ 2 * ‖A‖) * nk k χ) = M5 * (‖p‖ * nk k χ) + M5 * (k ^ 2 * ‖A‖ * nk k χ) := by ring
    linarith
  · have a1 := h1 P k hk
    have a2 : K1 * k ^ 2 ≤ K * k ^ 2 := by gcongr; linarith
    have a3 : K2 * k ^ 2 ≤ K * k ^ 2 := by gcongr; linarith
    rw [abs_le]; constructor <;> linarith
  · have q := h0 P k ⟨χ, χ0⟩
    simp only [χ1, norm_zero] at q
    rw [zero_pow two_ne_zero, add_zero, nk2_eq_sq] at q
    have hQ : 0 ≤ Qr P k χ := le_trans (by positivity) (Qr_ge P k ⟨χ, χ0⟩)
    exact q.trans (by gcongr; linarith)
  · have q := h3 P k hk hkk A χ χ0 χ1
    rw [nk2_eq_sq] at q
    have v0 : H1.f (A • Gk P hk + χ) 0 = 0 := by rw [H1.f_add, H1.f_smul, Gk_zero, χ0]; ring
    have hQ : 0 ≤ Qr P k (A • Gk P hk + χ) := le_trans (by positivity) (Qr_ge P k ⟨_, v0⟩)
    exact q.trans (by gcongr; linarith)
  · have q := h0 P k ⟨_, Gk_zero P hk⟩
    simp only at q
    rw [Gk_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at q
    have a1 : k * P.B ^ 2 / P.b ^ 2 ≤ kb * C ^ 2 / c ^ 2 := by rw [mul_div_assoc, mul_div_assoc]; gcongr
    have a2 : K2 * k ^ 2 ≤ K2 * kb ^ 2 := by gcongr
    have a3 : (P.F 1 / P.b) ^ 2 ≤ (C / c) ^ 2 := by gcongr; exact P.F_le 1 zero_le_one
    have a4 : nk2 k (Gk P hk) ≤ M7 := q.trans (by rw [hM7]; gcongr; linarith)
    refine Real.sqrt_le_iff.2 ⟨by linarith, a4.trans ?_⟩
    have : 1 ≤ K := by linarith
    nlinarith
  · obtain ⟨E, hE, hE2⟩ := GF_bound P hk
    refine ⟨E, hE, ?_⟩
    rw [← nk2_eq_sq]
    refine hE2.trans ?_
    have a1 : Qr P k (Gk P hk) + k ^ 2 ≤ (C ^ 2 / c ^ 2 + K2 * kb + kb) * k := by
      have b1 : k * P.B ^ 2 / P.b ^ 2 ≤ C ^ 2 / c ^ 2 * k := by rw [mul_div_assoc, mul_comm]; gcongr
      have b2 : K2 * k ^ 2 ≤ K2 * kb * k := by rw [sq, ← mul_assoc]; gcongr
      have b3 : k ^ 2 ≤ kb * k := by rw [sq]; gcongr
      linarith
    calc _ ≤ (C ^ 2 / c ^ 2 + K2 * kb + kb) * k / c ^ 2 := by gcongr
      _ = M8 * k := by rw [hM8]; ring
      _ ≤ _ := by gcongr; linarith

end

end Tearing
