import Tearing.CF

/-! # The constant-flux energy: value and minimum -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem qe_le_const {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) (hEa : E ≤ √a) {x : ℝ} (hx : 0 < x) :
    (1 + E * x) * ‖qb a x‖ ≤ 2 * KL := by
  have h1 := qb_le (sec_real ha) x
  have hKL := KL_pos
  rw [Complex.norm_real, Real.norm_of_nonneg ha.le] at h1
  have hs := Real.sq_sqrt ha.le
  set y := √a * x with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : a * x ^ 2 = y ^ 2 := by rw [hy, mul_pow, hs]
  rw [hy2] at h1
  have h2 : E * x ≤ y := by rw [hy]; gcongr
  calc _ ≤ (1 + y) * (KL * (1 / (1 + y ^ 2) ^ 2)) := by gcongr
    _ = KL * ((1 + y) / (1 + y ^ 2) ^ 2) := by ring
    _ ≤ KL * 2 := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (y - 1), sq_nonneg y, mul_nonneg hy0 hy0, sq_nonneg (y ^ 2)]
    _ = _ := by ring

/-- relative error of the constant-flux energy -/
def omR (E σ a : ℝ) : ℝ := E * a ^ (-(1/2):ℝ) + σ * a⁻¹ + a ^ (-(1/4):ℝ) + σ⁻¹

set_option maxHeartbeats 1000000 in
theorem cf_value (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {M0 : ℝ} (hM0 : 0 ≤ M0) :
    ∃ K, 0 < K ∧ ∀ (P : Prof c C) (k E σ κ a : ℝ) (h : CFP P kb k E σ κ a) (m : ℝ → ℝ), BddM m →
      (∀ x > 0, |m x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) →
      |wq m (wL P (Ua P h)) + κ * nk2 k (HH.x (Ua P h)) - σ * a ^ (-(1/2):ℝ) * C0| ≤
        K * (σ * a ^ (-(1/2):ℝ)) * omR E σ a := by
  obtain ⟨K1, hK1, h1⟩ := kin_real hc hC kb hkb
  obtain ⟨K3, hK3, h3⟩ := qe_six
  have hC0 : 0 < C := by linarith
  have hKL := KL_pos
  have hC00 : 0 ≤ C0 := by rw [C0_eq]; positivity
  set Y := K1 + (C0 + 2 * K3) + 1 with hY
  have hY0 : 0 < Y := by positivity
  refine ⟨K1 * Y + 2 * K3 + 2 * KL * M0 * K3 * 2, by positivity, fun P k E σ κ a h m hm hmσ => ?_⟩
  have hk := h.hk; have ha0 := h.a0; have ha1 := h.a1; have hσ0 : 0 < σ := one_pos.trans_le h.hσ
  have hE0 := h.E0
  have hSec := sec_real ha0
  have hna : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hsσ2 : √σ * √σ = σ := Real.mul_self_sqrt hσ0.le
  set U := Ua P h with hU
  set wa := wL P U with hwa
  have hwle := wUa_le h
  rw [← hU, ← hwa] at hwle
  have hwe := wUa h
  rw [← hU, ← hwa] at hwe
  have hbm1 : BddM (fun x => m x - σ) := by
    obtain ⟨M, hM⟩ := hm.bdd
    exact ⟨hm.meas.sub aestronglyMeasurable_const, M + |σ|, fun x hx => (abs_sub _ _).trans (by linarith [hM x hx])⟩
  have hp1 : HH.p1 U = P.e k := rfl
  -- (a) `∫ q e²`
  have hA : ‖⟪H1.toL2 (P.e k), wa⟫ - (a ^ (-(1/2):ℝ) * C0 : ℝ)‖ ≤ 2 * K3 * (E * a⁻¹) := by
    have e1 : ⟪H1.toL2 (P.e k), wa⟫ - (a ^ (-(1/2):ℝ) * C0 : ℝ) =
        ∫ x in Ioi (0:ℝ), (wa x * conj ((H1.toL2 (P.e k) : ℝ → ℂ) x) - qb a x) := by
      rw [integral_sub]
      · rw [L2.inner_eq, integral_qb hSec, Complex.ofReal_mul, Complex.ofReal_cpow ha0.le]
        push_cast; ring
      · exact (L2.integrable_inner (𝕜 := ℂ) (H1.toL2 (P.e k)) wa).congr
          (Eventually.of_forall fun x => by simp [RCLike.inner_apply])
      · exact (qb_integrable hSec).integrableOn
    rw [e1]
    have := h3 a E hSec hE0.le (by rw [hna]; exact h.Ea)
      (fun x => wa x * conj ((H1.toL2 (P.e k) : ℝ → ℂ) x) - qb a x) 0 0 (2 * E) 0 0 0 le_rfl le_rfl
      (by positivity) le_rfl le_rfl le_rfl
      (by
        filter_upwards [hwe, H1.ae_eq (P.e k), ae_μp_pos] with x b1 b2 hx
        rw [b1, b2, P.f_e hk hx.le, Complex.conj_ofReal]
        have g1 := h.hE.e_sub hk hx.le
        have g2 : qb a x * P.er k x * P.er k x - qb a x = qb a x * (((P.er k x - 1) * (P.er k x + 1) : ℝ) : ℂ) := by
          push_cast; ring
        rw [g2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have g3 : |P.er k x + 1| ≤ 2 * (1 + E * x) := by
          have := abs_le.1 g1
          have : 0 ≤ E * x := by positivity
          rw [abs_le]; constructor <;> linarith
        calc _ ≤ ‖qb a x‖ * (E * x * (2 * (1 + E * x))) := by gcongr
          _ = _ := by ring)
    rw [hna, Real.rpow_neg_one] at this
    refine this.trans (le_of_eq (by ring))
  -- (b) weight correction
  have hB : ‖⟪wa, mulL (fun x => m x - σ) wa⟫‖ ≤ 2 * KL * M0 * K3 * (a ^ (-(1/2):ℝ) + 2 * (σ * a ^ (-(3/4):ℝ))) := by
    rw [L2.inner_eq]
    have := h3 a E hSec hE0.le (by rw [hna]; exact h.Ea)
      (fun x => (mulL (fun x => m x - σ) wa : ℝ → ℂ) x * conj (wa x)) (2 * KL * M0) (2 * KL * M0 * σ) (2 * KL * M0 * σ)
        0 0 0 (by positivity) (by positivity) (by positivity) le_rfl le_rfl le_rfl
      (by
        filter_upwards [hwle, mulL_ae hbm1 wa, ae_μp_pos] with x b1 b2 hx
        rw [norm_mul, RCLike.norm_conj, b2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have g1 := qe_le_const ha0 hE0.le h.Ea hx
        have g2 : x ^ (3/4:ℝ) ≤ x ^ (1/2:ℝ) + x := by
          rcases le_total x 1 with hx1 | hx1
          · have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show (1/2:ℝ) ≤ 3/4 by norm_num); linarith
          · have := Real.rpow_le_rpow_of_exponent_le hx1 (show (3/4:ℝ) ≤ 1 by norm_num)
            rw [Real.rpow_one] at this
            have h0 : 0 ≤ x ^ (1/2:ℝ) := by positivity
            linarith
        have g3 : 0 ≤ (1 + E * x) * ‖qb a x‖ := by positivity
        calc _ ≤ (M0 * (1 + σ * x ^ (3/4:ℝ))) * ((1 + E * x) * ‖qb a x‖) * ((1 + E * x) * ‖qb a x‖) := by
              gcongr; exact hmσ x hx
          _ ≤ (M0 * (1 + σ * (x ^ (1/2:ℝ) + x))) * ((1 + E * x) * ‖qb a x‖) * (2 * KL) := by gcongr
          _ = _ := by ring)
    rw [hna] at this
    refine this.trans ?_
    have r1 : a ^ (-1:ℝ) ≤ a ^ (-(3/4):ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    calc _ = 2 * KL * M0 * K3 * (a ^ (-(1/2):ℝ) + (σ * a ^ (-(3/4):ℝ) + σ * a ^ (-1:ℝ))) := by ring
      _ ≤ 2 * KL * M0 * K3 * (a ^ (-(1/2):ℝ) + (σ * a ^ (-(3/4):ℝ) + σ * a ^ (-(3/4):ℝ))) := by gcongr
      _ = _ := by ring
  -- (c) kinetic identity
  set y := √κ * nk k (HH.x U) with hy
  have hy0 : 0 ≤ y := mul_nonneg (Real.sqrt_nonneg _) (nk_nonneg _ _)
  have hy2 : y ^ 2 = κ * nk2 k (HH.x U) := by rw [hy, mul_pow, Real.sq_sqrt h.hκ.le, nk_sq]
  have hkin := h1 P k E σ κ a h (HH.p2 U)
  rw [← HH.x_eq, ← hU, ← hwa, ← hy, ipk_self] at hkin
  obtain ⟨R, hR⟩ : ∃ R, R = (κ:ℂ) * (nk2 k (HH.x U) : ℂ) - σ * ⟪H1.toL2 (HH.x U), mulL P.F wa⟫ := ⟨_, rfl⟩
  rw [← hR] at hkin
  have eW : mulL P.F (H1.toL2 (HH.x U)) = H1.toL2 (P.e k) - wa := by
    rw [hwa, wL_apply, wv, hp1]; abel
  have e3 : ⟪H1.toL2 (HH.x U), mulL P.F wa⟫ = ⟪H1.toL2 (P.e k), wa⟫ - (‖wa‖ ^ 2 : ℝ) := by
    rw [← mulL_symm P.bddF, eW, inner_sub_left, inner_self_eq_norm_sq_to_K]; norm_cast
  have ha12 : E * a ^ (-(1/2):ℝ) ≤ 1 := by
    have := h.Ea
    rw [Real.rpow_neg ha0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ this (Real.sqrt_nonneg _)
  have r14 : a ^ (-(1/2):ℝ) = a ^ (-(1/4):ℝ) * a ^ (-(1/4):ℝ) := by rw [← Real.rpow_add ha0]; norm_num
  have r34 : a ^ (-(3/4):ℝ) = a ^ (-(1/2):ℝ) * a ^ (-(1/4):ℝ) := by rw [← Real.rpow_add ha0]; norm_num
  have r1' : a⁻¹ = a ^ (-(1/2):ℝ) * a ^ (-(1/2):ℝ) := by
    rw [← Real.rpow_add ha0, ← Real.rpow_neg_one]; norm_num
  set g := √σ * a ^ (-(1/4):ℝ) with hg
  have hg0 : 0 < g := by positivity
  have hg2 : g * g = σ * a ^ (-(1/2):ℝ) := by
    rw [hg, r14]; linear_combination (a ^ (-(1/4):ℝ) * a ^ (-(1/4):ℝ)) * hsσ2
  have hyb : y ≤ Y * g := by
    have q1 : y ^ 2 ≤ K1 * g * y + (C0 + 2 * K3) * (g * g) := by
      have e4 : ((y ^ 2 : ℝ) : ℂ) = R + σ * (⟪H1.toL2 (P.e k), wa⟫ - (‖wa‖ ^ 2 : ℝ)) := by
        rw [hR, e3, hy2]; push_cast; ring
      have e5 := congrArg Complex.re e4
      rw [Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re] at e5
      have q2 : R.re ≤ K1 * g * y := by
        refine (Complex.re_le_norm _).trans (hkin.trans ?_)
        have : E * √σ * a ^ (-(3/4):ℝ) ≤ g := by
          rw [r34]
          calc _ = (E * a ^ (-(1/2):ℝ)) * g := by rw [hg]; ring
            _ ≤ 1 * g := by gcongr
            _ = g := one_mul _
        gcongr
      have q3 : (⟪H1.toL2 (P.e k), wa⟫).re ≤ (C0 + 2 * K3) * a ^ (-(1/2):ℝ) := by
        have := (Complex.re_le_norm _).trans hA
        rw [Complex.sub_re, Complex.ofReal_re] at this
        have q4 : 2 * K3 * (E * a⁻¹) ≤ 2 * K3 * a ^ (-(1/2):ℝ) := by
          rw [r1']
          calc _ = 2 * K3 * ((E * a ^ (-(1/2):ℝ)) * a ^ (-(1/2):ℝ)) := by ring
            _ ≤ 2 * K3 * (1 * a ^ (-(1/2):ℝ)) := by gcongr
            _ = _ := by ring
        linarith
      rw [e5, hg2]
      have q5 : 0 ≤ σ * ‖wa‖ ^ 2 := by positivity
      have q6 := mul_le_mul_of_nonneg_left q3 hσ0.le
      nlinarith
    by_contra hcon
    push Not at hcon
    have p1 : K1 * g ≤ y := le_trans (by gcongr; rw [hY]; linarith) hcon.le
    have p3 : (C0 + 2 * K3 + 1) * g < y - K1 * g := by rw [hY] at hcon; linarith
    have p4 : 0 ≤ (C0 + 2 * K3) * (g * g) := by positivity
    have p5 : g ≤ y := le_trans (le_mul_of_one_le_left hg0.le (by rw [hY]; linarith)) hcon.le
    have p6 : (C0 + 2 * K3 + 1) * g * g ≤ (y - K1 * g) * y := mul_le_mul p3.le p5 hg0.le (by linarith)
    nlinarith [mul_pos hg0 hg0]
  have hRb : ‖R‖ ≤ K1 * Y * (σ * (E * a⁻¹)) := by
    refine hkin.trans ?_
    calc _ ≤ K1 * (E * √σ * a ^ (-(3/4):ℝ)) * (Y * g) := by gcongr
      _ = K1 * Y * ((√σ * √σ) * (E * (a ^ (-(1/2):ℝ) * (a ^ (-(1/4):ℝ) * a ^ (-(1/4):ℝ))))) := by
          rw [hg, r34]; ring
      _ = _ := by rw [← r14, ← r1', hsσ2]
  -- total
  have e6 : ((wq m wa + κ * nk2 k (HH.x U) - σ * a ^ (-(1/2):ℝ) * C0 : ℝ) : ℂ) =
      R + σ * (⟪H1.toL2 (P.e k), wa⟫ - (a ^ (-(1/2):ℝ) * C0 : ℝ)) + ⟪wa, mulL (fun x => m x - σ) wa⟫ := by
    have e7 : (wq m wa : ℂ) = σ * (‖wa‖ ^ 2 : ℝ) + ⟪wa, mulL (fun x => m x - σ) wa⟫ := by
      rw [← inner_mulL_self hm]
      have : mulL m wa = (σ:ℂ) • wa + mulL (fun x => m x - σ) wa := by
        apply Lp.ext
        filter_upwards [mulL_ae hm wa, Lp.coeFn_add ((σ:ℂ) • wa) (mulL (fun x => m x - σ) wa),
          Lp.coeFn_smul (σ:ℂ) wa, mulL_ae hbm1 wa] with x b1 b2 b3 b4
        rw [b1, b2, Pi.add_apply, b3, Pi.smul_apply, b4, smul_eq_mul]; push_cast; ring
      rw [this, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hR, e3]
    push_cast at e7 ⊢
    rw [e7]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e6]
  have hA' : ‖(σ:ℂ) * (⟪H1.toL2 (P.e k), wa⟫ - (a ^ (-(1/2):ℝ) * C0 : ℝ))‖ ≤ 2 * K3 * (σ * (E * a⁻¹)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
    calc _ ≤ σ * (2 * K3 * (E * a⁻¹)) := by gcongr
      _ = _ := by ring
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hRb hA')) hB).trans ?_)
  · unfold omR
    rw [r34, r1']
    set l := a ^ (-(1/2):ℝ)
    set l' := a ^ (-(1/4):ℝ)
    have hl : 0 < l := by positivity
    have hl' : 0 < l' := by positivity
    have hσi : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ0.ne'
    have c1 : 0 ≤ K1 * Y := by positivity
    have c2 : 0 ≤ 2 * K3 := by positivity
    have c3 : 0 ≤ 2 * KL * M0 * K3 := by positivity
    have hσi0 : 0 < σ⁻¹ := by positivity
    have T : K1 * Y * (σ * (E * (l * l))) + 2 * K3 * (σ * (E * (l * l))) + 2 * KL * M0 * K3 * (l + 2 * (σ * (l * l'))) =
        σ * l * ((K1 * Y + 2 * K3) * (E * l) + 2 * KL * M0 * K3 * 2 * l' + 2 * KL * M0 * K3 * σ⁻¹) := by
      have : l = σ * σ⁻¹ * l := by rw [hσi, one_mul]
      calc _ = K1 * Y * (σ * (E * (l * l))) + 2 * K3 * (σ * (E * (l * l))) + 2 * KL * M0 * K3 * (σ * σ⁻¹ * l + 2 * (σ * (l * l'))) := by rw [← this]
        _ = _ := by ring
    rw [T]
    have hEl : 0 ≤ E * l := by positivity
    have hsl : 0 ≤ σ * (l * l) := by positivity
    calc _ ≤ σ * l * ((K1 * Y + 2 * K3 + 2 * KL * M0 * K3 * 2) * (E * l + σ * (l * l) + l' + σ⁻¹)) := by
          gcongr
          have w1 := mul_nonneg c3 hEl
          have w2 := mul_nonneg (add_nonneg c1 c2) hsl
          have w3 := mul_nonneg c3 hsl
          have w4 := mul_nonneg (add_nonneg c1 c2) hl'.le
          have w5 := mul_nonneg (add_nonneg c1 c2) hσi0.le
          have w6 := mul_nonneg c3 hσi0.le
          nlinarith
      _ = _ := by ring

theorem rhoR_sq {E σ a : ℝ} (hE : 0 < E) (hσ : 1 ≤ σ) (ha : 1 ≤ a) (hEa : E ≤ √a) :
    rhoR E σ a ^ 2 ≤ 4 * (σ * a ^ (-(1/2):ℝ)) * omR E σ a := by
  have ha0 : 0 < a := by linarith
  have hσ0 : 0 < σ := by linarith
  have hs2 : √σ ^ 2 = σ := Real.sq_sqrt hσ0.le
  have hs0 : 0 < √σ := Real.sqrt_pos.2 hσ0
  have r34 : a ^ (-(3/4):ℝ) = a ^ (-(1/4):ℝ) * a ^ (-(1/4):ℝ) * a ^ (-(1/4):ℝ) := by
    rw [← Real.rpow_add ha0, ← Real.rpow_add ha0]; norm_num
  have r38 : (a ^ (-(3/8):ℝ)) ^ 2 = a ^ (-(1/4):ℝ) * a ^ (-(1/4):ℝ) * a ^ (-(1/4):ℝ) := by
    rw [← Real.rpow_add ha0, ← Real.rpow_add ha0, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
  have r14 : a ^ (-(1/2):ℝ) = a ^ (-(1/4):ℝ) * a ^ (-(1/4):ℝ) := by rw [← Real.rpow_add ha0]; norm_num
  have r1' : a⁻¹ = a ^ (-(1/2):ℝ) * a ^ (-(1/2):ℝ) := by
    rw [← Real.rpow_add ha0, ← Real.rpow_neg_one]; norm_num
  have ha12 : E * a ^ (-(1/2):ℝ) ≤ 1 := by
    rw [Real.rpow_neg ha0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ hEa (Real.sqrt_nonneg _)
  have hl1 : a ^ (-(1/4):ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  unfold rhoR omR
  rw [r1', r34]
  rw [r14] at *
  set l := a ^ (-(1/4):ℝ)
  set t := a ^ (-(3/8):ℝ)
  have hl : 0 < l := by positivity
  have hσi : σ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hσ
  have hσi0 : 0 < σ⁻¹ := by positivity
  have h4 : ∀ x y z w : ℝ, (x + y + z + w) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := fun x y z w => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (x - w), sq_nonneg (y - z), sq_nonneg (y - w), sq_nonneg (z - w)]
  refine (h4 _ _ _ _).trans ?_
  have e1 : (E * √σ * (l * l * l)) ^ 2 = σ * (l * l) * ((E * (l * l)) * (E * (l * l))) := by
    rw [mul_pow, mul_pow, hs2]; ring
  have e2 : (σ * (l * l * l)) ^ 2 = σ * (l * l) * (σ * (l * l * (l * l))) := by ring
  have e3 : (√σ * t) ^ 2 = σ * (l * l) * l := by rw [mul_pow, hs2, r38]; ring
  have e4 : ((√σ)⁻¹ * l) ^ 2 = σ * (l * l) * (σ⁻¹ * σ⁻¹) := by
    rw [mul_pow, inv_pow, hs2]; field_simp
  rw [e1, e2, e3, e4]
  have g1 : (E * (l * l)) * (E * (l * l)) ≤ E * (l * l) := mul_le_of_le_one_left (by positivity) ha12
  have g2 : σ⁻¹ * σ⁻¹ ≤ σ⁻¹ := mul_le_of_le_one_left hσi0.le hσi
  have hG : 0 ≤ σ * (l * l) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left g1 hG, mul_le_mul_of_nonneg_left g2 hG]

/-- **The constant-flux energy** (4.3): lower bound for all `U`, upper bound for the trial pair. -/
theorem cf_main (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {M0 : ℝ} (hM0 : 0 ≤ M0) :
    ∃ K, 0 < K ∧ ∀ (P : Prof c C) (k E σ κ a : ℝ) (h : CFP P kb k E σ κ a) (m : ℝ → ℝ), BddM m →
      (∀ x > 0, 0 ≤ m x) → (∀ x > 0, |m x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) →
      (∀ U : HH, ‖HH.p0 U‖ ^ 2 * (-P.D k + σ * a ^ (-(1/2):ℝ) * (C0 - K * omR E σ a)) +
        1 / 2 * N0 P k κ (U - HH.p0 U • Ua P h) ^ 2 ≤
        Qr P k (HH.p1 U) + wq m (wL P U) + κ * nk2 k (HH.x U)) ∧
      Qr P k (HH.p1 (Ua P h)) + wq m (wL P (Ua P h)) + κ * nk2 k (HH.x (Ua P h)) ≤
        -P.D k + σ * a ^ (-(1/2):ℝ) * (C0 + K * omR E σ a) := by
  obtain ⟨K1, hK1, h1⟩ := cf_res hc hC kb hkb hM0
  obtain ⟨K2, hK2, h2⟩ := cf_value hc hC kb hkb hM0
  refine ⟨K2 + 8 * K1 ^ 2, by positivity, fun P k E σ κ a h m hm hm0 hmσ => ?_⟩
  have hk := h.hk; have ha0 := h.a0; have ha1 := h.a1; have hσ0 : 0 < σ := one_pos.trans_le h.hσ
  have hE0 := h.E0
  have hv := abs_le.1 (h2 P k E σ κ a h m hm hmσ)
  have hQ : Qr P k (HH.p1 (Ua P h)) = -P.D k := by
    have := Qs_e P hk (P.e k)
    rw [Qs_self, (P.outer hk).e0, map_one, mul_one] at this
    exact_mod_cast this
  have hG : 0 < σ * a ^ (-(1/2):ℝ) := by positivity
  have hom : 0 ≤ omR E σ a := by unfold omR; positivity
  have hGo := mul_nonneg hG.le hom
  have hr2 := rhoR_sq hE0 h.hσ ha1 h.Ea
  have hrr : 0 ≤ rhoR E σ a := by unfold rhoR; positivity
  constructor
  · intro U
    have := form_lower_bound (Em P k m κ) (Em_symm P k hm κ) HH.p0 (N0 P k κ) N0_nonneg one_pos
      (fun u hu => by
        rw [Em_self P k hm, Complex.ofReal_re, N0_sq hk h.hκ.le, hu, zero_smul, sub_zero]
        have := wq_nonneg hm0 (wL P u); linarith)
      (h1 P k E σ κ a h m hm hmσ) N0_smul (Ua_p0 h) U
    rw [Em_self P k hm, Em_self P k hm, Complex.ofReal_re, Complex.ofReal_re, hQ] at this
    refine le_trans ?_ this
    gcongr
    have : 2 * (K1 * rhoR E σ a) ^ 2 / 1 ≤ 8 * K1 ^ 2 * (σ * a ^ (-(1/2):ℝ) * omR E σ a) := by
      rw [div_one, mul_pow]; nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg K1)]
    nlinarith [hv.1]
  · rw [hQ]
    have : 0 ≤ 8 * K1 ^ 2 * (σ * a ^ (-(1/2):ℝ) * omR E σ a) := by positivity
    nlinarith [hv.2]

end

end Tearing
