import Tearing.Embed2
import Tearing.Lev

/-! # No eigenvalues near the imaginary axis: conclusion -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem Qs_le (P : Prof c C) {k K0 : ℝ} (hk2 : k ^ 2 ≤ K0) (u v : H1) :
    ‖Qs P k u v‖ ≤ (1 + K0 + C) * ((‖H1.toL2 u‖ + ‖H1.d u‖) * (‖H1.toL2 v‖ + ‖H1.d v‖)) := by
  have hC := P.C_pos
  have hK0 : 0 ≤ K0 := (sq_nonneg k).trans hk2
  unfold Qs ipk
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (H1.d v) (H1.d u)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (H1.toL2 v) (H1.toL2 u)
  have h3 : ‖⟪H1.toL2 v, mulL P.V (H1.toL2 u)⟫‖ ≤ ‖H1.toL2 v‖ * (C * ‖H1.toL2 u‖) :=
    (norm_inner_le_norm _ _).trans (by gcongr; exact V_norm_le P _)
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) h3).trans ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set a := ‖H1.toL2 u‖; set b := ‖H1.d u‖; set a' := ‖H1.toL2 v‖; set b' := ‖H1.d v‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have ha' : 0 ≤ a' := norm_nonneg _
  have hb' : 0 ≤ b' := norm_nonneg _
  have q1 := mul_nonneg ha hb'
  have q2 := mul_nonneg hb ha'
  have q3 := mul_nonneg ha ha'
  have q4 := mul_nonneg hb hb'
  calc _ ≤ b' * b + K0 * (a' * a) + a' * (C * a) := by gcongr
    _ ≤ _ := by
      have : (1 + K0 + C) * ((a + b) * (a' + b')) = b' * b + K0 * (a' * a) + a' * (C * a) +
        ((1 + K0 + C) * (a * b' + b * a') + (1) * (a * a') + (K0 + C) * (b * b')) := by ring
      rw [this]
      have : 0 ≤ (1 + K0 + C) * (a * b' + b * a') + (1) * (a * a') + (K0 + C) * (b * b') := by positivity
      linarith

set_option maxHeartbeats 1000000 in
/-- the weighted identity: `∫ 𝔟h(|ξ'|² + k²|ξ|²)` is small -/
theorem embed_I (P : Prof c C) {k η A d N e K0 J : ℝ} {z : ℂ} {U : HH} {ξ1 w1 : H1} (hk : 0 < k)
    (hk2 : k ^ 2 ≤ K0) (hd : 0 < d) (hN : 0 ≤ N) (h : APB P U ξ1 w1 N e)
    (hU : ∀ W, ⟪W, PcOp P k η z U⟫ = 0) (hIm : |(z ^ 2).im| ≤ A)
    (hJ : ∫ x in Ioi (0:ℝ), |bf' P k x| * (d ^ 2 / (bf P k (z ^ 2).re x ^ 2 + d ^ 2)) ≤ J) :
    wq (fun x => bf P k (z ^ 2).re x * hh P k (z ^ 2).re d x) (H1.d (HH.x U)) +
      k ^ 2 * wq (fun x => bf P k (z ^ 2).re x * hh P k (z ^ 2).re d x) (H1.toL2 (HH.x U)) ≤
    (1 + A / d) * J * N ^ 2 * ‖Vψ P U‖ ^ 2 +
      K0 * ((1 + K0 + C) * ((‖wL P U‖ + ‖H1.d (wH P U)‖) *
        ((3 * C + C * (2 * K0 * (C * C) / d)) * (N * ‖Vψ P U‖)))) := by
  have hC := P.C_pos
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hK0 : 0 ≤ K0 := (sq_nonneg k).trans hk2
  have hA : 0 ≤ A := (abs_nonneg _).trans hIm
  set r0 := (z ^ 2).re with hr0
  set I := (z ^ 2).im with hI
  set S := ‖Vψ P U‖ with hS
  have hS0 : 0 ≤ S := norm_nonneg _
  have hC1 := hh_C1 P k r0 hd
  set m := hh P k r0 d with hm
  set m' := hh' P k r0 d with hm'
  set ξ := HH.p2 U with hξ
  have hxU : HH.x U = (ξ : H1) := rfl
  have hζ0 : mulH hC1 (ξ:H1) ∈ H10 := by
    rw [mem_H10, mulH_f _ _ le_rfl, show H1.f (ξ:H1) 0 = 0 from ξ.2, mul_zero]
  set ζ : H10 := ⟨mulH hC1 (ξ:H1), hζ0⟩ with hζ
  have hζc : (ζ:H1) = mulH hC1 (ξ:H1) := rfl
  -- the tested equation
  have eq1 : Qs P k (wH P U) (mulH P.C1F (ζ:H1)) + Qs P k (mulH P.C1F (ξ:H1)) (mulH P.C1F (ζ:H1)) +
      z ^ 2 / k ^ 2 * ipk k (ξ:H1) (ζ:H1) = 0 := by
    have := hU (HH.mk (mulH P.C1F (ζ:H1)) ζ)
    rw [inner_PcOp] at this
    simp only [Pc, HH.p1_mk, HH.x_mk] at this
    have e0 : wv P (mulH P.C1F (ζ:H1)) (ζ:H1) = 0 := by rw [wv, mulH_toL2, sub_self]
    have e1 : HH.p1 U = wH P U + mulH P.C1F (ξ:H1) := by rw [wH, hxU]; abel
    rw [e0, inner_zero_left, add_zero, e1, Qs_add_left] at this
    exact this
  rw [Qs_FF, ipk] at eq1
  -- bounded weights
  have hbdF2 : BddM (fun x => bf P k r0 x) := by
    refine .of_continuous (continuous_const.add (continuous_const.mul (P.F_cont.pow 2))) ⟨|r0| + k ^ 2 * C ^ 2, fun x hx => ?_⟩
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ k ^ 2 * P.F x ^ 2)]
    have := P.F_le x (le_of_lt hx); have := P.F_nonneg (le_of_lt hx); gcongr
  have hbdm : BddM (fun x => bf P k r0 x * m x) := by
    obtain ⟨M1, h1⟩ := hbdF2.bdd
    refine .of_continuous ((continuous_const.add (continuous_const.mul (P.F_cont.pow 2))).mul hC1.cont) ⟨M1 * 1, fun x hx => ?_⟩
    rw [abs_mul]
    have h2 : |m x| ≤ 1 := by
      rw [hm]; unfold hh
      have hp : 0 < bf P k r0 x ^ 2 + d ^ 2 := by positivity
      rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hp), div_le_one (Real.sqrt_pos.2 hp)]
      apply Real.abs_le_sqrt; nlinarith [sq_nonneg d]
    have := h1 x hx
    exact mul_le_mul this h2 (abs_nonneg _) ((abs_nonneg _).trans this)
  -- pointwise algebra: `k²F² + z² = 𝔟 + iI`
  have key : ∀ (f g : L2), (k:ℂ) ^ 2 * ⟪mulL P.F f, mulL P.F g⟫ + z ^ 2 * ⟪f, g⟫ =
      ⟪f, mulL (bf P k r0) g⟫ + Complex.I * I * ⟪f, g⟫ := by
    intro f g
    have hz : z ^ 2 = r0 + Complex.I * I := by
      rw [hr0, hI]; apply Complex.ext <;> simp
    have : (k:ℂ) ^ 2 * ⟪mulL P.F f, mulL P.F g⟫ + (r0:ℂ) * ⟪f, g⟫ = ⟪f, mulL (bf P k r0) g⟫ := by
      rw [mulL_symm P.bddF, ← inner_smul_right, ← inner_smul_right, ← inner_add_right]
      congr 1
      apply Lp.ext
      filter_upwards [Lp.coeFn_add ((k:ℂ) ^ 2 • mulL P.F (mulL P.F g)) ((r0:ℂ) • g),
        Lp.coeFn_smul ((k:ℂ) ^ 2) (mulL P.F (mulL P.F g)), Lp.coeFn_smul (r0:ℂ) g, mulL_ae P.bddF (mulL P.F g),
        mulL_ae P.bddF g, mulL_ae hbdF2 g] with x a b d e f g
      rw [a, Pi.add_apply, b, d, Pi.smul_apply, Pi.smul_apply, e, f, g, smul_eq_mul, smul_eq_mul]
      unfold bf; push_cast; ring
    rw [← this, hz]; ring
  have eq2 : (k:ℂ) ^ 2 * Qs P k (wH P U) (mulH P.C1F (ζ:H1)) +
      (⟪H1.d (ζ:H1), mulL (bf P k r0) (H1.d (ξ:H1))⟫ + Complex.I * I * ⟪H1.d (ζ:H1), H1.d (ξ:H1)⟫) +
      (k:ℂ) ^ 2 * (⟪H1.toL2 (ζ:H1), mulL (bf P k r0) (H1.toL2 (ξ:H1))⟫ + Complex.I * I * ⟪H1.toL2 (ζ:H1), H1.toL2 (ξ:H1)⟫) = 0 := by
    rw [← key, ← key]
    have := congrArg (fun t => (k:ℂ) ^ 2 * t) eq1
    simp only [mul_zero] at this
    rw [← this]; field_simp; ring
  have hmsymm : ∀ (f g : L2), ⟪mulL m f, mulL (bf P k r0) g⟫ = ⟪f, mulL (fun x => bf P k r0 x * m x) g⟫ := by
    intro f g
    rw [mulL_symm hC1.bm]; congr 1
    apply Lp.ext
    filter_upwards [mulL_ae hC1.bm (mulL (bf P k r0) g), mulL_ae hbdF2 g, mulL_ae hbdm g] with x a b d
    rw [a, b, d]; push_cast; ring
  rw [hζc, mulH_dL2, mulH_toL2, inner_add_left, inner_add_left, hmsymm, hmsymm, mulL_symm hC1.bm, mulL_symm hC1.bm,
    inner_mulL_self hbdm, inner_mulL_self hbdm, inner_mulL_self hC1.bm, inner_mulL_self hC1.bm] at eq2
  -- the commutator term
  set T : ℂ := ⟪mulL m' (H1.toL2 (ξ:H1)), mulL (bf P k r0) (H1.d (ξ:H1))⟫ +
    Complex.I * I * ⟪mulL m' (H1.toL2 (ξ:H1)), H1.d (ξ:H1)⟫ with hT
  have eq3 : ((wq (fun x => bf P k r0 x * m x) (H1.d (ξ:H1)) + k ^ 2 * wq (fun x => bf P k r0 x * m x) (H1.toL2 (ξ:H1)) : ℝ) : ℂ) +
      Complex.I * ((I * (wq m (H1.d (ξ:H1)) + k ^ 2 * wq m (H1.toL2 (ξ:H1))) : ℝ) : ℂ) =
      -T - (k:ℂ) ^ 2 * Qs P k (wH P U) (mulH P.C1F (ζ:H1)) := by
    rw [hT, hζc]; push_cast; linear_combination eq2
  have eq4 := congrArg Complex.re eq3
  rw [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero] at eq4
  rw [hxU, eq4]
  refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
  · rw [norm_neg]
    have i1 : IntegrableOn (fun x => |bf' P k x| * (d ^ 2 / (bf P k r0 x ^ 2 + d ^ 2))) (Ioi 0) := by
      refine ((FF1_int P).const_mul (2 * k ^ 2)).mono' ?_ ?_
      · have c1 : Continuous (bf' P k) := continuous_const.mul (P.F_cont.mul P.F1_cont)
        have c2 : Continuous (bf P k r0) := continuous_const.add (continuous_const.mul (P.F_cont.pow 2))
        exact (c1.abs.mul (continuous_const.div ((c2.pow 2).add continuous_const) fun x =>
          (by positivity : (0:ℝ) < bf P k r0 x ^ 2 + d ^ 2).ne')).aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_of_nonneg (by positivity)]
        have e1 : |bf' P k x| = 2 * k ^ 2 * |P.F x * P.F1 x| := by unfold bf'; rw [abs_mul, abs_of_nonneg (by positivity)]
        rw [← e1]
        exact mul_le_of_le_one_right (abs_nonneg _) (by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (bf P k r0 x)])
    have e5 : T = ∫ x in Ioi (0:ℝ), ((bf P k r0 x : ℂ) + Complex.I * I) * H1.d (ξ:H1) x * conj ((m' x : ℂ) * H1.toL2 (ξ:H1) x) := by
      rw [hT, L2.inner_eq, L2.inner_eq, ← integral_const_mul, ← integral_add]
      · apply integral_congr_ae
        filter_upwards [mulL_ae hbdF2 (H1.d (ξ:H1)), mulL_ae hC1.bm' (H1.toL2 (ξ:H1))] with x a b
        rw [a, b]; ring
      · exact (L2.integrable_inner (𝕜 := ℂ) (mulL m' (H1.toL2 (ξ:H1))) (mulL (bf P k r0) (H1.d (ξ:H1)))).congr
          (Eventually.of_forall fun x => by simp [RCLike.inner_apply])
      · exact ((L2.integrable_inner (𝕜 := ℂ) (mulL m' (H1.toL2 (ξ:H1))) (H1.d (ξ:H1))).congr
          (Eventually.of_forall fun x => by simp [RCLike.inner_apply])).const_mul _
    rw [e5]
    have iG := i1.const_mul ((1 + A / d) * (N * S) ^ 2)
    refine (norm_integral_le_of_norm_le iG ?_).trans ?_
    · filter_upwards [H1.ae_eq (ξ:H1), H1.ae_eq ξ1, ae_μp_pos] with x a b hx
      rw [← hxU, ← h.hξ1, b, hxU, a, norm_mul, norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real]
      have q1 := h.ξs x; have q2 := h.ξ1s x
      rw [hxU] at q1
      have hp : 0 < bf P k r0 x ^ 2 + d ^ 2 := by positivity
      have hs := Real.sqrt_pos.2 hp
      have hds : d ≤ √(bf P k r0 x ^ 2 + d ^ 2) := by
        apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg (bf P k r0 x)]
      have hbs : |bf P k r0 x| ≤ √(bf P k r0 x ^ 2 + d ^ 2) := by
        apply Real.abs_le_sqrt; nlinarith [sq_nonneg d]
      have q3 : ‖(bf P k r0 x : ℂ) + Complex.I * I‖ ≤ |bf P k r0 x| + A := by
        refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs]) ?_)
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact hIm
      have q4 : (|bf P k r0 x| + A) * ‖m' x‖ ≤ (1 + A / d) * (|bf' P k x| * (d ^ 2 / (bf P k r0 x ^ 2 + d ^ 2))) := by
        rw [hm']; unfold hh'
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg d), abs_of_pos (mul_pos hp hs)]
        set s := √(bf P k r0 x ^ 2 + d ^ 2)
        set q := bf P k r0 x ^ 2 + d ^ 2
        have : (|bf P k r0 x| + A) ≤ (1 + A / d) * s := by
          have : A ≤ A / d * s := by rw [div_mul_eq_mul_div, le_div_iff₀ hd]; gcongr
          linarith
        calc _ = (|bf P k r0 x| + A) * (|bf' P k x| * d ^ 2 / (q * s)) := rfl
          _ ≤ ((1 + A / d) * s) * (|bf' P k x| * d ^ 2 / (q * s)) := by gcongr
          _ = _ := by field_simp
      calc _ ≤ (|bf P k r0 x| + A) * (N * S) * (‖m' x‖ * (N * S)) := by gcongr
        _ = ((|bf P k r0 x| + A) * ‖m' x‖) * (N * S) ^ 2 := by ring
        _ ≤ ((1 + A / d) * (|bf' P k x| * (d ^ 2 / (bf P k r0 x ^ 2 + d ^ 2)))) * (N * S) ^ 2 := by gcongr
        _ = _ := by ring
    · rw [integral_const_mul]
      calc _ ≤ (1 + A / d) * (N * S) ^ 2 * J := by gcongr
        _ = _ := by ring
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
    have q1 := h.ξ_le; have q2 := h.dξ_le
    rw [hxU] at q1 q2
    have m1 : ∀ f : L2, ‖mulL m f‖ ≤ 1 * ‖f‖ := mulL_norm_le hC1.bm zero_le_one fun x hx => by
      rw [hm]; unfold hh
      have hp : 0 < bf P k r0 x ^ 2 + d ^ 2 := by positivity
      rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hp), div_le_one (Real.sqrt_pos.2 hp)]
      apply Real.abs_le_sqrt; nlinarith [sq_nonneg d]
    have m2 : ∀ f : L2, ‖mulL m' f‖ ≤ (2 * K0 * (C * C) / d) * ‖f‖ := mulL_norm_le hC1.bm' (by positivity) fun x hx => by
      rw [hm']; unfold hh'
      have hp : 0 < bf P k r0 x ^ 2 + d ^ 2 := by positivity
      have hs := Real.sqrt_pos.2 hp
      have hds : d ≤ √(bf P k r0 x ^ 2 + d ^ 2) := by
        apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg (bf P k r0 x)]
      have h1 : |bf' P k x| ≤ 2 * K0 * (C * C) := by
        unfold bf'
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * k ^ 2), abs_mul, abs_of_nonneg (P.F_nonneg (le_of_lt hx))]
        have := P.F_le x (le_of_lt hx); have := P.F1_le (le_of_lt hx); have := P.F_nonneg (le_of_lt hx)
        gcongr
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hp hs), abs_of_nonneg (sq_nonneg d), div_le_div_iff₀ (mul_pos hp hs) hd]
      have h2 : d ^ 2 * d ≤ (bf P k r0 x ^ 2 + d ^ 2) * √(bf P k r0 x ^ 2 + d ^ 2) :=
        mul_le_mul (by nlinarith [sq_nonneg (bf P k r0 x)]) hds hd.le hp.le
      calc _ = |bf' P k x| * (d ^ 2 * d) := by ring
        _ ≤ _ := by gcongr
    have hζn : ‖H1.toL2 (ζ:H1)‖ ≤ N * S := by
      rw [hζc, mulH_toL2]; refine (m1 _).trans ?_; rw [one_mul]; exact q1
    have hdζ : ‖H1.d (ζ:H1)‖ ≤ (2 * K0 * (C * C) / d + 1) * (N * S) := by
      rw [hζc, mulH_dL2]
      refine (norm_add_le _ _).trans ((add_le_add ((m2 _).trans (mul_le_mul_of_nonneg_left q1 (by positivity)))
        ((m1 _).trans (mul_le_mul_of_nonneg_left q2 zero_le_one))).trans (le_of_eq (by ring)))
    have hF1' : ‖H1.toL2 (mulH P.C1F (ζ:H1))‖ ≤ C * (N * S) := by
      rw [mulH_toL2]; exact (F_norm_le P _).trans (mul_le_mul_of_nonneg_left hζn hC.le)
    have hF2' : ‖H1.d (mulH P.C1F (ζ:H1))‖ ≤ C * (N * S) + C * ((2 * K0 * (C * C) / d + 1) * (N * S)) := by
      rw [mulH_dL2]
      exact (norm_add_le _ _).trans (add_le_add ((F1_norm_le P _).trans (mul_le_mul_of_nonneg_left hζn hC.le))
        ((F_norm_le P _).trans (mul_le_mul_of_nonneg_left hdζ hC.le)))
    have := Qs_le P hk2 (wH P U) (mulH P.C1F (ζ:H1))
    rw [wH_toL2] at this
    refine mul_le_mul hk2 (this.trans ?_) (norm_nonneg _) hK0
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((add_le_add hF1' hF2').trans (le_of_eq (by ring)))
      (by positivity)) (by positivity)

end

end Tearing
