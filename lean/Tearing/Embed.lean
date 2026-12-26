import Tearing.Energy

/-! # No eigenvalues near the imaginary axis away from the origin (part of Lemma 3.3) -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C)

theorem F_norm_le (f : L2) : ‖mulL P.F f‖ ≤ C * ‖f‖ :=
  mulL_norm_le P.bddF P.C_pos.le (fun x hx => by
    rw [abs_of_nonneg (P.F_nonneg (le_of_lt hx))]; exact P.F_le x (le_of_lt hx)) f

theorem V_norm_le (f : L2) : ‖mulL P.V f‖ ≤ C * ‖f‖ :=
  mulL_norm_le P.bddV P.C_pos.le (fun x hx => P.V_le (le_of_lt hx)) f

theorem F1_norm_le (f : L2) : ‖mulL P.F1 f‖ ≤ C * ‖f‖ :=
  mulL_norm_le (.of_continuous P.F1_cont ⟨C, fun _ hx => P.F1_le (le_of_lt hx)⟩) P.C_pos.le
    (fun x hx => P.F1_le (le_of_lt hx)) f

theorem H1_norm_le (u : H1) : ‖u‖ ≤ ‖H1.toL2 u‖ + ‖H1.d u‖ := by
  have := H1.norm_sq u
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [norm_nonneg (H1.toL2 u), norm_nonneg (H1.d u)]

theorem bddF1 : BddM P.F1 := .of_continuous P.F1_cont ⟨C, fun _ hx => P.F1_le (le_of_lt hx)⟩

theorem C1F1 : C1b P.F1 (fun x => -(P.V x * P.F x)) where
  bm := bddF1 P
  bm' := .of_continuous (P.V_cont.mul P.F_cont).neg ⟨C * C, fun x hx => by
    rw [abs_neg, abs_mul, abs_of_nonneg (P.F_nonneg (le_of_lt hx))]
    exact mul_le_mul (P.V_le (le_of_lt hx)) (P.F_le x (le_of_lt hx)) (P.F_nonneg (le_of_lt hx)) P.C_pos.le⟩
  cont := P.F1_cont
  cont' := (P.V_cont.mul P.F_cont).neg
  der := P.hF1

/-- polarised ground-state identity: `Q(Fξ,Fζ) = ∫ F² (ξ' ζ̄' + k² ξ ζ̄)` -/
theorem Qs_FF (k : ℝ) (ξ ζ : H10) : Qs P k (mulH P.C1F ξ) (mulH P.C1F ζ) =
    ⟪mulL P.F (H1.d (ζ:H1)), mulL P.F (H1.d (ξ:H1))⟫ +
      (k:ℂ) ^ 2 * ⟪mulL P.F (H1.toL2 (ζ:H1)), mulL P.F (H1.toL2 (ξ:H1))⟫ := by
  have i1 := H1.ibp_inner (mulH (C1F1 P) (ξ:H1)) (mulH P.C1F (ζ:H1))
  have h0 : H1.f (mulH P.C1F (ζ:H1)) 0 = 0 := by rw [mulH_f _ _ le_rfl, P.F0]; simp
  rw [h0, map_zero, zero_mul, neg_zero, mulH_dL2, mulH_dL2, mulH_toL2, mulH_toL2] at i1
  unfold Qs ipk
  rw [mulH_dL2, mulH_dL2, mulH_toL2, mulH_toL2]
  simp only [inner_add_left, inner_add_right] at i1 ⊢
  have sF := @mulL_symm _ P.bddF
  have sF1 := @mulL_symm _ (bddF1 P)
  have e1 : ⟪mulL P.F (H1.toL2 (ζ:H1)), mulL (fun x => -(P.V x * P.F x)) (H1.toL2 (ξ:H1))⟫ =
      -⟪mulL P.F (H1.toL2 (ζ:H1)), mulL P.V (mulL P.F (H1.toL2 (ξ:H1)))⟫ := by
    rw [← inner_neg_right]; congr 1
    apply Lp.ext
    filter_upwards [mulL_ae (C1F1 P).bm' (H1.toL2 (ξ:H1)), Lp.coeFn_neg (mulL P.V (mulL P.F (H1.toL2 (ξ:H1)))),
      mulL_ae P.bddV (mulL P.F (H1.toL2 (ξ:H1))), mulL_ae P.bddF (H1.toL2 (ξ:H1))] with x a b d e
    rw [a, b, Pi.neg_apply, d, e]; push_cast; ring
  rw [e1] at i1
  have e2 : ⟪mulL P.F1 (H1.toL2 (ζ:H1)), mulL P.F1 (H1.toL2 (ξ:H1))⟫ +
      ⟪mulL P.F (H1.d (ζ:H1)), mulL P.F1 (H1.toL2 (ξ:H1))⟫ + ⟪mulL P.F1 (H1.toL2 (ζ:H1)), mulL P.F (H1.d (ξ:H1))⟫ -
      ⟪mulL P.F (H1.toL2 (ζ:H1)), mulL P.V (mulL P.F (H1.toL2 (ξ:H1)))⟫ = 0 := by
    have e3 : ⟪mulL P.F1 (H1.toL2 (ζ:H1)), mulL P.F (H1.d (ξ:H1))⟫ =
        ⟪mulL P.F (H1.toL2 (ζ:H1)), mulL P.F1 (H1.d (ξ:H1))⟫ := by
      rw [L2.inner_eq, L2.inner_eq]
      apply integral_congr_ae
      filter_upwards [mulL_ae P.bddF (H1.d (ξ:H1)), mulL_ae (bddF1 P) (H1.toL2 (ζ:H1)),
        mulL_ae (bddF1 P) (H1.d (ξ:H1)), mulL_ae P.bddF (H1.toL2 (ζ:H1))] with x a b d e
      rw [a, b, d, e]; simp; ring
    rw [e3]; linear_combination i1
  linear_combination e2

/-- the smooth sign of `r₀ + k²F²` -/
def bf (k r0 : ℝ) (x : ℝ) : ℝ := r0 + k ^ 2 * P.F x ^ 2
def bf' (k : ℝ) (x : ℝ) : ℝ := 2 * k ^ 2 * (P.F x * P.F1 x)
def hh (k r0 d : ℝ) (x : ℝ) : ℝ := bf P k r0 x / √(bf P k r0 x ^ 2 + d ^ 2)
def hh' (k r0 d : ℝ) (x : ℝ) : ℝ := bf' P k x * d ^ 2 / ((bf P k r0 x ^ 2 + d ^ 2) * √(bf P k r0 x ^ 2 + d ^ 2))

theorem bf_der (k r0 : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (bf P k r0) (bf' P k x) x := by
  have := (((P.hF x hx).pow 2).const_mul (k ^ 2)).const_add r0
  refine this.congr_deriv ?_
  unfold bf'; push_cast; ring

theorem hh_C1 (k r0 : ℝ) {d : ℝ} (hd : 0 < d) : C1b (hh P k r0 d) (hh' P k r0 d) := by
  have hC := P.C_pos
  have hp : ∀ x, 0 < bf P k r0 x ^ 2 + d ^ 2 := fun x => by positivity
  have hs : ∀ x, 0 < √(bf P k r0 x ^ 2 + d ^ 2) := fun x => Real.sqrt_pos.2 (hp x)
  have hds : ∀ x, d ≤ √(bf P k r0 x ^ 2 + d ^ 2) := fun x => by
    apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg (bf P k r0 x)]
  have hbc : Continuous (bf P k r0) := continuous_const.add (continuous_const.mul (P.F_cont.pow 2))
  have hbc' : Continuous (bf' P k) := continuous_const.mul (P.F_cont.mul P.F1_cont)
  have c1 : Continuous (hh P k r0 d) := hbc.div ((hbc.pow 2).add continuous_const).sqrt fun x => (hs x).ne'
  have c2 : Continuous (hh' P k r0 d) := (hbc'.mul continuous_const).div
    (((hbc.pow 2).add continuous_const).mul ((hbc.pow 2).add continuous_const).sqrt)
    fun x => (mul_pos (hp x) (hs x)).ne'
  refine ⟨.of_continuous c1 ⟨1, fun x _ => ?_⟩, .of_continuous c2 ⟨2 * k ^ 2 * (C * C) / d, fun x hx => ?_⟩, c1, c2, fun x hx => ?_⟩
  · unfold hh
    rw [abs_div, abs_of_pos (hs x), div_le_one (hs x)]
    apply Real.abs_le_sqrt; nlinarith [sq_nonneg d]
  · unfold hh'
    have h1 : |bf' P k x| ≤ 2 * k ^ 2 * (C * C) := by
      unfold bf'
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * k ^ 2), abs_mul, abs_of_nonneg (P.F_nonneg (le_of_lt hx))]
      have := P.F_le x (le_of_lt hx); have := P.F1_le (le_of_lt hx); have := P.F_nonneg (le_of_lt hx)
      gcongr
    rw [abs_div, abs_mul, abs_of_pos (mul_pos (hp x) (hs x)), abs_of_nonneg (sq_nonneg d),
      div_le_div_iff₀ (mul_pos (hp x) (hs x)) hd]
    have h2 : d ^ 2 * d ≤ (bf P k r0 x ^ 2 + d ^ 2) * √(bf P k r0 x ^ 2 + d ^ 2) :=
      mul_le_mul (by nlinarith [sq_nonneg (bf P k r0 x)]) (hds x) hd.le (hp x).le
    calc _ = |bf' P k x| * (d ^ 2 * d) := by ring
      _ ≤ _ := by gcongr
  · have h1 := bf_der P k r0 hx
    have h2 : HasDerivAt (fun x => √(bf P k r0 x ^ 2 + d ^ 2))
        (2 * bf P k r0 x * bf' P k x / (2 * √(bf P k r0 x ^ 2 + d ^ 2))) x := by
      have := (((h1.pow 2).add_const (d ^ 2)).sqrt (hp x).ne')
      refine this.congr_deriv ?_
      simp [Pi.pow_apply]
    refine (h1.div h2 (hs x).ne').congr_deriv ?_
    unfold hh'
    have h3 : √(bf P k r0 x ^ 2 + d ^ 2) ^ 2 = bf P k r0 x ^ 2 + d ^ 2 := Real.sq_sqrt (hp x).le
    set s := √(bf P k r0 x ^ 2 + d ^ 2)
    have hs0 : 0 < s := hs x
    rw [← h3]
    field_simp
    rw [h3]; ring

theorem arct_int (hP : P.Mono) (k r0 : ℝ) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun x => bf' P k x * (d / (bf P k r0 x ^ 2 + d ^ 2))) (Ioi 0) ∧
      ∫ x in Ioi (0:ℝ), bf' P k x * (d / (bf P k r0 x ^ 2 + d ^ 2)) ≤ Real.pi := by
  have hbc : Continuous (bf P k r0) := continuous_const.add (continuous_const.mul (P.F_cont.pow 2))
  have hder : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => Real.arctan (bf P k r0 x / d))
      (bf' P k x * (d / (bf P k r0 x ^ 2 + d ^ 2))) x := by
    intro x hx
    refine ((bf_der P k r0 hx).div_const d).arctan.congr_deriv ?_
    have : 0 < bf P k r0 x ^ 2 + d ^ 2 := by positivity
    have : 0 < 1 + (bf P k r0 x / d) ^ 2 := by positivity
    field_simp
    try ring
  have hnn : ∀ x ∈ Ioi (0:ℝ), 0 ≤ bf' P k x * (d / (bf P k r0 x ^ 2 + d ^ 2)) := fun x hx => by
    have := hP.F1_pos x (le_of_lt hx); have := P.F_nonneg (le_of_lt hx); unfold bf'; positivity
  have hlim : Tendsto (fun x => Real.arctan (bf P k r0 x / d)) atTop
      (𝓝 (Real.arctan ((r0 + k ^ 2 * P.B ^ 2) / d))) := by
    refine (Real.continuous_arctan.tendsto _).comp (Tendsto.div_const ?_ d)
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul (P.F_tendsto.pow 2))
  have hct : ContinuousWithinAt (fun x => Real.arctan (bf P k r0 x / d)) (Ici 0) 0 :=
    (Real.continuous_arctan.comp (hbc.div_const d)).continuousWithinAt
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hct hder hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hct hder hnn hlim]
  have h1 := Real.arctan_lt_pi_div_two ((r0 + k ^ 2 * P.B ^ 2) / d)
  have h2 := Real.neg_pi_div_two_lt_arctan (bf P k r0 0 / d)
  linarith

end

end Tearing
