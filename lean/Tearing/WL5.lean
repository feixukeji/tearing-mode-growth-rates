import Tearing.WL4

/-! # Criteria for the spectrum on the whole line: constant resistivity; attainment -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- `V ψ` on one side -/
def Vs (P : Prof c C) (U : HS) : L2 := mulL P.V (H1.toL2 (HS.p U))

theorem Vs_le (P : Prof c C) (U : HS) : ‖Vs P U‖ ≤ C * ‖H1.toL2 (HS.p U)‖ :=
  mulL_norm_le P.bddV P.C_pos.le (fun _ hx => P.V_le hx.le) _

/-- `P^c_s = E_s + ⟨w_*, V ψ⟩` for real `s` -/
theorem PcS_split (P : Prof c C) (k η s : ℝ) (U W : HS) : ⟪W, PcS P k η s U⟫ =
    ⟪W, EmS P k (fun _ => s / η) (s ^ 2 / k ^ 2) U⟫ + ⟪wS P W, Vs P U⟫ := by
  rw [inner_PcS, inner_EmS, mulL_const, Pc, ← wS_apply, ← wS_apply, inner_add_right, Vs]
  push_cast; ring

variable (P1 P2 : Prof c C)

theorem PcL_split (k η s : ℝ) (U W : HR) : ⟪W, PcL P1 P2 k η s U⟫ =
    ⟪W, EmL P1 P2 k (fun _ => s / η) (fun _ => s / η) (s ^ 2 / k ^ 2) U⟫ +
      (⟪wS P1 (HR.P W), Vs P1 (HR.P U)⟫ + ⟪wS P2 (HR.M W), Vs P2 (HR.M U)⟫) := by
  rw [PcL, inner_sumR, PcS_split, PcS_split, inner_EmL]; ring

/-- `Q`, `‖w‖²`, `‖ξ‖_k²`, `‖Vψ‖²` summed over the two sides -/
def QtL (k : ℝ) (U : HR) : ℝ := Qr P1 k (HS.p (HR.P U)) + Qr P2 k (HS.p (HR.M U))
def WtL (U : HR) : ℝ := ‖wS P1 (HR.P U)‖ ^ 2 + ‖wS P2 (HR.M U)‖ ^ 2
def NtL (k : ℝ) (U : HR) : ℝ := nk2 k (HS.x (HR.P U)) + nk2 k (HS.x (HR.M U))
def VtL (U : HR) : ℝ := ‖Vs P1 (HR.P U)‖ ^ 2 + ‖Vs P2 (HR.M U)‖ ^ 2

theorem ELv_const (k σ κ : ℝ) (U : HR) : ELv P1 P2 k (fun _ => σ) (fun _ => σ) κ U = QtL P1 P2 k U + σ * WtL P1 P2 U + κ * NtL k U := by
  unfold ELv ESv QtL WtL NtL; rw [wq_const, wq_const]; ring

variable {P1 P2}

/-- the pairing `⟨w, Vψ⟩` -/
theorem wV_le (U W : HR) : ‖⟪wS P1 (HR.P W), Vs P1 (HR.P U)⟫ + ⟪wS P2 (HR.M W), Vs P2 (HR.M U)⟫‖ ≤ √(WtL P1 P2 W) * √(VtL P1 P2 U) := by
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_)
  rw [← Real.sqrt_mul (by unfold WtL; positivity)]
  apply Real.le_sqrt_of_sq_le
  unfold WtL VtL
  nlinarith [sq_nonneg (‖wS P1 (HR.P W)‖ * ‖Vs P2 (HR.M U)‖ - ‖wS P2 (HR.M W)‖ * ‖Vs P1 (HR.P U)‖)]

/-- energy identity on the line -/
theorem energyL {k η : ℝ} {z : ℂ} {U : HR} (h : ⟪U, PcL P1 P2 k η z U⟫ = 0) :
    z.re * (QtL P1 P2 k U + ‖z‖ ^ 2 / k ^ 2 * NtL k U) + ‖z‖ ^ 2 / η * WtL P1 P2 U +
      (conj z * (⟪wS P1 (HR.P U), Vs P1 (HR.P U)⟫ + ⟪wS P2 (HR.M U), Vs P2 (HR.M U)⟫)).re = 0 := by
  set X := ⟪wS P1 (HR.P U), Vs P1 (HR.P U)⟫ + ⟪wS P2 (HR.M U), Vs P2 (HR.M U)⟫ with hX
  have e1 : (QtL P1 P2 k U : ℂ) + z / η * WtL P1 P2 U + X + z ^ 2 / k ^ 2 * NtL k U = 0 := by
    rw [← h, PcL, inner_sumR, inner_PcS, inner_PcS, hX]
    unfold Pc QtL WtL NtL Vs
    simp only [← wS_apply, Qs_self, ipk_self, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast; simp only [RCLike.ofReal_eq_complex_ofReal]; ring
  have hz : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e3 : conj z * X + ((‖z‖ ^ 2 / η * WtL P1 P2 U : ℝ) : ℂ) + conj z * (QtL P1 P2 k U : ℝ) + z * ((‖z‖ ^ 2 / k ^ 2 * NtL k U : ℝ) : ℂ) = 0 := by
    have hz' : conj z * z = (‖z‖ : ℂ) ^ 2 := by rw [hz]; push_cast; rfl
    push_cast
    linear_combination conj z * e1 + (-WtL P1 P2 U / η - z * NtL k U / k ^ 2 : ℂ) * hz'
  have e4 := congrArg Complex.re e3
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal, Complex.conj_re, Complex.zero_re] at e4
  linarith

theorem energyL2 {k η : ℝ} (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) {U : HR} (h : ⟪U, PcL P1 P2 k η z U⟫ = 0) {θ : ℝ} (hθ : 0 < θ) :
    QtL P1 P2 k U + ‖z‖ ^ 2 / k ^ 2 * NtL k U + (1 - θ) * (‖z‖ ^ 2 / (z.re * η)) * WtL P1 P2 U ≤
      η / (4 * θ * z.re) * VtL P1 P2 U := by
  have h1 := energyL h
  have hW : 0 ≤ WtL P1 P2 U := by unfold WtL; positivity
  have hV : 0 ≤ VtL P1 P2 U := by unfold VtL; positivity
  set w := √(WtL P1 P2 U) with hw
  set v := √(VtL P1 P2 U) with hv
  have hw2 : w ^ 2 = WtL P1 P2 U := Real.sq_sqrt hW
  have hv2 : v ^ 2 = VtL P1 P2 U := Real.sq_sqrt hV
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have h2 : -(‖z‖ * (w * v)) ≤ (conj z * (⟪wS P1 (HR.P U), Vs P1 (HR.P U)⟫ + ⟪wS P2 (HR.M U), Vs P2 (HR.M U)⟫)).re := by
    have : ‖conj z * (⟪wS P1 (HR.P U), Vs P1 (HR.P U)⟫ + ⟪wS P2 (HR.M U), Vs P2 (HR.M U)⟫)‖ ≤ ‖z‖ * (w * v) := by
      rw [norm_mul, RCLike.norm_conj]; gcongr; exact wV_le U U
    linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans this)]
  have h3 : ‖z‖ * (w * v) ≤ θ * (‖z‖ ^ 2 / η * w ^ 2) + η / (4 * θ) * v ^ 2 := by
    have : 0 ≤ (2 * θ * ‖z‖ * w - η * v) ^ 2 / (4 * θ * η) := by positivity
    have e : (2 * θ * ‖z‖ * w - η * v) ^ 2 / (4 * θ * η) =
      θ * (‖z‖ ^ 2 / η * w ^ 2) + η / (4 * θ) * v ^ 2 - ‖z‖ * (w * v) := by
      field_simp; ring
    linarith
  rw [hw2, hv2] at h3
  have h4 : z.re * (QtL P1 P2 k U + ‖z‖ ^ 2 / k ^ 2 * NtL k U + (1 - θ) * (‖z‖ ^ 2 / (z.re * η)) * WtL P1 P2 U) ≤
      z.re * (η / (4 * θ * z.re) * VtL P1 P2 U) := by
    calc _ = z.re * (QtL P1 P2 k U + ‖z‖ ^ 2 / k ^ 2 * NtL k U) + (1 - θ) * (‖z‖ ^ 2 / η * WtL P1 P2 U) := by field_simp
      _ ≤ η / (4 * θ) * VtL P1 P2 U := by linarith
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left h4 hz

theorem zV_low {η : ℝ} (hη : 0 < η) (z : ℂ) (U : HR) : -(‖z‖ ^ 2 / (2 * η) * WtL P1 P2 U + η / 2 * VtL P1 P2 U) ≤
    (conj z * (⟪wS P1 (HR.P U), Vs P1 (HR.P U)⟫ + ⟪wS P2 (HR.M U), Vs P2 (HR.M U)⟫)).re := by
  have hW : 0 ≤ WtL P1 P2 U := by unfold WtL; positivity
  have hV : 0 ≤ VtL P1 P2 U := by unfold VtL; positivity
  have c1 : ‖conj z * (⟪wS P1 (HR.P U), Vs P1 (HR.P U)⟫ + ⟪wS P2 (HR.M U), Vs P2 (HR.M U)⟫)‖ ≤ ‖z‖ * (√(WtL P1 P2 U) * √(VtL P1 P2 U)) := by
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul_of_nonneg_left (wV_le U U) (norm_nonneg _)
  have h0 : 0 ≤ (‖z‖ * √(WtL P1 P2 U) - η * √(VtL P1 P2 U)) ^ 2 / (2 * η) := by positivity
  have e : (‖z‖ * √(WtL P1 P2 U) - η * √(VtL P1 P2 U)) ^ 2 / (2 * η) =
      ‖z‖ ^ 2 / (2 * η) * √(WtL P1 P2 U) ^ 2 + η / 2 * √(VtL P1 P2 U) ^ 2 - ‖z‖ * (√(WtL P1 P2 U) * √(VtL P1 P2 U)) := by field_simp; ring
  rw [Real.sq_sqrt hW, Real.sq_sqrt hV] at e
  linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans c1)]

theorem F_mul_le (P : Prof c C) (f : L2) : ‖mulL P.F f‖ ≤ C * ‖f‖ := mulL_norm_le P.bddF P.C_pos.le (fun x hx => by
  have hx0 : 0 ≤ x := le_of_lt hx
  rw [abs_of_nonneg (P.F_nonneg hx0)]; exact P.F_le x hx0) _

theorem psi_split (P : Prof c C) (W : HS) : ‖H1.toL2 (HS.p W)‖ ^ 2 ≤ 2 * ‖wS P W‖ ^ 2 + 2 * C ^ 2 * ‖H1.toL2 (HS.x W)‖ ^ 2 := by
  have hC := P.C_pos
  have e : H1.toL2 (HS.p W) = wS P W + mulL P.F (H1.toL2 (HS.x W)) := by
    have : wS P W = H1.toL2 (HS.p W) - mulL P.F (H1.toL2 (HS.x W)) := rfl
    rw [this, sub_add_cancel]
  have e2 := F_mul_le P (H1.toL2 (HS.x W))
  have e3 : ‖H1.toL2 (HS.p W)‖ ≤ ‖wS P W‖ + C * ‖H1.toL2 (HS.x W)‖ := by
    rw [e]; exact (norm_add_le _ _).trans (by linarith)
  have e4 := pow_le_pow_left₀ (norm_nonneg _) e3 2
  nlinarith [sq_nonneg (‖wS P W‖ - C * ‖H1.toL2 (HS.x W)‖)]

/-- the arithmetic of `boundC` -/
theorem bc_arith {η C a t R X W N Q Y Z : ℝ} (hη : 0 < η) (hC : 0 < C) (ha : 0 < a) (hz : a ≤ t) (hzR : t ≤ R)
    (hX0 : 0 ≤ X) (hW : 0 ≤ W) (hN0 : 0 ≤ N) (hcon : 1 + 8 * η * C + 4 * C ^ 3 + 2 * η * C ^ 4 / a + 4 * η ^ 2 * C ^ 2 < R)
    (h1 : t * (Q + Y) + R ^ 2 / η * W + Z = 0) (b1 : -(C * N) ≤ Q) (b4 : N ≤ 2 * W + 2 * C ^ 2 * X)
    (b5 : -(R ^ 2 / (2 * η) * W + η / 2 * (C ^ 2 * N)) ≤ Z) (b6 : R ^ 2 * X ≤ Y) : X = 0 ∧ N = 0 := by
  have hz0 : 0 < t := ha.trans_le hz
  have q1 : 0 < 2 * η * C ^ 4 / a := by positivity
  have hR1 : 1 ≤ R := by nlinarith [mul_pos hη hC, pow_pos hC 3, sq_nonneg (η * C)]
  set K := t * C + η * C ^ 2 / 2 with hK
  have hK0 : 0 < K := by positivity
  have main : t * R ^ 2 * X + R ^ 2 / (2 * η) * W ≤ K * N := by
    have c1 := mul_le_mul_of_nonneg_left (add_le_add b1 b6) hz0.le
    have e : R ^ 2 / η * W = R ^ 2 / (2 * η) * W + R ^ 2 / (2 * η) * W := by field_simp; ring
    rw [e] at h1
    rw [hK]; nlinarith
  have main2 : t * R ^ 2 * X + R ^ 2 / (2 * η) * W ≤ 2 * K * W + 2 * C ^ 2 * K * X := by
    have := mul_le_mul_of_nonneg_left b4 hK0.le; linarith
  have g1 : 2 * K < R ^ 2 / (2 * η) := by
    rw [lt_div_iff₀ (by positivity)]
    have : 2 * K * (2 * η) ≤ R * (4 * η * C) + 2 * η ^ 2 * C ^ 2 := by
      rw [hK]
      calc _ = t * (4 * η * C) + 2 * η ^ 2 * C ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h5 : 4 * η * C + 2 * η ^ 2 * C ^ 2 < R := by nlinarith [mul_pos hη hC, pow_pos hC 3, sq_nonneg (η * C)]
    have h6 : 2 * η ^ 2 * C ^ 2 ≤ R * (2 * η ^ 2 * C ^ 2) := le_mul_of_one_le_left (by positivity) hR1
    nlinarith
  have g2 : 2 * C ^ 2 * K < t * R ^ 2 := by
    have h5 : 2 * C ^ 3 + η * C ^ 4 / a < R := by
      have : 2 * η * C ^ 4 / a = η * C ^ 4 / a + η * C ^ 4 / a := by ring
      have : 0 < η * C ^ 4 / a := by positivity
      nlinarith [mul_pos hη hC, pow_pos hC 3, sq_nonneg (η * C)]
    have h6 : 2 * C ^ 2 * K ≤ t * (2 * C ^ 3 + η * C ^ 4 / a) := by
      have : η * C ^ 4 ≤ t * (η * C ^ 4 / a) := by
        calc η * C ^ 4 = a * (η * C ^ 4 / a) := by field_simp
          _ ≤ _ := by gcongr
      rw [hK]; nlinarith
    calc _ ≤ t * (2 * C ^ 3 + η * C ^ 4 / a) := h6
      _ < t * R := by gcongr
      _ ≤ t * R ^ 2 := by gcongr; nlinarith
  have z1 : X = 0 := by
    by_contra hne
    have : 0 < X := lt_of_le_of_ne hX0 (Ne.symm hne)
    have d1 := mul_lt_mul_of_pos_right g2 this
    have d2 := mul_le_mul_of_nonneg_right g1.le hW
    linarith
  have z2 : W = 0 := by
    by_contra hne
    have : 0 < W := lt_of_le_of_ne hW (Ne.symm hne)
    have d1 := mul_lt_mul_of_pos_right g1 this
    rw [z1] at main2; linarith
  have z3 : N = 0 := le_antisymm (by rw [z1, z2] at b4; linarith) hN0
  exact ⟨z1, z3⟩

variable {F V r : ℝ → ℝ} (L : LP F V r P1 P2)
include L

/-- exclusion for constant resistivity -/
theorem exclC {k η a θ : ℝ} (hk : 0 < k) (hη : 0 < η) (ha : 0 < a) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (h : ∀ U : HR, U ≠ 0 → η / (4 * θ * a) * VtL P1 P2 U < QtL P1 P2 k U + a ^ 2 / k ^ 2 * NtL k U + (1 - θ) * (a / η) * WtL P1 P2 U) :
    ∀ z : ℂ, a ≤ z.re → z ∈ (GcR F V k η).resolventSet := by
  intro z hz
  have hz0 := ha.trans_le hz
  rw [Gc_resolventR L hk hη hz0]
  intro U hU
  by_contra hne
  have h1 := h U hne
  have h2 := energyL2 hη hz0 (hU U) hθ
  have hW : 0 ≤ WtL P1 P2 U := by unfold WtL; positivity
  have hV : 0 ≤ VtL P1 P2 U := by unfold VtL; positivity
  have hN : 0 ≤ NtL k U := add_nonneg (nk2_nonneg _ _) (nk2_nonneg _ _)
  have hzn := hz.trans (Complex.re_le_norm z)
  have a1 : a ^ 2 / k ^ 2 * NtL k U ≤ ‖z‖ ^ 2 / k ^ 2 * NtL k U := by gcongr
  have a2 : a / η ≤ ‖z‖ ^ 2 / (z.re * η) := by
    rw [div_le_div_iff₀ hη (by positivity)]
    have : a * z.re ≤ ‖z‖ ^ 2 := by
      calc _ ≤ ‖z‖ * ‖z‖ := by gcongr; exact Complex.re_le_norm z
        _ = _ := by ring
    nlinarith
  have a3 : (1 - θ) * (a / η) * WtL P1 P2 U ≤ (1 - θ) * (‖z‖ ^ 2 / (z.re * η)) * WtL P1 P2 U := by gcongr
  have a4 : η / (4 * θ * z.re) * VtL P1 P2 U ≤ η / (4 * θ * a) * VtL P1 P2 U := by gcongr
  linarith

set_option maxHeartbeats 1000000 in
/-- crude bound of the spectrum at fixed `η` -/
theorem boundC {k η a : ℝ} (hk : 0 < k) (hη : 0 < η) (ha : 0 < a) {z : ℂ} (hz : a ≤ z.re) (h : z ∉ (GcR F V k η).resolventSet) :
    ‖z‖ ≤ 1 + 8 * η * C + 4 * C ^ 3 + 2 * η * C ^ 4 / a + 4 * η ^ 2 * C ^ 2 := by
  have hC := P1.C_pos
  have hz0 := ha.trans_le hz
  by_contra hcon
  push Not at hcon
  apply h
  rw [Gc_resolventR L hk hη hz0]
  intro U hU
  have h1 := energyL (hU U)
  set R := ‖z‖ with hR
  set N := ‖H1.toL2 (HS.p (HR.P U))‖ ^ 2 + ‖H1.toL2 (HS.p (HR.M U))‖ ^ 2 with hN
  set X := ‖H1.toL2 (HS.x (HR.P U))‖ ^ 2 + ‖H1.toL2 (HS.x (HR.M U))‖ ^ 2 with hX
  have hN0 : 0 ≤ N := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hW : 0 ≤ WtL P1 P2 U := by unfold WtL; positivity
  have hV : 0 ≤ VtL P1 P2 U := by unfold VtL; positivity
  have hzR : z.re ≤ R := Complex.re_le_norm z
  -- the pieces
  have bQ : ∀ (P : Prof c C) (u : H1), -(C * ‖H1.toL2 u‖ ^ 2) ≤ Qr P k u := fun P u => by
    have h2 := (abs_le.1 (Vq_abs_le P u)).2
    have h3 : Qr P k u = nk2 k u - Vq P u := rfl
    rw [h3]; have := nk2_nonneg k u; linarith
  have b1 : -(C * N) ≤ QtL P1 P2 k U := by
    have := bQ P1 (HS.p (HR.P U)); have := bQ P2 (HS.p (HR.M U)); unfold QtL; rw [hN]; linarith
  have b2 : k ^ 2 * X ≤ NtL k U := by
    unfold NtL nk2; rw [hX]; nlinarith [sq_nonneg ‖H1.d (HS.x (HR.P U))‖, sq_nonneg ‖H1.d (HS.x (HR.M U))‖]
  have b3 : VtL P1 P2 U ≤ C ^ 2 * N := by
    have q1 := pow_le_pow_left₀ (norm_nonneg _) (Vs_le P1 (HR.P U)) 2
    have q2 := pow_le_pow_left₀ (norm_nonneg _) (Vs_le P2 (HR.M U)) 2
    rw [mul_pow] at q1 q2
    unfold VtL; rw [hN]; linarith
  have b4 : N ≤ 2 * WtL P1 P2 U + 2 * C ^ 2 * X := by
    have := psi_split P1 (HR.P U); have := psi_split P2 (HR.M U); unfold WtL; rw [hN, hX]; linarith
  have b5 : -(R ^ 2 / (2 * η) * WtL P1 P2 U + η / 2 * (C ^ 2 * N)) ≤
      (conj z * (⟪wS P1 (HR.P U), Vs P1 (HR.P U)⟫ + ⟪wS P2 (HR.M U), Vs P2 (HR.M U)⟫)).re := by
    have c1 := zV_low (P1 := P1) (P2 := P2) hη z U
    have c3 := mul_le_mul_of_nonneg_left b3 (half_pos hη).le
    linarith
  have b6 : R ^ 2 * X ≤ R ^ 2 / k ^ 2 * NtL k U := by
    calc _ = R ^ 2 / k ^ 2 * (k ^ 2 * X) := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨z1, z3⟩ := bc_arith hη hC ha hz hzR hX0 hW hN0 hcon h1 b1 b4 b5 b6
  have n0 : ∀ u : H1, ‖H1.toL2 u‖ ^ 2 = 0 → u = 0 := fun u hu => H1.toL2_injective (by
    rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hu)]; simp)
  have s1 := sq_nonneg ‖H1.toL2 (HS.p (HR.P U))‖
  have s2 := sq_nonneg ‖H1.toL2 (HS.p (HR.M U))‖
  have s3 := sq_nonneg ‖H1.toL2 (HS.x (HR.P U))‖
  have s4 := sq_nonneg ‖H1.toL2 (HS.x (HR.M U))‖
  exact HR.ext_sides (HS.ext' (by rw [n0 _ (by linarith : ‖H1.toL2 (HS.p (HR.P U))‖ ^ 2 = 0)]; simp) (by rw [n0 _ (by linarith : ‖H1.toL2 (HS.x (HR.P U))‖ ^ 2 = 0)]; simp))
    (HS.ext' (by rw [n0 _ (by linarith : ‖H1.toL2 (HS.p (HR.M U))‖ ^ 2 = 0)]; simp) (by rw [n0 _ (by linarith : ‖H1.toL2 (HS.x (HR.M U))‖ ^ 2 = 0)]; simp))

/-- large wavenumbers: no spectrum with `Re z ≥ η` -/
theorem largeC {k η : ℝ} (hk : 0 < k) (hη : 0 < η) (hkC : C + C ^ 2 ≤ k ^ 2) : ∀ z : ℂ, η ≤ z.re → z ∈ (GcR F V k η).resolventSet := by
  have hC := P1.C_pos
  refine exclC L hk hη hη (θ := 1/2) (by norm_num) (by norm_num) (fun U hU => ?_)
  have key : ∀ (P : Prof c C) (W : HS), 1 / 2 * ‖Vs P W‖ ^ 2 + (‖H1.d (HS.p W)‖ ^ 2 + C ^ 2 / 2 * ‖H1.toL2 (HS.p W)‖ ^ 2) ≤ Qr P k (HS.p W) := fun P W => by
    have h2 := (abs_le.1 (Vq_abs_le P (HS.p W))).2
    have h3 : Qr P k (HS.p W) = nk2 k (HS.p W) - Vq P (HS.p W) := rfl
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (Vs_le P W) 2
    have h5 := mul_le_mul_of_nonneg_right hkC (sq_nonneg ‖H1.toL2 (HS.p W)‖)
    rw [mul_pow] at h4
    rw [h3]; unfold nk2; linarith
  have k1 := key P1 (HR.P U)
  have k2 := key P2 (HR.M U)
  have e : η / (4 * (1/2) * η) = 1 / 2 := by field_simp; norm_num
  rw [e]
  have hW : 0 ≤ (1 - 1/2) * (η / η) * WtL P1 P2 U := by unfold WtL; positivity
  have hN : η ^ 2 / k ^ 2 * (k ^ 2 * (‖H1.toL2 (HS.x (HR.P U))‖ ^ 2 + ‖H1.toL2 (HS.x (HR.M U))‖ ^ 2)) ≤ η ^ 2 / k ^ 2 * NtL k U := by
    gcongr; unfold NtL nk2; nlinarith [sq_nonneg ‖H1.d (HS.x (HR.P U))‖, sq_nonneg ‖H1.d (HS.x (HR.M U))‖]
  have e2 : η ^ 2 / k ^ 2 * (k ^ 2 * (‖H1.toL2 (HS.x (HR.P U))‖ ^ 2 + ‖H1.toL2 (HS.x (HR.M U))‖ ^ 2)) =
      η ^ 2 * ‖H1.toL2 (HS.x (HR.P U))‖ ^ 2 + η ^ 2 * ‖H1.toL2 (HS.x (HR.M U))‖ ^ 2 := by field_simp
  rw [e2] at hN
  by_contra hcon
  push Not at hcon
  apply hU
  unfold QtL VtL at hcon
  have s1 := sq_nonneg ‖H1.d (HS.p (HR.P U))‖
  have s2 := sq_nonneg ‖H1.d (HS.p (HR.M U))‖
  have t1 : 0 ≤ C ^ 2 / 2 * ‖H1.toL2 (HS.p (HR.P U))‖ ^ 2 := by positivity
  have t2 : 0 ≤ C ^ 2 / 2 * ‖H1.toL2 (HS.p (HR.M U))‖ ^ 2 := by positivity
  have t3 : 0 ≤ η ^ 2 * ‖H1.toL2 (HS.x (HR.P U))‖ ^ 2 := by positivity
  have t4 : 0 ≤ η ^ 2 * ‖H1.toL2 (HS.x (HR.M U))‖ ^ 2 := by positivity
  have n0 : ∀ (a : ℝ) (u : H1), 0 < a → a * ‖H1.toL2 u‖ ^ 2 ≤ 0 → u = 0 := fun a u ha hu => H1.toL2_injective (by
    have h1 := (mul_eq_zero.1 (le_antisymm hu (by positivity))).resolve_left ha.ne'
    rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)]; simp)
  have hC2 : 0 < C ^ 2 / 2 := by positivity
  have hη2 : 0 < η ^ 2 := by positivity
  exact HR.ext_sides (HS.ext' (by rw [n0 _ (HS.p (HR.P U)) hC2 (by linarith)]; simp) (by rw [n0 _ (HS.x (HR.P U)) hη2 (by linarith)]; simp))
    (HS.ext' (by rw [n0 _ (HS.p (HR.M U)) hC2 (by linarith)]; simp) (by rw [n0 _ (HS.x (HR.M U)) hη2 (by linarith)]; simp))

omit L

/-! ### Complex conjugation, real eigenvalues -/

def HS.J (U : HS) : HS := HS.mk (H1.J (HS.p U)) (H1.J (HS.x U))
@[simp] theorem HS.p_J (U : HS) : HS.p (HS.J U) = H1.J (HS.p U) := rfl
@[simp] theorem HS.x_J (U : HS) : HS.x (HS.J U) = H1.J (HS.x U) := rfl
theorem HS.J_J (U : HS) : HS.J (HS.J U) = U := HS.ext' (by simp [H1.J_J]) (by simp [H1.J_J])

theorem HR.exJ (U : HR) : ∃ W : HR, HR.P W = HS.J (HR.P U) ∧ HR.M W = HS.J (HR.M U) := HR.glue _ _
  (by rw [HS.p_J, HS.p_J, H1.J_f _ le_rfl, H1.J_f _ le_rfl, HR.tr_p])
  (by rw [HS.x_J, HS.x_J, H1.J_f _ le_rfl, H1.J_f _ le_rfl, HR.tr_x, map_neg])
def HR.J (U : HR) : HR := (HR.exJ U).choose
theorem HR.P_J (U : HR) : HR.P (HR.J U) = HS.J (HR.P U) := (HR.exJ U).choose_spec.1
theorem HR.M_J (U : HR) : HR.M (HR.J U) = HS.J (HR.M U) := (HR.exJ U).choose_spec.2
theorem HR.J_J (U : HR) : HR.J (HR.J U) = U :=
  HR.ext_sides (by rw [HR.P_J, HR.P_J, HS.J_J]) (by rw [HR.M_J, HR.M_J, HS.J_J])
theorem HR.p0_J (U : HR) : HR.p0 (HR.J U) = conj (HR.p0 U) := by
  rw [HR.p0_P, HR.P_J, HS.p_J, H1.J_f _ le_rfl]; rfl

theorem PcS_J (P : Prof c C) (k η : ℝ) (z : ℂ) (U W : HS) :
    ⟪HS.J W, PcS P k η (conj z) (HS.J U)⟫ = conj ⟪W, PcS P k η z U⟫ := by
  have hw : ∀ U : HS, (wS P (HS.J U) : ℝ → ℂ) =ᵐ[μp] fun x => conj (wS P U x) := fun U => by
    simp only [wS_apply, HS.p_J, HS.x_J, wv]
    filter_upwards [Lp.coeFn_sub (H1.toL2 (H1.J (HS.p U))) (mulL P.F (H1.toL2 (H1.J (HS.x U)))),
      Lp.coeFn_sub (H1.toL2 (HS.p U)) (mulL P.F (H1.toL2 (HS.x U))), J_toL2 (HS.p U),
      mulL_J P.bddF (J_toL2 (HS.x U))] with x a b d e
    rw [a, b, Pi.sub_apply, Pi.sub_apply, d, e, map_sub]
  rw [inner_PcS, inner_PcS]
  simp only [Pc, Qs, ← wS_apply, inner_add_right, inner_smul_right, HS.p_J, HS.x_J, ipk_JJ]
  have w1 := hw W
  have w2 := hw U
  simp only [wS_apply, HS.p_J, HS.x_J] at w1 w2
  rw [inner_conj_ae w1 w2, inner_conj_ae w1 (mulL_J P.bddV (J_toL2 (HS.p U))),
    inner_conj_ae (J_toL2 (HS.p W)) (mulL_J P.bddV (J_toL2 (HS.p U)))]
  simp [wS_apply]

theorem PcL_J (k η : ℝ) (z : ℂ) (U W : HR) : ⟪HR.J W, PcL P1 P2 k η (conj z) (HR.J U)⟫ = conj ⟪W, PcL P1 P2 k η z U⟫ := by
  rw [PcL, PcL, inner_sumR, inner_sumR, HR.P_J, HR.P_J, HR.M_J, HR.M_J, PcS_J, PcS_J, map_add]

theorem cont_gen2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {X : Type*} [TopologicalSpace X]
    (X0 X1 : E →L[ℂ] E) (A1 A2 : F →L[ℂ] E) (B1 B2 : E →L[ℂ] F) (L0 : F →L[ℂ] F) {f : X → (F →L[ℂ] F)} {g h : X → ℂ} {p : X}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) (hh : ContinuousAt h p) :
    ContinuousAt (fun p => X0 + A1.comp ((f p - L0).comp B1) + g p • X1 + h p • A2.comp ((f p).comp B2)) p := by
  refine ((continuousAt_const.add ?_).add (hg.smul continuousAt_const)).add (hh.smul ?_)
  · exact continuousAt_const.clm_comp ((hf.sub continuousAt_const).clm_comp continuousAt_const)
  · exact continuousAt_const.clm_comp (hf.clm_comp continuousAt_const)

theorem PcS_contAt (P : Prof c C) (η : ℝ) (p : ℝ × ℂ) (hp : 0 < p.1) : ContinuousAt (fun p : ℝ × ℂ => PcS P p.1 η p.2) p := by
  have e : (fun p : ℝ × ℂ => PcS P p.1 η p.2) = fun p : ℝ × ℂ => penS P 0 0 (mulL P.V) 0 +
      (HS.p).adjoint.comp ((LapOp p.1 - LapOp 0).comp HS.p) +
      (p.2 / η) • (wS P).adjoint.comp (wS P) +
      (p.2 ^ 2 / p.1 ^ 2) • (HS.x).adjoint.comp ((LapOp p.1).comp HS.x) := by
    funext p
    apply ContinuousLinearMap.ext; intro U
    apply ext_inner_left ℂ; intro W
    rw [PcS, inner_penS]
    simp only [add_apply, smul_apply, inner_add_right, inner_penS, inner_smul_right, sub_apply, inner_sub_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_LapOp, zero_apply,
      inner_zero_right, zero_mul, Qs]
    have h1 : (1 : L2 →L[ℂ] L2) (wS P U) = wS P U := rfl
    rw [h1]; ring
  rw [e]
  exact cont_gen2 _ _ _ _ _ _ _ LapOp_cont.continuousAt (hlin η p) (hquad p hp)

theorem PtS_contAt (P : Prof c C) (η : ℝ) (p : ℝ × ℂ) (hp : 0 < p.1) : ContinuousAt (fun p : ℝ × ℂ => PtS P p.1 η p.2) p := by
  have e : (fun p : ℝ × ℂ => PtS P p.1 η p.2) = fun p : ℝ × ℂ => penS P 0 (mulL P.V) 0 0 +
      (HS.p).adjoint.comp ((LapOp p.1 - LapOp 0).comp HS.p) +
      (p.2 / η) • (wS P).adjoint.comp ((mulL P.r).comp (wS P)) +
      (p.2 ^ 2 / p.1 ^ 2) • (HS.x).adjoint.comp ((LapOp p.1).comp HS.x) := by
    funext p
    apply ContinuousLinearMap.ext; intro U
    apply ext_inner_left ℂ; intro W
    rw [PtS, inner_penS]
    simp only [add_apply, smul_apply, inner_add_right, inner_penS, inner_smul_right, sub_apply, inner_sub_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_LapOp, zero_apply,
      inner_zero_right, zero_mul, Qs]
    ring
  rw [e]
  exact cont_gen2 _ _ _ _ _ _ _ LapOp_cont.continuousAt (hlin η p) (hquad p hp)

theorem sumR_contAt {X : Type*} [TopologicalSpace X] {f g : X → (HS →L[ℂ] HS)} {p : X} (hf : ContinuousAt f p) (hg : ContinuousAt g p) :
    ContinuousAt (fun p => sumR (f p) (g p)) p :=
  (continuousAt_const.clm_comp (hf.clm_comp continuousAt_const)).add (continuousAt_const.clm_comp (hg.clm_comp continuousAt_const))

theorem PcL_contAt (P1 P2 : Prof c C) (η : ℝ) (p : ℝ × ℂ) (hp : 0 < p.1) : ContinuousAt (fun p : ℝ × ℂ => PcL P1 P2 p.1 η p.2) p :=
  sumR_contAt (PcS_contAt P1 η p hp) (PcS_contAt P2 η p hp)
theorem PtL_contAt (P1 P2 : Prof c C) (η : ℝ) (p : ℝ × ℂ) (hp : 0 < p.1) : ContinuousAt (fun p : ℝ × ℂ => PtL P1 P2 p.1 η p.2) p :=
  sumR_contAt (PtS_contAt P1 η p hp) (PtS_contAt P2 η p hp)

/-- existence of a real eigenvalue by the intermediate value theorem -/
theorem existC (L : LP F V r P1 P2) {k η s1 s2 : ℝ} (hk : 0 < k) (hη : 0 < η) (hs1 : 0 < s1) (h12 : s1 ≤ s2)
    (hd : ∀ s ∈ Icc s1 s2, ∃ d > 0, ∀ U : HR, HR.p0 U = 0 → d * ‖U‖ ^ 2 ≤ ‖⟪U, PcL P1 P2 k η s U⟫‖)
    (h1 : ∀ U : HR, HR.p0 U = 1 → (∀ W, HR.p0 W = 0 → ⟪W, PcL P1 P2 k η s1 U⟫ = 0) → (⟪U, PcL P1 P2 k η s1 U⟫).re ≤ 0)
    (h2 : ∀ U : HR, HR.p0 U = 1 → (∀ W, HR.p0 W = 0 → ⟪W, PcL P1 P2 k η s2 U⟫ = 0) → 0 ≤ (⟪U, PcL P1 P2 k η s2 U⟫).re) :
    ∃ s ∈ Icc s1 s2, (s : ℂ) ∉ (GcR F V k η).resolventSet := by
  have hua : ∃ Ua : HR, HR.p0 Ua = 1 := by
    obtain ⟨U, h, -⟩ := HR.glue (HS.mk (P1.e 1) 0) (HS.mk (P1.e 1) 0) rfl (by simp)
    exact ⟨U, by rw [HR.p0_P, h, HS.p_mk]; exact (P1.outer one_pos).e0⟩
  obtain ⟨Ua, hUa⟩ := hua
  have hc : Continuous fun s : ℝ => PcL P1 P2 k η s := continuous_iff_continuousAt.2 fun s =>
    (PcL_contAt P1 P2 η (k, (s:ℂ)) hk).comp (f := fun s : ℝ => (k, (s:ℂ))) (by fun_prop)
  obtain ⟨U, hU, hcont⟩ := solution_curve (fun s : ℝ => PcL P1 P2 k η s) (Icc s1 s2) hc.continuousOn HR.p0 hUa hd
  have m1 : s1 ∈ Icc s1 s2 := ⟨le_rfl, h12⟩
  have m2 : s2 ∈ Icc s1 s2 := ⟨h12, le_rfl⟩
  obtain ⟨s, hs, h0⟩ := intermediate_value_Icc h12 (Complex.continuous_re.comp_continuousOn hcont)
    (show (0:ℝ) ∈ Icc _ _ from ⟨h1 _ (hU s1 m1).1 (hU s1 m1).2, h2 _ (hU s2 m2).1 (hU s2 m2).2⟩)
  have hs0 : 0 < s := hs1.trans_le hs.1
  refine ⟨s, hs, ?_⟩
  obtain ⟨d, hd0, hd1⟩ := hd s hs
  have him : (⟪U s, PcL P1 P2 k η s (U s)⟫).im = 0 := by
    have hJ2 : ∀ U W : HR, ⟪HR.J W, PcL P1 P2 k η s (HR.J U)⟫ = conj ⟪W, PcL P1 P2 k η s U⟫ := by
      intro U W; have := PcL_J (P1 := P1) (P2 := P2) k η (s:ℂ) U W; rwa [Complex.conj_ofReal] at this
    have e : HR.J (U s) = U s := by
      refine constrained_unique (PcL P1 P2 k η s) HR.p0 hd0 hd1 (by rw [HR.p0_J, (hU s hs).1, map_one]) (fun W hW => ?_) (hU s hs).2
      have := hJ2 (U s) (HR.J W)
      rw [HR.J_J, (hU s hs).2 _ (by rw [HR.p0_J, hW, map_zero]), map_zero] at this
      exact this
    have := hJ2 (U s) (U s)
    rw [e] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  have h3 : ⟪U s, PcL P1 P2 k η s (U s)⟫ = 0 := Complex.ext h0 him
  obtain ⟨W, hW, hk1⟩ := (kernel_iff (PcL P1 P2 k η s) HR.p0 hd0 hd1 (hU s hs).1 (hU s hs).2).2 h3
  rw [Gc_resolventR L hk hη (by simpa using hs0)]
  push Not
  exact ⟨W, hk1, hW⟩

/-! ### Attainment -/

theorem attain2 {E : Type*} [AddCommGroup E] [Module ℂ E] {A : Type*} [NormedRing A] [CompleteSpace A] (G : ℝ → (E →ₗ.[ℂ] E)) (T : ℝ × ℂ → A)
    (hT : ∀ p : ℝ × ℂ, 0 < p.1 → ContinuousAt T p)
    (hiff : ∀ k > 0, ∀ z : ℂ, 0 < z.re → (z ∉ (G k).resolventSet ↔ ¬ IsUnit (T (k, z)))) {k1 k2 : ℝ} (hk1 : 0 < k1)
    (hbd : ∀ a > 0, ∃ R, ∀ k ∈ Icc k1 k2, ∀ z : ℂ, a ≤ z.re → z ∉ (G k).resolventSet → ‖z‖ ≤ R)
    (hpos : ∃ k ∈ Icc k1 k2, 0 < growth (G k)) :
    ∃ k0 ∈ Icc k1 k2, 0 < growth (G k0) ∧ ∀ k ∈ Icc k1 k2, growth (G k) ≤ growth (G k0) := by
  obtain ⟨k', hk', hg⟩ := hpos
  set a := growth (G k') / 2 with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨R, hR⟩ := hbd a ha0
  set S : Set (ℝ × ℂ) := Icc k1 k2 ×ˢ (Metric.closedBall (0:ℂ) R ∩ {z | a ≤ z.re}) with hS
  have hSc : IsCompact S := isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_re))
  have hTS : ContinuousOn T S := fun p hp => (hT p (hk1.trans_le hp.1.1)).continuousWithinAt
  set Sg : Set (ℝ × ℂ) := S ∩ T ⁻¹' {x | IsUnit x}ᶜ with hSg
  have hSgc : IsCompact Sg := hSc.of_isClosed_subset (hTS.preimage_isClosed_of_isClosed hSc.isClosed (Units.isOpen).isClosed_compl) inter_subset_left
  have mem : ∀ k ∈ Icc k1 k2, ∀ z : ℂ, a ≤ z.re → z ∉ (G k).resolventSet → (k, z) ∈ Sg := fun k hk z hz hz2 => by
    have hz0 : 0 < z.re := ha0.trans_le hz
    exact ⟨⟨hk, by simpa using hR k hk z hz hz2, hz⟩, (hiff k (hk1.trans_le hk.1) z hz0).1 hz2⟩
  have hne : Sg.Nonempty := by
    have : a < growth (G k') := by linarith
    have hne' : {a | ∃ z : ℂ, z ∉ (G k').resolventSet ∧ 0 < z.re ∧ z.re = a}.Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h
      unfold growth at hg; rw [h, Real.sSup_empty] at hg; exact lt_irrefl _ hg
    obtain ⟨x, ⟨z, hz, hz0, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hne' this
    exact ⟨_, mem k' hk' z hx.le hz⟩
  obtain ⟨⟨k0, z0⟩, h0, hmax⟩ := hSgc.exists_isMaxOn hne (Complex.continuous_re.comp continuous_snd).continuousOn
  have hz0 : 0 < z0.re := ha0.trans_le h0.1.2.2
  have hz02 : z0 ∉ (G k0).resolventSet := (hiff k0 (hk1.trans_le h0.1.1.1) z0 hz0).2 h0.2
  have hge : z0.re ≤ growth (G k0) := by
    refine le_csSup ⟨max R a, ?_⟩ ⟨z0, hz02, hz0, rfl⟩
    rintro x ⟨z, hz, hz1, rfl⟩
    rcases le_or_gt a z.re with h | h
    · exact ((Complex.re_le_norm z).trans (hR k0 h0.1.1 z h hz)).trans (le_max_left _ _)
    · exact h.le.trans (le_max_right _ _)
  refine ⟨k0, h0.1.1, hz0.trans_le hge, fun k hk => le_trans (Real.sSup_le ?_ hz0.le) hge⟩
  rintro x ⟨z, hz, hz1, rfl⟩
  rcases le_or_gt a z.re with h | h
  · exact hmax (mem k hk z h hz)
  · exact h.le.trans h0.1.2.2

theorem unit_iffG {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (h : Function.Injective T → Function.Bijective T) :
    IsUnit T ↔ ∀ U, (∀ W, ⟪W, T U⟫ = 0) → U = 0 := by
  rw [ContinuousLinearMap.isUnit_iff_bijective, ← inj_iff_ker]
  exact ⟨fun h1 => h1.1, h⟩

theorem attainC (L : LP F V r P1 P2) {η : ℝ} (hη : 0 < η) {k1 k2 : ℝ} (hk1 : 0 < k1)
    (hpos : ∃ k ∈ Icc k1 k2, 0 < growth (GcR F V k η)) :
    ∃ k0 ∈ Icc k1 k2, 0 < growth (GcR F V k0 η) ∧ ∀ k ∈ Icc k1 k2, growth (GcR F V k η) ≤ growth (GcR F V k0 η) := by
  refine attain2 (fun k => GcR F V k η) (fun p => PcL P1 P2 p.1 η p.2) (PcL_contAt P1 P2 η) (fun k hk z hz => ?_) hk1 (fun a ha => ⟨_, fun k hk z hz h => boundC L (hk1.trans_le hk.1) hη ha hz h⟩) hpos
  rw [Gc_resolventR L hk hη hz, unit_iffG (PcL_bij P1 P2 hk hη hz)]

theorem attainT (L : LP F V r P1 P2) (hP1 : P1.Mono) (hP2 : P2.Mono) {η : ℝ} (hη : 0 < η) {k1 k2 : ℝ} (hk1 : 0 < k1)
    (hpos : ∃ k ∈ Icc k1 k2, 0 < growth (GtR F V r k η)) :
    ∃ k0 ∈ Icc k1 k2, 0 < growth (GtR F V r k0 η) ∧ ∀ k ∈ Icc k1 k2, growth (GtR F V r k η) ≤ growth (GtR F V r k0 η) := by
  refine attain2 (fun k => GtR F V r k η) (fun p => PtL P1 P2 p.1 η p.2) (PtL_contAt P1 P2 η) (fun k hk z hz => ?_) hk1 (fun a ha => ⟨2 * C ^ 2 / k1, fun k hk z hz h => ?_⟩) hpos
  · rw [Gt_resolventR L hP1 hP2 hk hη hz, unit_iffG (PtL_bij P1 P2 hk hz)]
  · have hC := P1.C_pos
    refine (boundT L hP1 hP2 (hk1.trans_le hk.1) hη (ha.trans_le hz) h).trans ?_
    gcongr; exact hk.1

end

end Tearing
