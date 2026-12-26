import Tearing.WL6

/-! # From a trial pair to the growth rate on the whole line: constant resistivity -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} {P1 P2 : Prof c C} {k σ κ : ℝ}

/-- `S` for constant resistivity -/
theorem SL_one (U : HR) : SL P1 P2 k (fun _ => 1) (fun _ => 1) σ κ U = σ * WtL P1 P2 U + κ * NtL k U := by
  unfold SL WtL; rw [wq_const, wq_const]; ring

abbrev S1 (P1 P2 : Prof c C) (k σ κ : ℝ) (U : HR) : ℝ := SL P1 P2 k (fun _ => 1) (fun _ => 1) σ κ U
abbrev E1 (P1 P2 : Prof c C) (k σ κ : ℝ) (U : HR) : ℝ := ELv P1 P2 k (fun _ => σ) (fun _ => σ) κ U

theorem S1_nonneg (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (U : HR) : 0 ≤ S1 P1 P2 k σ κ U := by
  rw [S1, SL_one]; unfold WtL NtL
  exact add_nonneg (mul_nonneg hσ (by positivity)) (mul_nonneg hκ (add_nonneg (nk2_nonneg _ _) (nk2_nonneg _ _)))

/-- the correction to the energy form at growth rate `τ s` -/
def Gp (P1 P2 : Prof c C) (k σ κ τ : ℝ) (W U : HR) : ℂ :=
  ((τ - 1) * σ : ℝ) * (⟪wS P1 (HR.P W), wS P1 (HR.P U)⟫ + ⟪wS P2 (HR.M W), wS P2 (HR.M U)⟫) +
  ((τ ^ 2 - 1) * κ : ℝ) * (ipk k (HS.x (HR.P U)) (HS.x (HR.P W)) + ipk k (HS.x (HR.M U)) (HS.x (HR.M W))) +
  (⟪wS P1 (HR.P W), Vs P1 (HR.P U)⟫ + ⟪wS P2 (HR.M W), Vs P2 (HR.M U)⟫)

theorem PcL_Gp (η s τ : ℝ) (U W : HR) : ⟪W, PcL P1 P2 k η ((τ * s : ℝ) : ℂ) U⟫ =
    ⟪W, EmL P1 P2 k (fun _ => s / η) (fun _ => s / η) (s ^ 2 / k ^ 2) U⟫ + Gp P1 P2 k (s / η) (s ^ 2 / k ^ 2) τ W U := by
  rw [PcL_split, inner_EmL, inner_EmL, inner_EmS, inner_EmS, inner_EmS, inner_EmS]
  simp only [mulL_const, inner_smul_right]
  unfold Gp; push_cast; ring

theorem cs4 {a1 a2 b1 b2 c1 c2 d1 d2 : ℝ} {σ κ : ℝ} (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) :
    σ * (a1 * b1 + a2 * b2) + κ * (c1 * d1 + c2 * d2) ≤ √(σ * (a1 ^ 2 + a2 ^ 2) + κ * (c1 ^ 2 + c2 ^ 2)) * √(σ * (b1 ^ 2 + b2 ^ 2) + κ * (d1 ^ 2 + d2 ^ 2)) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have : (σ * (a1 ^ 2 + a2 ^ 2) + κ * (c1 ^ 2 + c2 ^ 2)) * (σ * (b1 ^ 2 + b2 ^ 2) + κ * (d1 ^ 2 + d2 ^ 2)) - (σ * (a1 * b1 + a2 * b2) + κ * (c1 * d1 + c2 * d2)) ^ 2 =
    σ ^ 2 * (a1 * b2 - a2 * b1) ^ 2 + κ ^ 2 * (c1 * d2 - c2 * d1) ^ 2 + σ * κ * ((a1 * d1 - c1 * b1) ^ 2 + (a1 * d2 - c2 * b1) ^ 2 + (a2 * d1 - c1 * b2) ^ 2 + (a2 * d2 - c2 * b2) ^ 2) := by ring
  have : 0 ≤ σ ^ 2 * (a1 * b2 - a2 * b1) ^ 2 + κ ^ 2 * (c1 * d2 - c2 * d1) ^ 2 + σ * κ * ((a1 * d1 - c1 * b1) ^ 2 + (a1 * d2 - c2 * b1) ^ 2 + (a2 * d1 - c1 * b2) ^ 2 + (a2 * d2 - c2 * b2) ^ 2) := by positivity
  linarith

theorem S1_sq (U : HR) : S1 P1 P2 k σ κ U = σ * (‖wS P1 (HR.P U)‖ ^ 2 + ‖wS P2 (HR.M U)‖ ^ 2) + κ * (nk k (HS.x (HR.P U)) ^ 2 + nk k (HS.x (HR.M U)) ^ 2) := by
  rw [S1, SL_one, nk_sq, nk_sq]; rfl

theorem Gp_le (hσ : 0 < σ) (hκ : 0 ≤ κ) {τ δ : ℝ} (h1 : |τ - 1| ≤ δ) (hδ1 : δ ≤ 1) (W U : HR) :
    ‖Gp P1 P2 k σ κ τ W U‖ ≤ 3 * δ * (√(S1 P1 P2 k σ κ W) * √(S1 P1 P2 k σ κ U)) + √(S1 P1 P2 k σ κ W) * √(VtL P1 P2 U / σ) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  have h2 : |τ ^ 2 - 1| ≤ 3 * δ := by
    rw [show τ ^ 2 - 1 = (τ - 1) * (τ + 1) by ring, abs_mul]
    have : |τ + 1| ≤ 3 := by rw [abs_le] at h1 ⊢; constructor <;> linarith
    calc _ ≤ δ * 3 := by gcongr
      _ = _ := by ring
  have hS : σ * WtL P1 P2 W ≤ S1 P1 P2 k σ κ W := by
    rw [S1, SL_one]; have : 0 ≤ κ * NtL k W := mul_nonneg hκ (add_nonneg (nk2_nonneg _ _) (nk2_nonneg _ _)); linarith
  have hV : ‖⟪wS P1 (HR.P W), Vs P1 (HR.P U)⟫ + ⟪wS P2 (HR.M W), Vs P2 (HR.M U)⟫‖ ≤ √(S1 P1 P2 k σ κ W) * √(VtL P1 P2 U / σ) := by
    refine (wV_le U W).trans ?_
    have hW0 : 0 ≤ WtL P1 P2 W := by unfold WtL; positivity
    have hV0 : 0 ≤ VtL P1 P2 U := by unfold VtL; positivity
    rw [← Real.sqrt_mul hW0, ← Real.sqrt_mul (S1_nonneg hσ.le hκ W)]
    apply Real.sqrt_le_sqrt
    calc _ = σ * WtL P1 P2 W * (VtL P1 P2 U / σ) := by field_simp
      _ ≤ _ := by gcongr
  have hc := cs4 (σ := σ) (κ := κ) hσ.le hκ (norm_nonneg (wS P1 (HR.P W))) (norm_nonneg (wS P1 (HR.P U))) (norm_nonneg (wS P2 (HR.M W))) (norm_nonneg (wS P2 (HR.M U)))
    (nk_nonneg k (HS.x (HR.P W))) (nk_nonneg k (HS.x (HR.M W))) (nk_nonneg k (HS.x (HR.P U))) (nk_nonneg k (HS.x (HR.M U)))
  rw [← S1_sq, ← S1_sq] at hc
  unfold Gp
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hV)
  have e1 : ‖((((τ - 1) * σ : ℝ) : ℂ)) * (⟪wS P1 (HR.P W), wS P1 (HR.P U)⟫ + ⟪wS P2 (HR.M W), wS P2 (HR.M U)⟫)‖ ≤
      3 * δ * (σ * (‖wS P1 (HR.P W)‖ * ‖wS P1 (HR.P U)‖ + ‖wS P2 (HR.M W)‖ * ‖wS P2 (HR.M U)‖)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hσ, mul_assoc]
    refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))) hσ.le
  have e2 : ‖((((τ ^ 2 - 1) * κ : ℝ) : ℂ)) * (ipk k (HS.x (HR.P U)) (HS.x (HR.P W)) + ipk k (HS.x (HR.M U)) (HS.x (HR.M W)))‖ ≤
      3 * δ * (κ * (nk k (HS.x (HR.P W)) * nk k (HS.x (HR.P U)) + nk k (HS.x (HR.M W)) * nk k (HS.x (HR.M U)))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hκ, mul_assoc]
    refine mul_le_mul h2 ?_ (by positivity) (by positivity)
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hκ
    · rw [mul_comm (nk k (HS.x (HR.P W)))]; exact ipk_le _ _ _
    · rw [mul_comm (nk k (HS.x (HR.M W)))]; exact ipk_le _ _ _
  have := mul_le_mul_of_nonneg_left hc (show 0 ≤ 3 * δ by positivity)
  linarith

/-- diagonal part -/
theorem Gp_self (τ : ℝ) (U : HR) : ∃ v : ℂ, Gp P1 P2 k σ κ τ U U = (((τ - 1) * (σ * WtL P1 P2 U) + (τ ^ 2 - 1) * (κ * NtL k U) : ℝ) : ℂ) + v ∧
    ‖v‖ ≤ √(WtL P1 P2 U) * √(VtL P1 P2 U) := by
  refine ⟨_, ?_, wV_le U U⟩
  unfold Gp WtL NtL
  simp only [inner_self_eq_norm_sq_to_K, ipk_self]
  push_cast; simp only [RCLike.ofReal_eq_complex_ofReal]; ring

theorem WW_one (hσ : 0 ≤ σ) : WW σ (fun _ => σ) (fun _ => 1) where
  bm := bdd_const σ
  bρ := bdd_const 1
  ρ0 _ _ := zero_le_one
  le _ _ := by simp

/-- trial data for constant resistivity -/
structure TrC (P1 P2 : Prof c C) (k σ κ ε K E0 : ℝ) (U0 : HR) : Prop where
  T : TrD P1 P2 k σ κ (fun _ => σ) (fun _ => σ) (fun _ => 1) (fun _ => 1) ε K E0 U0
  V0 : VtL P1 P2 U0 ≤ ε ^ 2 * (σ * E0)
  VY : ∀ Y : HR, HR.p0 Y = 0 → VtL P1 P2 Y ≤ ε ^ 2 * (σ * E1 P1 P2 k σ κ Y)

theorem Vs_two (α : ℂ) (U0 Y : HR) : VtL P1 P2 (α • U0 + Y) ≤ 2 * (‖α‖ ^ 2 * VtL P1 P2 U0) + 2 * VtL P1 P2 Y := by
  have key : ∀ a b : L2, ‖α • a + b‖ ^ 2 ≤ 2 * (‖α‖ ^ 2 * ‖a‖ ^ 2) + 2 * ‖b‖ ^ 2 := fun a b => by
    have h1 : ‖α • a + b‖ ≤ ‖α‖ * ‖a‖ + ‖b‖ := by rw [← norm_smul]; exact norm_add_le _ _
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖α‖ * ‖a‖ - ‖b‖)]
  have a1 := key (Vs P1 (HR.P U0)) (Vs P1 (HR.P Y))
  have a2 := key (Vs P2 (HR.M U0)) (Vs P2 (HR.M Y))
  have e1 : α • Vs P1 (HR.P U0) + Vs P1 (HR.P Y) = Vs P1 (HR.P (α • U0 + Y)) := by unfold Vs; simp only [map_add, map_smul]
  have e2 : α • Vs P2 (HR.M U0) + Vs P2 (HR.M Y) = Vs P2 (HR.M (α • U0 + Y)) := by unfold Vs; simp only [map_add, map_smul]
  rw [e1] at a1; rw [e2] at a2
  unfold VtL; linarith

variable {F V r : ℝ → ℝ} {η s : ℝ}

/-- upper bound of the growth rate, constant model -/
theorem TrC.exclC {ε K E0 : ℝ} {U0 : HR} (h : TrC P1 P2 k (s / η) (s ^ 2 / k ^ 2) ε K E0 U0) (L : LP F V r P1 P2) (hη : 0 < η) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 4) (hεt : ε ≤ t / (32 * K)) :
    ∀ z : ℂ, (1 + t) * s ≤ z.re → z ∈ (GcR F V k η).resolventSet := by
  refine Tearing.exclC L h.T.hk hη (by positivity) (θ := t / 4) (by positivity) (by linarith) (fun U hU => ?_)
  have hK := h.T.hK
  have hK0 : 0 < K := by linarith
  have hE0 := h.T.hE0
  have hε := h.T.hε
  have hεt' : ε ≤ t / 2 / (16 * K) := hεt.trans (le_of_eq (by field_simp; norm_num))
  have a := h.T.pos (t := t / 2) (by positivity) (by linarith) hεt' hU
  obtain ⟨α, Y, e, hY, hl⟩ := h.T.lower (t := t / 2) (by positivity) (by linarith) hεt' U
  have hEY := (ELv_nn (P1 := P1) (P2 := P2) (k := k) h.T.w1 h.T.w2 h.T.hσ.le h.T.hκ.le hY).1
  have b1 := Vs_two (P1 := P1) (P2 := P2) α U0 Y
  rw [← e] at b1
  have b2 := h.VY Y hY
  have b3 := mul_le_mul_of_nonneg_left h.V0 (sq_nonneg ‖α‖)
  set A := ‖α‖ ^ 2 * E0 with hA
  have hA0 : 0 ≤ A := by positivity
  set EY := ELv P1 P2 k (fun _ => s / η) (fun _ => s / η) (s ^ 2 / k ^ 2) Y with hEYd
  have b4 : VtL P1 P2 U ≤ s / η * (2 * ε ^ 2 * (A + EY)) := by
    calc _ ≤ _ := b1
      _ ≤ 2 * (‖α‖ ^ 2 * (ε ^ 2 * (s / η * E0))) + 2 * (ε ^ 2 * (s / η * EY)) := by gcongr
      _ = _ := by rw [hA]; ring
  have b5 : ε ^ 2 ≤ t ^ 2 / (1024 * K) := by
    calc _ ≤ (t / (32 * K)) ^ 2 := by gcongr
      _ = t ^ 2 / (1024 * K * K) := by field_simp; ring
      _ ≤ _ := by gcongr; nlinarith
  have b6 : η / (4 * (t / 4) * ((1 + t) * s)) * VtL P1 P2 U ≤ 1 / 2 * (t / 2 / (4 * K) * A + 1 / 2 * EY) := by
    have g1 : η / (4 * (t / 4) * ((1 + t) * s)) ≤ η / (t * s) := by
      apply div_le_div_of_nonneg_left hη.le (by positivity)
      have := mul_pos (mul_pos ht ht) hs
      nlinarith
    have g2 : VtL P1 P2 U ≤ s / η * (2 * (t ^ 2 / (1024 * K)) * (A + EY)) := b4.trans (by gcongr)
    calc _ ≤ η / (t * s) * (s / η * (2 * (t ^ 2 / (1024 * K)) * (A + EY))) := by
          refine mul_le_mul g1 g2 (by unfold VtL; positivity) (by positivity)
      _ = t / (512 * K) * A + t / (512 * K) * EY := by field_simp; ring
      _ ≤ 1 / 2 * (t / 2 / (4 * K)) * A + 1 / 4 * EY := by
          gcongr
          · rw [div_div, ← sub_nonneg]; have : 1 / 2 * (t / (2 * (4 * K))) - t / (512 * K) = t / K * (1 / 16 - 1 / 512) := by field_simp; norm_num
            rw [this]; positivity
          · linarith
          · linarith
      _ = _ := by ring
  have b7 : ELv P1 P2 k (fun _ => s / η) (fun _ => s / η) (s ^ 2 / k ^ 2) U + t / 2 * SL P1 P2 k (fun _ => 1) (fun _ => 1) (s / η) (s ^ 2 / k ^ 2) U ≤
      QtL P1 P2 k U + ((1 + t) * s) ^ 2 / k ^ 2 * NtL k U + (1 - t / 4) * ((1 + t) * s / η) * WtL P1 P2 U := by
    rw [ELv_const, SL_one]
    have hW : 0 ≤ s / η * WtL P1 P2 U := by unfold WtL; positivity
    have hN : 0 ≤ s ^ 2 / k ^ 2 * NtL k U := mul_nonneg (by positivity) (add_nonneg (nk2_nonneg _ _) (nk2_nonneg _ _))
    have e1 : ((1 + t) * s) ^ 2 / k ^ 2 * NtL k U = (1 + 2 * t + t ^ 2) * (s ^ 2 / k ^ 2 * NtL k U) := by ring
    have e2 : (1 - t / 4) * ((1 + t) * s / η) * WtL P1 P2 U = (1 + 3 / 4 * t - t ^ 2 / 4) * (s / η * WtL P1 P2 U) := by ring
    rw [e1, e2]
    have c1 := mul_nonneg (show 0 ≤ 2 * t + t ^ 2 - t / 2 by nlinarith) hN
    have c2 := mul_nonneg (show 0 ≤ 3 / 4 * t - t ^ 2 / 4 - t / 2 by nlinarith) hW
    linarith
  linarith

/-- arithmetic for the existence part -/
theorem ex_arith {K δ ε q y : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / (100 * K ^ 3)) (hε : 0 ≤ ε) (hε1 : ε ≤ δ / (4 * K ^ 2)) (hq : 0 ≤ q) (hy : 0 ≤ y)
    (h1 : y ^ 2 ≤ (3 * δ + ε) * y ^ 2 + (2 * ε + 3 * δ * K) * (q * y)) :
    (ε * (1 + K)) * q ^ 2 + (ε + 3 * δ * K + ε * K) * (q * y) ≤ δ / K * q ^ 2 := by
  have hK0 : 0 < K := by linarith
  have hd2 : δ ≤ 1 / 100 := hδ1.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [one_le_pow₀ (n := 3) hK])
  have he2 : ε ≤ δ := hε1.trans (by
    rw [div_le_iff₀ (by positivity)]; nlinarith [one_le_pow₀ (n := 2) hK])
  have hδK : δ ≤ δ * K := le_mul_of_one_le_right hδ.le hK
  have hεK : ε * K ≤ δ * K := by gcongr
  have h2 : y ≤ 10 * (δ * K) * q := by
    by_contra hc
    push Not at hc
    have hy0 : 0 < y := lt_of_le_of_lt (by positivity) hc
    have h3 : y ^ 2 ≤ 1 / 2 * y ^ 2 + 5 * (δ * K) * (q * y) := by
      refine h1.trans (add_le_add ?_ ?_)
      · gcongr; linarith
      · gcongr; linarith
    nlinarith
  have h4 : (ε + 3 * δ * K + ε * K) * (q * y) ≤ 50 * (δ * K) ^ 2 * q ^ 2 := by
    calc _ ≤ 5 * (δ * K) * (q * (10 * (δ * K) * q)) := by gcongr; linarith
      _ = _ := by ring
  have h5 : 50 * (δ * K) ^ 2 ≤ 1 / 2 * (δ / K) := by
    have : 50 * (δ * K) ^ 2 = 50 * δ * K ^ 3 * (δ / K) := by field_simp
    rw [this]; gcongr
    rw [le_div_iff₀ (by positivity)] at hδ1; linarith
  have h6 : ε * (1 + K) ≤ 1 / 2 * (δ / K) := by
    calc _ ≤ δ / (4 * K ^ 2) * (K + K) := by gcongr
      _ = _ := by field_simp; norm_num
  have h7 := mul_le_mul_of_nonneg_right (add_le_add h5 h6) (sq_nonneg q)
  linarith

/-- existence of a growing mode, constant model -/
theorem TrC.existC {ε K E0 : ℝ} {U0 : HR} (h : TrC P1 P2 k (s / η) (s ^ 2 / k ^ 2) ε K E0 U0) (L : LP F V r P1 P2) (hη : 0 < η) (hs : 0 < s)
    (hup : E1 P1 P2 k (s / η) (s ^ 2 / k ^ 2) U0 ≤ ε * E0) (hS : S1 P1 P2 k (s / η) (s ^ 2 / k ^ 2) U0 ≤ K * E0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / (100 * K ^ 3)) (hεt : ε ≤ δ / (4 * K ^ 2)) :
    ∃ γ : ℝ, (1 - δ) * s ≤ γ ∧ (γ : ℂ) ∉ (GcR F V k η).resolventSet := by
  have hk := h.T.hk
  have hσ := h.T.hσ
  have hκ := h.T.hκ
  have hK := h.T.hK
  have hK0 : 0 < K := by linarith
  have hE0 := h.T.hE0
  have hε := h.T.hε
  have hd2 : δ ≤ 1 / 100 := hδ1.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [one_le_pow₀ (n := 3) hK])
  have he2 : ε ≤ δ := hεt.trans (by
    rw [div_le_iff₀ (by positivity)]; nlinarith [one_le_pow₀ (n := 2) hK])
  set σ := s / η with hσd
  set κ := s ^ 2 / k ^ 2 with hκd
  set α : ℂ := (HR.p0 U0)⁻¹ with hα
  set u0 := α • U0 with hu0
  have hp : HR.p0 u0 = 1 := by rw [hu0, map_smul, hα, smul_eq_mul, inv_mul_cancel₀ h.T.p]
  set q := ‖α‖ * √E0 with hq
  have hq0 : 0 ≤ q := by positivity
  have hqq : q ^ 2 = ‖α‖ ^ 2 * E0 := by rw [hq, mul_pow, Real.sq_sqrt hE0.le]
  -- sizes of `u0`
  have hS1 : S1 P1 P2 k σ κ u0 = ‖α‖ ^ 2 * S1 P1 P2 k σ κ U0 := by
    rw [S1_sq, S1_sq, hu0]; simp only [map_smul, norm_smul, nk_sq, nk2_smul]; ring
  have hV1 : VtL P1 P2 u0 = ‖α‖ ^ 2 * VtL P1 P2 U0 := by
    rw [hu0]; unfold VtL Vs; simp only [map_smul, norm_smul]; ring
  have hEu : E1 P1 P2 k σ κ u0 = ‖α‖ ^ 2 * E1 P1 P2 k σ κ U0 := by
    have := ELv_expand (P1 := P1) (P2 := P2) (k := k) (κ := κ) h.T.w1.bm h.T.w2.bm α U0 0
    rw [add_zero, inner_zero_left, mul_zero, Complex.zero_re, mul_zero, add_zero] at this
    have z : ELv P1 P2 k (fun _ => σ) (fun _ => σ) κ 0 = 0 := by
      have h0 := EmL_self P1 P2 k h.T.w1.bm h.T.w2.bm κ 0
      rw [inner_zero_left] at h0; exact_mod_cast h0.symm
    rw [z, add_zero] at this; exact this
  have sU : √(S1 P1 P2 k σ κ u0) ≤ K * q := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [hS1, mul_pow, hqq]
    calc _ ≤ ‖α‖ ^ 2 * (K * E0) := by gcongr
      _ = K * (‖α‖ ^ 2 * E0) := by ring
      _ ≤ _ := by gcongr; nlinarith
  have vU : √(VtL P1 P2 u0 / σ) ≤ ε * q := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [hV1, mul_pow, hqq, div_le_iff₀ hσ]
    calc _ ≤ ‖α‖ ^ 2 * (ε ^ 2 * (σ * E0)) := by gcongr; exact h.V0
      _ = _ := by ring
  -- sizes of `Y`
  have sY : ∀ Y : HR, HR.p0 Y = 0 → 0 ≤ E1 P1 P2 k σ κ Y ∧ √(S1 P1 P2 k σ κ Y) ≤ √(E1 P1 P2 k σ κ Y) ∧ √(VtL P1 P2 Y / σ) ≤ ε * √(E1 P1 P2 k σ κ Y) := fun Y hY => by
    obtain ⟨a1, a2⟩ := ELv_nn (P1 := P1) (P2 := P2) (k := k) h.T.w1 h.T.w2 hσ.le hκ.le hY
    refine ⟨a1, Real.sqrt_le_sqrt a2, ?_⟩
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt a1, div_le_iff₀ hσ]
    exact (h.VY Y hY).trans (le_of_eq (by ring))
  have hYY : ∀ τ : ℝ, |τ - 1| ≤ δ → ∀ Y : HR, HR.p0 Y = 0 → ‖Gp P1 P2 k σ κ τ Y Y‖ ≤ (3 * δ + ε) * E1 P1 P2 k σ κ Y := fun τ hτ Y hY => by
    obtain ⟨a1, a2, a3⟩ := sY Y hY
    refine (Gp_le hσ hκ.le hτ (by linarith) Y Y).trans ?_
    calc _ ≤ 3 * δ * (√(E1 P1 P2 k σ κ Y) * √(E1 P1 P2 k σ κ Y)) + √(E1 P1 P2 k σ κ Y) * (ε * √(E1 P1 P2 k σ κ Y)) := by gcongr
      _ = (3 * δ + ε) * (√(E1 P1 P2 k σ κ Y) * √(E1 P1 P2 k σ κ Y)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt a1]
  have hτs : ∀ s', s' = (s' / s) * s := fun s' => by field_simp
  -- the constrained solution
  have main : ∀ τ : ℝ, |τ - 1| ≤ δ → ∀ U : HR, HR.p0 U = 1 → (∀ W, HR.p0 W = 0 → ⟪W, PcL P1 P2 k η ((τ * s : ℝ) : ℂ) U⟫ = 0) →
      |(⟪U, PcL P1 P2 k η ((τ * s : ℝ) : ℂ) U⟫).re - (E1 P1 P2 k σ κ u0 + ((τ - 1) * (σ * WtL P1 P2 u0) + (τ ^ 2 - 1) * (κ * NtL k u0)))| ≤ δ / K * q ^ 2 - ε * q ^ 2 := by
    intro τ hτ U hU hW
    set Y := U - u0 with hYd
    have hY : HR.p0 Y = 0 := by rw [hYd, map_sub, hU, hp, sub_self]
    have eU : U = u0 + Y := by rw [hYd]; abel
    obtain ⟨y0, y1, y2⟩ := sY Y hY
    set y := √(E1 P1 P2 k σ κ Y) with hy
    have hyy : y ^ 2 = E1 P1 P2 k σ κ Y := Real.sq_sqrt y0
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have r1 : ‖⟪Y, EmL P1 P2 k (fun _ => σ) (fun _ => σ) κ u0⟫‖ ≤ ε * (q * y) := by
      rw [hu0, map_smul, inner_smul_right, norm_mul]
      calc _ ≤ ‖α‖ * (ε * √E0 * y) := by gcongr; exact h.T.res Y hY
        _ = _ := by rw [hq]; ring
    have r2 : ‖Gp P1 P2 k σ κ τ Y u0‖ ≤ (3 * δ * K + ε) * (q * y) := by
      refine (Gp_le hσ hκ.le hτ (by linarith) Y u0).trans ?_
      calc _ ≤ 3 * δ * (y * (K * q)) + y * (ε * q) := by gcongr
        _ = _ := by ring
    have r3 : ‖Gp P1 P2 k σ κ τ u0 Y‖ ≤ (3 * δ * K + ε * K) * (q * y) := by
      refine (Gp_le hσ hκ.le hτ (by linarith) u0 Y).trans ?_
      calc _ ≤ 3 * δ * (K * q * y) + K * q * (ε * y) := by gcongr
        _ = _ := by ring
    have r4 := hYY τ hτ Y hY
    have z1 := hW Y hY
    have e1 : ⟪U, PcL P1 P2 k η ((τ * s : ℝ) : ℂ) U⟫ = ⟪u0, PcL P1 P2 k η ((τ * s : ℝ) : ℂ) u0⟫ + ⟪u0, PcL P1 P2 k η ((τ * s : ℝ) : ℂ) Y⟫ := by
      nth_rewrite 1 [eU]; rw [inner_add_left, z1, add_zero, eU, map_add, inner_add_right]
    have e2 : ⟪Y, PcL P1 P2 k η ((τ * s : ℝ) : ℂ) u0⟫ + ⟪Y, PcL P1 P2 k η ((τ * s : ℝ) : ℂ) Y⟫ = 0 := by
      rw [← inner_add_right, ← map_add, ← eU, z1]
    rw [PcL_Gp η s τ u0 u0, PcL_Gp η s τ Y u0, ← hσd, ← hκd] at e1
    rw [PcL_Gp, PcL_Gp, ← hσd, ← hκd] at e2
    have f1 := EmL_self P1 P2 k h.T.w1.bm h.T.w2.bm κ Y
    have f2 := EmL_self P1 P2 k h.T.w1.bm h.T.w2.bm κ u0
    have r1' : ‖⟪u0, EmL P1 P2 k (fun _ => σ) (fun _ => σ) κ Y⟫‖ ≤ ε * (q * y) := by
      rw [EmL_symm P1 P2 k h.T.w1.bm h.T.w2.bm κ u0 Y, RCLike.norm_conj]; exact r1
    rw [f1] at e2
    have g1 : y ^ 2 ≤ (3 * δ + ε) * y ^ 2 + (2 * ε + 3 * δ * K) * (q * y) := by
      have : ((ELv P1 P2 k (fun _ => σ) (fun _ => σ) κ Y : ℝ) : ℂ) = -(⟪Y, EmL P1 P2 k (fun _ => σ) (fun _ => σ) κ u0⟫ + Gp P1 P2 k σ κ τ Y u0 + Gp P1 P2 k σ κ τ Y Y) := by
        linear_combination e2
      have h3 := congrArg norm this
      rw [Complex.norm_real, Real.norm_of_nonneg y0, norm_neg] at h3
      have h4 := h3.le.trans ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
      rw [hyy]
      change ELv P1 P2 k (fun _ => σ) (fun _ => σ) κ Y ≤ _
      linarith
    have g2 := ex_arith hK hδ hδ1 hε hεt hq0 hy0 g1
    obtain ⟨v, hv1, hv2⟩ := Gp_self (P1 := P1) (P2 := P2) (k := k) (σ := σ) (κ := κ) τ u0
    have hv3 : ‖v‖ ≤ ε * K * q ^ 2 := by
      refine hv2.trans ?_
      have w1 : √(WtL P1 P2 u0) * √(VtL P1 P2 u0) ≤ √(S1 P1 P2 k σ κ u0) * √(VtL P1 P2 u0 / σ) := by
        have hW0 : 0 ≤ WtL P1 P2 u0 := by unfold WtL; positivity
        have hV0 : 0 ≤ VtL P1 P2 u0 := by unfold VtL; positivity
        rw [← Real.sqrt_mul hW0, ← Real.sqrt_mul (S1_nonneg hσ.le hκ.le u0)]
        apply Real.sqrt_le_sqrt
        have hS : σ * WtL P1 P2 u0 ≤ S1 P1 P2 k σ κ u0 := by
          rw [S1, SL_one]; have : 0 ≤ κ * NtL k u0 := mul_nonneg hκ.le (add_nonneg (nk2_nonneg _ _) (nk2_nonneg _ _)); linarith
        calc _ = σ * WtL P1 P2 u0 * (VtL P1 P2 u0 / σ) := by field_simp
          _ ≤ _ := by gcongr
      refine w1.trans ?_
      calc _ ≤ K * q * (ε * q) := by gcongr
        _ = _ := by ring
    rw [f2, hv1] at e1
    have e3 : (⟪U, PcL P1 P2 k η ((τ * s : ℝ) : ℂ) U⟫).re - (E1 P1 P2 k σ κ u0 + ((τ - 1) * (σ * WtL P1 P2 u0) + (τ ^ 2 - 1) * (κ * NtL k u0))) =
        (v + (⟪u0, EmL P1 P2 k (fun _ => σ) (fun _ => σ) κ Y⟫ + Gp P1 P2 k σ κ τ u0 Y)).re := by
      rw [e1]; simp only [Complex.add_re, Complex.ofReal_re]; ring
    rw [e3]
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    have := norm_add_le ⟪u0, EmL P1 P2 k (fun _ => σ) (fun _ => σ) κ Y⟫ (Gp P1 P2 k σ κ τ u0 Y)
    linarith
  have hSl : q ^ 2 / K ≤ S1 P1 P2 k σ κ u0 := by
    rw [hS1, hqq, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h.T.S (sq_nonneg _)
  have hSe : S1 P1 P2 k σ κ u0 = σ * WtL P1 P2 u0 + κ * NtL k u0 := SL_one u0
  have hW0 : 0 ≤ σ * WtL P1 P2 u0 := by unfold WtL; positivity
  have hN0 : 0 ≤ κ * NtL k u0 := mul_nonneg hκ.le (add_nonneg (nk2_nonneg _ _) (nk2_nonneg _ _))
  have hEl : -(ε * q ^ 2) ≤ E1 P1 P2 k σ κ u0 := by
    rw [hEu, hqq]; have := mul_le_mul_of_nonneg_left h.T.low (sq_nonneg ‖α‖)
    change _ ≤ ‖α‖ ^ 2 * ELv P1 P2 k (fun _ => σ) (fun _ => σ) κ U0; linarith
  have hEp : E1 P1 P2 k σ κ u0 ≤ ε * q ^ 2 := by
    rw [hEu, hqq]; have := mul_le_mul_of_nonneg_left hup (sq_nonneg ‖α‖); linarith
  have hSd := mul_le_mul_of_nonneg_left hSl hδ.le
  rw [hSe] at hSd
  have eK : δ * (q ^ 2 / K) = δ / K * q ^ 2 := by ring
  rw [eK] at hSd
  suffices hh : ∃ s' ∈ Icc ((1 - δ) * s) ((1 + δ) * s), (s' : ℂ) ∉ (GcR F V k η).resolventSet by
    obtain ⟨γ, hγ, hγ2⟩ := hh
    exact ⟨γ, hγ.1, hγ2⟩
  refine Tearing.existC L hk hη (mul_pos (by linarith) hs) (mul_le_mul_of_nonneg_right (by linarith) hs.le) (fun s' hs' => ?_)
    (fun U hU hW => ?_) (fun U hU hW => ?_)
  · have hτ : |s' / s - 1| ≤ δ := by
      rw [abs_le]; constructor
      · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hs]; exact hs'.1
      · rw [sub_le_iff_le_add, div_le_iff₀ hs]; linarith [hs'.2]
    obtain ⟨d, hd, hdY⟩ := line_coer P1 P2 hk hκ
    refine ⟨d / 2, by positivity, fun Y hY => ?_⟩
    rw [hτs s', PcL_Gp, ← hσd, ← hκd, EmL_self P1 P2 k h.T.w1.bm h.T.w2.bm]
    have a1 := hdY Y hY (fun _ => σ) (fun _ => σ) (fun _ _ => hσ.le) (fun _ _ => hσ.le)
    have a2 := hYY _ hτ Y hY
    have a3 := (sY Y hY).1
    have a4 := norm_sub_le_norm_add ((ELv P1 P2 k (fun _ => σ) (fun _ => σ) κ Y : ℝ) : ℂ) (Gp P1 P2 k σ κ (s' / s) Y Y)
    rw [Complex.norm_real, Real.norm_of_nonneg a3] at a4
    have a5 : (3 * δ + ε) * E1 P1 P2 k σ κ Y ≤ 1 / 2 * E1 P1 P2 k σ κ Y := by gcongr; linarith
    change (3 * δ + ε) * ELv P1 P2 k (fun _ => σ) (fun _ => σ) κ Y ≤ 1 / 2 * ELv P1 P2 k (fun _ => σ) (fun _ => σ) κ Y at a5
    linarith
  · have m := main (1 - δ) (by rw [abs_le]; constructor <;> linarith) U hU hW
    have m2 := (abs_le.1 m).2
    have c1 := mul_nonneg (show 0 ≤ δ - δ ^ 2 by nlinarith) hN0
    rw [show ((1 - δ) ^ 2 - 1 : ℝ) = -(δ + (δ - δ ^ 2)) by ring, show (1 - δ - 1 : ℝ) = -δ by ring] at m2
    linarith
  · have m := main (1 + δ) (by rw [abs_le]; constructor <;> linarith) U hU hW
    have m2 := (abs_le.1 m).1
    have c1 := mul_nonneg (show 0 ≤ δ + δ ^ 2 by positivity) hN0
    rw [show ((1 + δ) ^ 2 - 1 : ℝ) = (δ + (δ + δ ^ 2)) by ring, show (1 + δ - 1 : ℝ) = δ by ring] at m2
    linarith

end

end Tearing
