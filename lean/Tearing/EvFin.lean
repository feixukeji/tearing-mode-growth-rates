import Tearing.EvEn
import Tearing.HeatO

/-! # Growth of the deviation from the frozen mode -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem NB_add (P : Prof c C) (k a C1 : ℝ) (y y2 y' : H1) (z z2 z' : H10) : NB P k a C1 (y + y2) (z + z2) y' z' = NB P k a C1 y z y' z' + NB P k a C1 y2 z2 y' z' := by
  unfold NB Qs ipk; simp only [map_add, Submodule.coe_add, inner_add_right]; ring
theorem NB_smul (P : Prof c C) (k a C1 : ℝ) (r : ℂ) (y y' : H1) (z z' : H10) : NB P k a C1 (r • y) (r • z) y' z' = r * NB P k a C1 y z y' z' := by
  unfold NB Qs ipk; simp only [map_smul, Submodule.coe_smul, inner_smul_right, smul_eq_mul]; ring

theorem AO_lin {m m' n n' : ℝ → ℝ} (h : C1b m m') (h' : C1b n n') (k : ℝ) : AO k m m' = AO k n n' + AO k (fun x => m x + (-1) * n x) (fun x => m' x + (-1) * n' x) := by
  unfold AO; rw [mH_lin h h', Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  ext1 v; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_add, smul_neg]; abel
theorem BO_lin {m m' n n' : ℝ → ℝ} (h : C1b m m') (h' : C1b n n') (k : ℝ) : BO k m m' = BO k n n' + BO k (fun x => m x + (-1) * n x) (fun x => m' x + (-1) * n' x) := by
  unfold BO; rw [mulL_lin h.bm h'.bm, mulL_lin h.bm' h'.bm', Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_one_smul]
  ext1 v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply, sub_apply, smul_add, smul_neg, map_add, map_sub, map_neg, smul_sub, neg_smul]; abel

set_option maxHeartbeats 1000000 in
/-- energy inequality for the deviation `Y = U - e^{γt}U₀` (one instant) -/
theorem dev_ineq (P : Prof c C) {k η a Cb K1 K2 S e γ : ℝ} (hk : 0 < k) (hK2 : 0 < K2) (hS : 0 ≤ S) (he : 0 ≤ e)
    (hnn : ∀ y z, 0 ≤ NN P k a Cb y z)
    (h1 : ∀ (w : H1) (z : H10), (NB P k a Cb (-((η:ℂ) • w) + AO k P.F P.F1 z) (BO k P.F P.F1 (LN k w)) (LN k w) z).re ≤ K1 * k ^ 2 * NN P k a Cb (LN k w) z)
    {m m' : ℝ → ℝ} (hm : C1b m m')
    (h2 : ∀ (y y' : H1) (z z' : H10), ‖NB P k a Cb (AO k (fun x => m x + (-1) * P.F x) (fun x => m' x + (-1) * P.F1 x) z) (BO k (fun x => m x + (-1) * P.F x) (fun x => m' x + (-1) * P.F1 x) y) y' z'‖ ≤ K2 * S * √k * √(NN P k a Cb y z) * √(NN P k a Cb y' z'))
    (w w0 : H1) (z z0 : H10) (e1 : -((η:ℂ) • w0) + AO k P.F P.F1 z0 = (γ:ℂ) • LN k w0) (e2 : BO k P.F P.F1 (LN k w0) = (γ:ℂ) • z0) :
    2 * (NB P k a Cb (-((η:ℂ) • w) + AO k m m' z - ((γ * e : ℝ) : ℂ) • LN k w0) (BO k m m' (LN k w) - ((γ * e : ℝ) : ℂ) • z0) (LN k w - (e:ℂ) • LN k w0) (z - (e:ℂ) • z0)).re ≤
      (2 * K1 * k ^ 2 + 2 * (K2 * S * √k) + k ^ 2) * NN P k a Cb (LN k w - (e:ℂ) • LN k w0) (z - (e:ℂ) • z0) + (K2 * S) ^ 2 * NN P k a Cb (LN k w0) z0 / k * e ^ 2 := by
  set Y := LN k w - (e:ℂ) • LN k w0 with hY
  set Z := z - (e:ℂ) • z0 with hZ
  have hYw : Y = LN k (w - (e:ℂ) • w0) := by rw [map_sub, map_smul]
  set mm : ℝ → ℝ := fun x => m x + (-1) * P.F x
  set mm' : ℝ → ℝ := fun x => m' x + (-1) * P.F1 x
  have f1 : -((η:ℂ) • w) + AO k m m' z - ((γ * e : ℝ) : ℂ) • LN k w0 = (-((η:ℂ) • (w - (e:ℂ) • w0)) + AO k P.F P.F1 Z) + (AO k mm mm' Z + (e:ℂ) • AO k mm mm' z0) := by
    have : ((γ * e : ℝ) : ℂ) • LN k w0 = (e:ℂ) • (-((η:ℂ) • w0) + AO k P.F P.F1 z0) := by rw [e1, smul_smul]; congr 1; push_cast; ring
    rw [this, AO_lin hm P.C1F k, hZ]
    simp only [add_apply, map_sub, map_smul, smul_sub, smul_add, smul_neg, smul_smul]
    rw [mul_comm (e:ℂ) (η:ℂ)]; abel
  have f2 : BO k m m' (LN k w) - ((γ * e : ℝ) : ℂ) • z0 = BO k P.F P.F1 Y + (BO k mm mm' Y + (e:ℂ) • BO k mm mm' (LN k w0)) := by
    have : ((γ * e : ℝ) : ℂ) • z0 = (e:ℂ) • BO k P.F P.F1 (LN k w0) := by rw [e2, smul_smul]; congr 1; push_cast; ring
    rw [this, BO_lin hm P.C1F k, hY]
    simp only [add_apply, map_sub, map_smul]; abel
  rw [f1, f2, NB_add, NB_add, NB_smul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul]
  set E := NN P k a Cb Y Z with hE
  set N0 := NN P k a Cb (LN k w0) z0 with hN0
  have hE0 : 0 ≤ E := hnn _ _
  have hN00 : 0 ≤ N0 := hnn _ _
  have g1 := h1 (w - (e:ℂ) • w0) Z
  rw [← hYw, ← hE] at g1
  have g2 := (Complex.re_le_norm _).trans (h2 Y Y Z Z)
  have g3 := (Complex.re_le_norm _).trans (h2 (LN k w0) Y z0 Z)
  rw [← hE] at g2 g3
  rw [← hN0] at g3
  have hsE := Real.sq_sqrt hE0; have hsN := Real.sq_sqrt hN00
  have hsk := Real.sq_sqrt hk.le
  have g3' := mul_le_mul_of_nonneg_left g3 he
  have g4 : 2 * (e * (K2 * S * √k * √N0 * √E)) ≤ k ^ 2 * E + (K2 * S) ^ 2 * N0 / k * e ^ 2 := by
    have : 0 ≤ (k * √E - K2 * S * √k * √N0 * e / k) ^ 2 := sq_nonneg _
    have e3 : (k * √E - K2 * S * √k * √N0 * e / k) ^ 2 = k ^ 2 * (√E ^ 2) - 2 * (e * (K2 * S * √k * √N0 * √E)) + (K2 * S) ^ 2 * (√k ^ 2) * (√N0 ^ 2) * e ^ 2 / k ^ 2 := by field_simp; ring
    rw [e3, hsE, hsN, hsk] at this
    have e4 : (K2 * S) ^ 2 * k * N0 * e ^ 2 / k ^ 2 = (K2 * S) ^ 2 * N0 / k * e ^ 2 := by field_simp
    rw [e4] at this; linarith
  have g5 : K2 * S * √k * √E * √E = K2 * S * √k * E := by rw [mul_assoc _ (√E), ← pow_two, hsE]
  rw [g5] at g2
  linarith

end

end Tearing
