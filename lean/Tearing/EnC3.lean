import Tearing.EnC2

/-! # The perturbation of the operator caused by the diffusion of the profile -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

set_option maxHeartbeats 1000000 in
theorem NB_pert (hc : 0 < c) (hC : 1 ≤ C) {kb t0 C1 K : ℝ} (hkb : 0 < kb) (ht0 : 0 < t0) (hC1 : 0 < C1) (hK : 1 ≤ K)
    (hco : ∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ kb → ∀ ψ : H1,
      0 ≤ XC P k (t0 * k) C1 ψ ∧ ‖mnL (t0 * k) (H1.toL2 ψ)‖ ≤ K * √(k * XC P k (t0 * k) C1 ψ) ∧
      (∀ x, 0 ≤ x → ‖H1.f ψ x‖ ≤ K * √(XC P k (t0 * k) C1 ψ / k) * (1 + √x)) ∧
      ‖mulL P.V (H1.toL2 ψ)‖ ≤ K * √(XC P k (t0 * k) C1 ψ / k) ∧ nk2 k ψ ≤ K / k * XC P k (t0 * k) C1 ψ) :
    ∃ K', 0 < K' ∧ ∀ (P : Prof c C) (k S : ℝ) (m m' : ℝ → ℝ) (hm : C1b m m'), 0 < k → k ≤ kb → 0 ≤ S →
      (∀ x, 0 ≤ x → |m x| ≤ S * Real.exp (-(c * x))) → (∀ x, 0 ≤ x → |m' x| ≤ S * Real.exp (-(c * x))) → ∀ (y y' : H1) (z z' : H10),
      ‖NB P k (t0 * k) C1 (AO k m m' z) (BO k m m' y) y' z'‖ ≤ K' * S * √k * √(NN P k (t0 * k) C1 y z) * √(NN P k (t0 * k) C1 y' z') := by
  have hC0 : 0 < C := by linarith
  obtain ⟨Kw, hKw, hw⟩ := wt_L2 hc
  set Kq := (Kw + 1) * √K + kb * (Kw * √K) + K * Kw with hKq
  set Kr := Kw * K + √K + kb * (Kw * K) with hKr
  refine ⟨Kq + Kr + C1 * (√t0 * √kb) * K, by positivity, fun P k S m m' hm hk hkb' hS bm bm' y y' z z' => ?_⟩
  set a := t0 * k with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨x0, x1, x2, x3, x4⟩ := hco P k hk hkb' y
  obtain ⟨x0', x1', x2', x3', x4'⟩ := hco P k hk hkb' y'
  set X := XC P k a C1 y with hX
  set X' := XC P k a C1 y' with hX'
  have hz0 : 0 ≤ nk k (z:H1) := nk_nonneg _ _
  have hz0' : 0 ≤ nk k (z':H1) := nk_nonneg _ _
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hsk2 : √k ^ 2 = k := Real.sq_sqrt hk.le
  have hK0 : 0 < K := by linarith
  have hsK : 0 < √K := Real.sqrt_pos.2 hK0
  -- sup bounds
  have ex1 : ∀ x, 0 ≤ x → Real.exp (-(c * x)) ≤ 1 := fun x hx => Real.exp_le_one_iff.2 (by nlinarith)
  have sm : ∀ x > 0, |m x| ≤ S := fun x hx => (bm x hx.le).trans (mul_le_of_le_one_right hS (ex1 x hx.le))
  -- `y`-type quantities
  have dn : ∀ (Xq : ℝ) (u : H1), 0 ≤ Xq → nk2 k u ≤ K / k * Xq → nk k u ≤ √K * (√Xq / √k) := fun Xq u h0 h1 => by
    unfold nk
    calc _ ≤ √(K / k * Xq) := Real.sqrt_le_sqrt h1
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_div hK0.le]; ring
  have ny := dn X y x0 x4
  have ny' := dn X' y' x0' x4'
  rw [Real.sqrt_div x0] at x2 x3
  rw [Real.sqrt_div x0'] at x2' x3'
  rw [Real.sqrt_mul hk.le] at x1 x1'
  set R := √X / √k with hR
  set R' := √X' / √k with hR'
  have hR0 : 0 ≤ R := by positivity
  have hR0' : 0 ≤ R' := by positivity
  -- `z`-type
  have hzp : ∀ x, 0 ≤ x → ‖H1.f (z:H1) x‖ ≤ nk k (z:H1) * (1 + √x) := fun x hx => by
    refine (H10_le_sqrt k z hx).trans ?_
    have := Real.sqrt_nonneg x; nlinarith
  have g1 : ‖H1.toL2 (mulH hm (z:H1))‖ ≤ Kw * S * nk k (z:H1) := by rw [mulH_toL2]; exact hw _ _ _ _ hS hz0 hm.bm bm hzp
  have g2 : ‖H1.d (mulH hm (z:H1))‖ ≤ (Kw + 1) * S * nk k (z:H1) := by
    rw [mulH_dL2]
    refine (norm_add_le _ _).trans ?_
    have a1 := hw _ _ _ _ hS hz0 hm.bm' bm' hzp
    have a2 := mulL_norm_le hm.bm hS sm (H1.d (z:H1))
    have a3 := mul_le_mul_of_nonneg_left (d_le_nk k (z:H1)) hS
    linarith
  have g3 : ‖mulL m (H1.toL2 y)‖ ≤ Kw * S * (K * R) := hw _ _ _ _ hS (by positivity) hm.bm bm x2
  have g4 : ‖mulL m' (H1.toL2 y)‖ ≤ Kw * S * (K * R) := hw _ _ _ _ hS (by positivity) hm.bm' bm' x2
  have g5 : ‖mulL m (H1.d y)‖ ≤ S * (√K * R) := (mulL_norm_le hm.bm hS sm _).trans (by gcongr; exact (d_le_nk k y).trans ny)
  -- the flux part
  have p1 : ‖Qs P k (AO k m m' z) y'‖ ≤ Kq * S * √k * (nk k (z:H1) * √X') := by
    have e : Qs P k (AO k m m' z) y' = (k:ℂ) * Qs P k (mulH hm (z:H1)) y' := by
      have : AO k m m' z = (k:ℂ) • mulH hm (z:H1) := by
        simp only [AO, smul_apply, ContinuousLinearMap.comp_apply]; rw [mH_eq hm]; rfl
      rw [this]; simp only [Qs, ipk, map_smul, inner_smul_right]; ring
    have b1 : ‖Qs P k (mulH hm (z:H1)) y'‖ ≤ Kq * S * nk k (z:H1) * R' := by
      unfold Qs ipk
      rw [← mulL_symm P.bddV]
      have c1 := norm_inner_le_norm (𝕜 := ℂ) (H1.d y') (H1.d (mulH hm (z:H1)))
      have c2 := norm_inner_le_norm (𝕜 := ℂ) (H1.toL2 y') (H1.toL2 (mulH hm (z:H1)))
      have c3 := norm_inner_le_norm (𝕜 := ℂ) (mulL P.V (H1.toL2 y')) (H1.toL2 (mulH hm (z:H1)))
      have d1 := (d_le_nk k y').trans ny'
      have d2 := (L2_le_nk hk y').trans ny'
      calc _ ≤ ‖H1.d y'‖ * ‖H1.d (mulH hm (z:H1))‖ + k ^ 2 * (‖H1.toL2 y'‖ * ‖H1.toL2 (mulH hm (z:H1))‖) + ‖mulL P.V (H1.toL2 y')‖ * ‖H1.toL2 (mulH hm (z:H1))‖ := by
            refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add c1 ?_)) c3)
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]; gcongr
        _ = ‖H1.d y'‖ * ‖H1.d (mulH hm (z:H1))‖ + k * ((k * ‖H1.toL2 y'‖) * ‖H1.toL2 (mulH hm (z:H1))‖) + ‖mulL P.V (H1.toL2 y')‖ * ‖H1.toL2 (mulH hm (z:H1))‖ := by ring
        _ ≤ (√K * R') * ((Kw + 1) * S * nk k (z:H1)) + kb * ((√K * R') * (Kw * S * nk k (z:H1))) + (K * R') * (Kw * S * nk k (z:H1)) := by gcongr
        _ = _ := by rw [hKq]; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    calc _ ≤ k * (Kq * S * nk k (z:H1) * R') := by gcongr
      _ = _ := by rw [hR']; nth_rw 1 [← hsk2]; field_simp
  -- the velocity part
  have p2 : ‖ipk k (BO k m m' y : H1) z'‖ ≤ Kr * S * √k * (√X * nk k (z':H1)) := by
    rw [ipk_BO hk]
    have c1 := norm_inner_le_norm (𝕜 := ℂ) (H1.d (z':H1)) (mulL m' (H1.toL2 y) - mulL m (H1.d y))
    have c2 := norm_inner_le_norm (𝕜 := ℂ) (H1.toL2 (z':H1)) (mulL m (H1.toL2 y))
    have c3 := norm_sub_le (mulL m' (H1.toL2 y)) (mulL m (H1.d y))
    have d1 := d_le_nk k (z':H1)
    have d2 := L2_le_nk hk (z':H1)
    calc _ ≤ k * (‖H1.d (z':H1)‖ * (‖mulL m' (H1.toL2 y)‖ + ‖mulL m (H1.d y)‖)) + k ^ 3 * (‖H1.toL2 (z':H1)‖ * ‖mulL m (H1.toL2 y)‖) := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]; gcongr; exact c1.trans (by gcongr)
          · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]; gcongr
      _ = k * (‖H1.d (z':H1)‖ * (‖mulL m' (H1.toL2 y)‖ + ‖mulL m (H1.d y)‖) + k * ((k * ‖H1.toL2 (z':H1)‖) * ‖mulL m (H1.toL2 y)‖)) := by ring
      _ ≤ k * (nk k (z':H1) * (Kw * S * (K * R) + S * (√K * R)) + kb * (nk k (z':H1) * (Kw * S * (K * R)))) := by gcongr
      _ = Kr * S * (k * R) * nk k (z':H1) := by rw [hKr]; ring
      _ = _ := by rw [hR]; nth_rw 1 [← hsk2]; field_simp
  -- the mean
  have hsa : 0 ≤ √a := Real.sqrt_nonneg _
  have p3 : ‖((C1 / k : ℝ) : ℂ) * (mnL a (H1.toL2 (AO k m m' z)) * conj (mnL a (H1.toL2 y')))‖ ≤ C1 * (√t0 * √kb) * K * S * √k * (nk k (z:H1) * √X') := by
    have e : mnL a (H1.toL2 (AO k m m' z)) = (k:ℂ) * mnL a (H1.toL2 (mulH hm (z:H1))) := by
      have : AO k m m' z = (k:ℂ) • mulH hm (z:H1) := by
        simp only [AO, smul_apply, ContinuousLinearMap.comp_apply]; rw [mH_eq hm]; rfl
      rw [this, map_smul, map_smul]; rfl
    have m1 : ‖mnL a (H1.toL2 (mulH hm (z:H1)))‖ ≤ S * (√a * nk k (z:H1)) := by
      have := mnL_pt ha0 (mulH hm (z:H1)) 0 (G := S * (√a * nk k (z:H1))) fun x hx hxa => by
        rw [sub_zero, mulH_f _ _ hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        · exact (bm x hx).trans (mul_le_of_le_one_right hS (ex1 x hx))
        · exact (H10_le_sqrt k z hx).trans (by gcongr)
      rwa [sub_zero] at this
    have ea : √a = √t0 * √k := Real.sqrt_mul ht0.le _
    rw [e, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk.le, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ C1 / k * (k * (S * (√a * nk k (z:H1))) * (K * (√k * √X'))) := by gcongr
      _ = C1 * (√t0 * √k) * K * S * √k * (nk k (z:H1) * √X') := by rw [ea]; field_simp
      _ ≤ _ := by gcongr
  -- assembling
  have hNN : NN P k a C1 y z = X + nk2 k (z:H1) := rfl
  have hNN' : NN P k a C1 y' z' = X' + nk2 k (z':H1) := rfl
  have hZ := nk2_nonneg k (z:H1); have hZ' := nk2_nonneg k (z':H1)
  have r1 : √X ≤ √(NN P k a C1 y z) := Real.sqrt_le_sqrt (by rw [hNN]; linarith)
  have r1' : √X' ≤ √(NN P k a C1 y' z') := Real.sqrt_le_sqrt (by rw [hNN']; linarith)
  have r2 : nk k (z:H1) ≤ √(NN P k a C1 y z) := Real.sqrt_le_sqrt (by rw [hNN]; linarith)
  have r2' : nk k (z':H1) ≤ √(NN P k a C1 y' z') := Real.sqrt_le_sqrt (by rw [hNN']; linarith)
  set N := √(NN P k a C1 y z); set N' := √(NN P k a C1 y' z')
  have s1 : nk k (z:H1) * √X' ≤ N * N' := by gcongr
  have s2 : √X * nk k (z':H1) ≤ N * N' := by gcongr
  have hKq0 : 0 ≤ Kq := by positivity
  have hKr0 : 0 ≤ Kr := by positivity
  unfold NB
  calc _ ≤ ‖Qs P k (AO k m m' z) y'‖ + ‖ipk k (BO k m m' y : H1) z'‖ + ‖((C1 / k : ℝ) : ℂ) * (mnL a (H1.toL2 (AO k m m' z)) * conj (mnL a (H1.toL2 y')))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ Kq * S * √k * (N * N') + Kr * S * √k * (N * N') + C1 * (√t0 * √kb) * K * S * √k * (N * N') := by
        refine add_le_add (add_le_add (p1.trans ?_) (p2.trans ?_)) (p3.trans ?_) <;> gcongr
    _ = _ := by ring

end

end Tearing
