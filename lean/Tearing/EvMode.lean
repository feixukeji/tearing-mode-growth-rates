import Tearing.EvFin
import Tearing.EigU

/-! # Theorem C: a solution close to the frozen mode -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

namespace HypN
variable {F : ℝ → ℝ} {B : ℝ} (h : HypN F B)
include h

set_option maxHeartbeats 1000000 in
theorem mode_ex {C1 C2 ε : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (hε : 0 < ε) : ∃ K s0 d0 : ℝ, 0 < K ∧ 0 < s0 ∧ 0 < d0 ∧
    ∀ k η T : ℝ, 0 < k → k ≤ 1 → 0 < η → k ^ 4 ≤ C1 * η → η ≤ C2 * k ^ 4 → η ≤ d0 * k → 0 ≤ T → η * T ≤ s0 → √k * k ^ 2 * T ≤ 1 →
      ∃ (γ : ℝ) (y w : ℝ → H1) (z : ℝ → H10), 0 < γ ∧
        |γ - growth (Gc F (Vof F) k η)| ≤ ε * ((k * deriv F 0) ^ (2/3:ℝ) * η ^ (1/3:ℝ)) ∧
        (∀ t, 0 ≤ t → y t = LN k (w t)) ∧ ContinuousOn w (Ici 0) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt y (-((η:ℂ) • w t) + AO k (heat (η * t) F) (heat (η * t) (deriv F)) (z t)) (Ici 0) t) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt z (BO k (heat (η * t) F) (heat (η * t) (deriv F)) (y t)) (Ici 0) t) ∧
        ContinuousOn (fun t => (-((η:ℂ) • w t) + AO k (heat (η * t) F) (heat (η * t) (deriv F)) (z t), BO k (heat (η * t) F) (heat (η * t) (deriv F)) (y t))) (Ici 0) ∧
        0 < ph2 k (y 0) (z 0) ∧ ∀ t ∈ Icc 0 T, ph2 k (y t - (Real.exp (γ * t) : ℂ) • y 0) (z t - (Real.exp (γ * t) : ℂ) • z 0) ≤
          K * k ^ 7 * t ^ 3 * Real.exp (K * k ^ 2 * t) * Real.exp (γ * t) ^ 2 * ph2 k (y 0) (z 0) := by
  obtain ⟨c, C, s0, hc, hC, hs0, hs01, hP⟩ := h.heat_prof
  obtain ⟨P, p1, p2, p3, -, pb, -, -⟩ := hP 0 le_rfl hs0.le
  have e0 : ∀ f, heat 0 f = f := fun f => funext fun x => heat_np le_rfl f x
  rw [e0] at p1 p2 p3
  have pb : P.b = deriv F 0 := by rw [mul_zero] at pb; have := abs_nonpos_iff.1 pb; linarith
  obtain ⟨t0, ht0, Cb, hCb, K, hK, -, hco⟩ := XC_coer hc hC 1 one_pos
  obtain ⟨K1, hK1, hdi⟩ := NB_diss hc hC one_pos ht0 hCb hK hC2 hco
  obtain ⟨K2, hK2, hpe⟩ := NB_pert hc hC one_pos ht0 hCb hK hco
  obtain ⟨Ks, d0, hKs, hd0, hst⟩ := start_vec hc hC hC1 hC2 ht0 hCb hε
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  set Ka := 2 * K1 + 2 * (K2 * C * C2) + 1 with hKa
  set Kz := (K + 1) * ((K2 * C * C2) ^ 2 * Ks) with hKz
  have hKa0 : 0 < Ka := by positivity
  have hKz0 : 0 < Kz := by positivity
  refine ⟨Ka + Kz, s0, d0, by positivity, hs0, hd0, fun k η T hk hk1 hη hk4 hη4 hηk hT hηT hkT => ?_⟩
  obtain ⟨γ, w0, z0, g0, g1, g2, g3, g4, g5⟩ := hst P k η hk hη hk4 hη4 hηk
  rw [p1, p3, pb] at g1
  obtain ⟨y, w, z, r1, r2, r3, r4, r5, r6, r7⟩ := h.evol hk hη w0 z0
  have hy0 : y 0 = LN k w0 := by rw [r3 0 le_rfl, r1]
  refine ⟨γ, y, w, z, g0, g1, r3, r4, r5, r6, r7, by rw [hy0, r2]; exact g4, ?_⟩
  rw [hy0, r2]
  set a := t0 * k with ha
  set N0 := NN P k a Cb (LN k w0) z0 with hN0
  have hnn : ∀ y z, 0 ≤ NN P k a Cb y z := fun y z => add_nonneg (hco P k hk hk1 y).1 (nk2_nonneg _ _)
  have hN00 : 0 ≤ N0 := hnn _ _
  have hC1b : ∀ s, C1b (heat s F) (heat s (deriv F)) := fun s => by
    obtain ⟨c, A, hc, hc1, hA, b0, b1, -⟩ := h.bounds
    have ex1 : ∀ x : ℝ, Real.exp (-(c * |x|)) ≤ 1 := fun x => Real.exp_le_one_iff.2 (by have := mul_nonneg hc.le (abs_nonneg x); linarith)
    exact heat_C1b h.d1 h.s1.continuous b0 (fun x => (b1 x).trans (mul_le_of_le_one_right (by linarith) (ex1 x))) s
  set E : ℝ → ℝ := fun t => NN P k a Cb (y t - (Real.exp (γ * t) : ℂ) • LN k w0) (z t - (Real.exp (γ * t) : ℂ) • z0) with hE
  -- derivatives
  have dexp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((Real.exp (γ * t) : ℝ) : ℂ)) ((γ * Real.exp (γ * t) : ℝ) : ℂ) t := fun t => by
    have := ((hasDerivAt_id t).const_mul γ).exp
    exact (this.congr_deriv (by simp; ring)).ofReal_comp
  have dY : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => y t - (Real.exp (γ * t) : ℂ) • LN k w0) (-((η:ℂ) • w t) + AO k (heat (η * t) F) (heat (η * t) (deriv F)) (z t) - ((γ * Real.exp (γ * t) : ℝ) : ℂ) • LN k w0) (Ici 0) t := fun t ht =>
    (r5 t ht).sub ((dexp t).hasDerivWithinAt.smul_const _)
  have dZ : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => z t - (Real.exp (γ * t) : ℂ) • z0) (BO k (heat (η * t) F) (heat (η * t) (deriv F)) (y t) - ((γ * Real.exp (γ * t) : ℝ) : ℂ) • z0) (Ici 0) t := fun t ht =>
    (r6 t ht).sub ((dexp t).hasDerivWithinAt.smul_const _)
  have dE := fun t ht => NN_deriv P k a Cb (dY t ht) (dZ t ht)
  have hE0 : E 0 = 0 := by
    simp only [hE, hy0, r2, mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul, sub_self]
    have := NB_self P k a Cb 0 0
    have h2 : NB P k a Cb 0 0 0 0 = 0 := by unfold NB Qs ipk; simp
    rw [h2] at this; exact_mod_cast this.symm
  set b := (K2 * (C * η)) ^ 2 * N0 / k with hb
  have hb0 : 0 ≤ b := by positivity
  set α := Ka * k ^ 2 with hα
  have hα0 : 0 ≤ α := by positivity
  have hG := gron (E := E) (γ := γ) hT hα0 hb0 g0.le hE0 (fun t ht => ((dE t ht.1).continuousWithinAt).mono fun s hs => hs.1)
    (fun t ht => (dE t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)) fun t ht => by
      have hS : 0 ≤ C * (η * t) := by have := ht.1; positivity
      obtain ⟨-, -, -, -, -, -, d1, d2⟩ := hP (η * t) (by have := ht.1; positivity) ((mul_le_mul_of_nonneg_left ht.2.le hη.le).trans hηT)
      have hm := hC1b (η * t)
      have hl := hm.lin P.C1F (-1)
      have key := dev_ineq P (η := η) (a := a) (Cb := Cb) (K1 := K1) (K2 := K2) (S := C * (η * t)) (e := Real.exp (γ * t)) (γ := γ) hk hK2 hS (Real.exp_pos _).le hnn (hdi P k η hk hk1 hη hη4) hm
        (hpe P k _ _ _ hl hk hk1 hS (fun x hx => by rw [p1, neg_one_mul, ← sub_eq_add_neg]; exact d1 x hx) (fun x hx => by rw [p2, neg_one_mul, ← sub_eq_add_neg]; exact d2 x hx)) (w t) w0 (z t) z0 g2 g3
      rw [← r3 t ht.1.le] at key
      refine key.trans ?_
      have hEt : 0 ≤ E t := hnn _ _
      have q1 : 2 * K1 * k ^ 2 + 2 * (K2 * (C * (η * t)) * √k) + k ^ 2 ≤ α := by
        have : K2 * (C * (η * t)) * √k ≤ K2 * C * C2 * k ^ 2 := by
          calc _ ≤ K2 * (C * ((C2 * k ^ 4) * T)) * √k := by have := ht.1; have := ht.2.le; gcongr
            _ = K2 * C * C2 * k ^ 2 * (√k * k ^ 2 * T) := by ring
            _ ≤ K2 * C * C2 * k ^ 2 * 1 := by gcongr
            _ = _ := by ring
        rw [hα, hKa]; linarith
      have q2 : (K2 * (C * (η * t))) ^ 2 * N0 / k * Real.exp (γ * t) ^ 2 = b * t ^ 2 * Real.exp (2 * γ * t) := by
        rw [← Real.exp_nat_mul]; push_cast; rw [show 2 * (γ * t) = 2 * γ * t by ring, hb]; ring
      rw [q2]; gcongr
  intro t ht
  have ht0' := ht.1
  have hEt : 0 ≤ E t := hnn _ _
  have m1 := hG t ht
  set Y := y t - (Real.exp (γ * t) : ℂ) • LN k w0 with hYd
  set Z := z t - (Real.exp (γ * t) : ℂ) • z0 with hZd
  have hEd : E t = XC P k a Cb Y + nk2 k (Z:H1) := rfl
  obtain ⟨x0, -, -, -, x4⟩ := hco P k hk hk1 Y
  have m2 : ph2 k Y Z ≤ (K + 1) / k * E t := by
    unfold ph2
    have n1 := nk2_nonneg k (Z:H1)
    have n2 : nk2 k (Z:H1) ≤ 1 / k * nk2 k (Z:H1) := le_mul_of_one_le_left n1 ((one_le_div hk).2 hk1)
    calc _ ≤ K / k * XC P k a Cb Y + 1 / k * nk2 k (Z:H1) := add_le_add x4 n2
      _ ≤ (K + 1) / k * XC P k a Cb Y + (K + 1) / k * nk2 k (Z:H1) := by gcongr <;> linarith
      _ = _ := by rw [hEd]; ring
  have m3 : b ≤ (K2 * C * C2) ^ 2 * Ks * k ^ 8 * ph2 k (LN k w0) z0 := by
    have : 0 < ph2 k (LN k w0) z0 := g4
    calc b ≤ (K2 * (C * (C2 * k ^ 4))) ^ 2 * (Ks * k * ph2 k (LN k w0) z0) / k := by rw [hb]; gcongr
      _ = _ := by field_simp
  have hph : 0 < ph2 k (LN k w0) z0 := g4
  have m4 : Real.exp ((α + 2 * γ) * t) ≤ Real.exp ((Ka + Kz) * k ^ 2 * t) * Real.exp (γ * t) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    push_cast; rw [hα]
    have : 0 ≤ Kz * k ^ 2 * t := by positivity
    nlinarith
  calc ph2 k Y Z ≤ (K + 1) / k * (((K2 * C * C2) ^ 2 * Ks * k ^ 8 * ph2 k (LN k w0) z0) * t ^ 3 * (Real.exp ((Ka + Kz) * k ^ 2 * t) * Real.exp (γ * t) ^ 2)) := by
        refine m2.trans ?_; gcongr; refine m1.trans ?_; gcongr
    _ = Kz * k ^ 7 * t ^ 3 * Real.exp ((Ka + Kz) * k ^ 2 * t) * Real.exp (γ * t) ^ 2 * ph2 k (LN k w0) z0 := by rw [hKz]; field_simp
    _ ≤ _ := by gcongr; linarith

end HypN

end

end Tearing
