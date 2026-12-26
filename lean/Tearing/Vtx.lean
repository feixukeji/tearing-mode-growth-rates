import Tearing.Vtw

/-! # Theorem E for constant resistivity: the growth rate -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem Wt_c : Wt (fun _ => 1) (fun _ => 0) 0 where
  b1 := bdd_const 1
  b2 := bdd_const 0
  n1 _ _ := zero_le_one
  n2 _ _ := le_rfl
  l2 _ _ := le_rfl
  s1 _ _ := by simp
  s2 _ _ := by rw [zero_mul, add_zero]; exact Real.one_le_sqrt.2 (by norm_num)

variable {c C : ℝ} (P : Prof c C) {k : ℝ} (hk : 0 < k)

/-- the energy form of the constant-resistivity pencil at `s = Rη/δ` -/
def Fc (k δ τ R : ℝ) : HV →L[ℂ] HV := EmV P k (fun _ => R / δ) ((R / δ) ^ 2 * P.b ^ 2 * δ ^ 5 * τ) (R / δ * (P.b ^ 2 * δ ^ 6))
/-- its norm -/
def Nc (k δ τ R : ℝ) (U : HV) : ℝ := NVv P k (fun _ => R / δ) ((R / δ) ^ 2 * P.b ^ 2 * δ ^ 5 * τ) (R / δ * (P.b ^ 2 * δ ^ 6)) U
theorem Fc_def (k δ τ R : ℝ) : Fc P k δ τ R = EmV P k (fun _ => R / δ) ((R / δ) ^ 2 * P.b ^ 2 * δ ^ 5 * τ) (R / δ * (P.b ^ 2 * δ ^ 6)) := rfl

theorem vis_c {R1 : ℝ} (hR1 : 0 < R1) : ∃ K, 0 < K ∧ ∀ (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (τ R : ℝ), 0 ≤ τ → 0 < R → R ≤ R1 →
      |(⟪UV P hk hδ hδ1, Fc P k δ τ R (UV P hk hδ hδ1)⟫).re - (-P.D k + R * Cv)| ≤ K * (δ + τ) ∧
      (∀ W, HV.p0 W = 0 → ‖⟪W, Fc P k δ τ R (UV P hk hδ hδ1)⟫‖ ≤ K * (√δ + √τ) * Nc P k δ τ R W) ∧
      ∀ U : HV, ‖HV.p0 U‖ ^ 2 * (-P.D k + R * Cv - K * (δ + τ)) + 1 / 2 * Nc P k δ τ R (U - HV.p0 U • UV P hk hδ hδ1) ^ 2 ≤ (⟪U, Fc P k δ τ R U⟫).re := by
  obtain ⟨K, hK, h⟩ := vis_main P hk (A := 0) le_rfl hR1
  exact ⟨K, hK, fun δ hδ hδ1 τ R hτ hR hR' => h _ _ Wt_c δ hδ hδ1 τ R hτ hR hR' (fun _ => R / δ) _ _ (by funext x; ring) rfl rfl⟩

/-- the perturbation `∫ V ψ_U w̄_W` -/
theorem pert_c {σ κ μ : ℝ} (hσ : 0 < σ) (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) {KV : ℝ} (hKV : 0 ≤ KV)
    (hV : ∀ U : HH, ‖Vψ P U‖ ≤ KV * (‖HH.p0 U‖ + √(Qr P k (HH.p1 U - HH.p0 U • P.e k)))) (hk : 0 < k) :
    (∀ W : HV, ‖wL P (HV.j W)‖ ≤ NVv P k (fun _ => σ) κ μ W / √σ) ∧
    (∀ U : HV, ‖Vψ P (HV.j U)‖ ≤ KV * (‖HV.p0 U‖ + NVv P k (fun _ => σ) κ μ U)) := by
  have hs : 0 < √σ := Real.sqrt_pos.2 hσ
  constructor
  · intro W
    obtain ⟨n1, n2, n3, n4, n5⟩ := NVv_parts P hk (fun _ _ => hσ.le) hκ hμ W
    rw [wq_const] at n5
    rw [le_div_iff₀ hs]
    have h0 : 0 ≤ NVv P k (fun _ => σ) κ μ W := Real.sqrt_nonneg _
    apply le_of_sq_le_sq _ h0
    rw [mul_pow, Real.sq_sqrt hσ.le]; linarith
  · intro U
    obtain ⟨n1, n2, n3, n4, n5⟩ := NVv_parts P hk (fun _ _ => hσ.le) hκ hμ U
    refine (hV (HV.j U)).trans ?_
    have : √(Qr P k (HH.p1 (HV.j U) - HH.p0 (HV.j U) • P.e k)) ≤ NVv P k (fun _ => σ) κ μ U := by
      apply Real.sqrt_le_sqrt; linarith
    rw [HV.p0_apply]; gcongr

include hk in
set_option maxHeartbeats 1000000 in
/-- the scalar function of the constant-resistivity pencil near `s ~ η/δ_v` -/
theorem scal_c {Ra R1 : ℝ} (hRa : 0 < Ra) (hR1 : 0 < R1) : ∃ K, 0 < K ∧ ∀ (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1) (τ R : ℝ), 0 < τ → τ ≤ 1 → Ra ≤ R → R ≤ R1 →
    K * √δ ≤ 1 → ∀ T : HV →L[ℂ] HV, (∀ U W, ⟪W, T U⟫ = ⟪W, Fc P k δ τ R U⟫ + ⟪wL P (HV.j W), Vψ P (HV.j U)⟫) →
      (∀ U, HV.p0 U = 0 → 1 / 2 * Nc P k δ τ R U ^ 2 ≤ ‖⟪U, T U⟫‖) ∧
      ∀ U, HV.p0 U = 1 → (∀ W, HV.p0 W = 0 → ⟪W, T U⟫ = 0) → |(⟪U, T U⟫).re - (-P.D k + R * Cv)| ≤ K * (√δ + √τ) := by
  obtain ⟨K1, hK1, h1⟩ := vis_c P hk hR1
  obtain ⟨KV, hKV, hV⟩ := Vψ_bd P hk
  have hb := P.b_pos
  have hCv := Cv_pos
  set a := KV / √Ra with ha
  have hsa : 0 < √Ra := Real.sqrt_pos.2 hRa
  have ha0 : 0 < a := by positivity
  set B := √(R1 * Cv + 2 * K1) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  set r1 := K1 + a with hr1
  have hr10 : 0 < r1 := by positivity
  refine ⟨2 * a + 2 * K1 + B * a * (1 + B) + 4 * K1 * r1 + B * a * (4 * r1), by positivity, fun δ hδ hδ1 τ R hτ hτ1 hR hR' hKδ T hT => ?_⟩
  have hR0 : 0 < R := hRa.trans_le hR
  set σ := R / δ with hσ
  have hσ0 : 0 < σ := by positivity
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ
  have hsδ1 : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
  have hsτ1 : √τ ≤ 1 := Real.sqrt_le_one.2 hτ1
  have hss : 0 < √σ := Real.sqrt_pos.2 hσ0
  have hinv : KV / √σ ≤ a * √δ := by
    rw [hσ, Real.sqrt_div hR0.le, ha, div_div_eq_mul_div, div_mul_eq_mul_div]
    gcongr
  set κ := σ ^ 2 * P.b ^ 2 * δ ^ 5 * τ with hκ
  have hκ0 : 0 < κ := by positivity
  set μ := σ * (P.b ^ 2 * δ ^ 6) with hμ
  have hμ0 : 0 < μ := by positivity
  obtain ⟨p1, p2⟩ := pert_c P hσ0 hκ0.le hμ0.le hKV.le hV hk
  set N := Nc P k δ τ R with hN
  have hNe : ∀ U, NVv P k (fun _ => σ) κ μ U = N U := fun U => rfl
  replace p1 : ∀ W : HV, ‖wL P (HV.j W)‖ ≤ N W / √σ := p1
  replace p2 : ∀ U : HV, ‖Vψ P (HV.j U)‖ ≤ KV * (‖HV.p0 U‖ + N U) := p2
  have hN0 : ∀ U, 0 ≤ N U := fun U => Real.sqrt_nonneg _
  have hw : ∀ W U : HV, ‖⟪wL P (HV.j W), Vψ P (HV.j U)⟫‖ ≤ a * √δ * N W * (‖HV.p0 U‖ + N U) := fun W U => by
    refine (norm_inner_le_norm _ _).trans ?_
    have hU := hN0 U; have hW := hN0 W
    calc _ ≤ N W / √σ * (KV * (‖HV.p0 U‖ + N U)) := by gcongr; exacts [p1 W, p2 U]
      _ = KV / √σ * N W * (‖HV.p0 U‖ + N U) := by ring
      _ ≤ _ := by gcongr
  have hself : ∀ U, HV.p0 U = 0 → ⟪U, Fc P k δ τ R U⟫ = ((N U ^ 2 : ℝ) : ℂ) := fun U hU => by
    obtain ⟨-, -, -, -, n5⟩ := NVv_parts P hk (fun _ _ => hσ0.le) hκ0.le hμ0.le U
    have hU' : HH.p0 (HV.j U) = 0 := hU
    rw [hU', zero_smul, sub_zero, hNe] at n5
    rw [Fc_def, EmV_self P k (bdd_const _), n5]
  have ha2 : a * √δ ≤ 1 / 2 := by
    have h0 : 0 ≤ 2 * K1 + B * a * (1 + B) + 4 * K1 * r1 + B * a * (4 * r1) := by positivity
    nlinarith [mul_nonneg h0 hsδ.le]
  have hco : ∀ U, HV.p0 U = 0 → 1 / 2 * N U ^ 2 ≤ ‖⟪U, T U⟫‖ := fun U hU => by
    have e1 := hw U U
    rw [hU, norm_zero, zero_add] at e1
    have e2 : ((N U ^ 2 : ℝ) : ℂ) = ⟪U, T U⟫ - ⟪wL P (HV.j U), Vψ P (HV.j U)⟫ := by rw [hT, hself U hU]; ring
    have e3 : N U ^ 2 ≤ ‖⟪U, T U⟫‖ + a * √δ * N U * N U := by
      calc N U ^ 2 = ‖((N U ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        _ ≤ ‖⟪U, T U⟫‖ + ‖⟪wL P (HV.j U), Vψ P (HV.j U)⟫‖ := by rw [e2]; exact norm_sub_le _ _
        _ ≤ _ := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right ha2 (sq_nonneg (N U))]
  refine ⟨hco, fun U hU hU0 => ?_⟩
  obtain ⟨b1, b2, -⟩ := h1 δ hδ hδ1 τ R hτ.le hR0 hR'
  set Ua := UV P hk hδ hδ1 with hUa
  have hUa0 : HV.p0 Ua = 1 := UV_p0 P hk hδ hδ1
  set W := U - Ua with hW
  have hW0 : HV.p0 W = 0 := by rw [hW, map_sub, hU, hUa0, sub_self]
  have eU : U = Ua + W := by rw [hW]; abel
  set θ := √δ + √τ with hθ
  have hθ0 : 0 < θ := by positivity
  have hδθ : δ + τ ≤ θ := by
    have := Real.mul_self_sqrt hδ.le; have := Real.mul_self_sqrt hτ.le; nlinarith
  have hsδθ : √δ ≤ θ := by linarith
  have hNa : N Ua ≤ B := by
    apply Real.sqrt_le_sqrt
    have n6 := b1
    rw [Fc_def, EmV_self P k (bdd_const _), Complex.ofReal_re, show Qr P k (HH.p1 (HV.j Ua)) = -P.D k from Qr_e P hk] at n6
    have n7 := (abs_le.1 n6).2
    have e0 : HH.p1 (HV.j Ua) - HH.p0 (HV.j Ua) • P.e k = 0 := by
      rw [show HH.p0 (HV.j Ua) = 1 from hUa0, one_smul]; exact sub_self _
    have e1 : Qr P k 0 = 0 := by simp [Qr, nk2, Vq]
    rw [e0, e1, zero_add]
    have n8 : R * Cv ≤ R1 * Cv := by gcongr
    have n9 : K1 * (δ + τ) ≤ K1 * 2 := by gcongr; linarith
    linarith
  have hNW : N W ≤ 2 * r1 * θ := by
    have c1 := hU0 W hW0
    rw [eU, map_add, inner_add_right] at c1
    have c2 := hco W hW0
    have c3 : ‖⟪W, T Ua⟫‖ ≤ r1 * θ * N W := by
      rw [hT]
      refine (norm_add_le _ _).trans ?_
      have hz := hN0 W
      have hz2 := hN0 Ua
      have c4 : ‖⟪wL P (HV.j W), Vψ P (HV.j Ua)⟫‖ ≤ a * √δ * N W := by
        refine (norm_inner_le_norm _ _).trans ?_
        have c5 : ‖Vψ P (HV.j Ua)‖ ≤ KV := by
          refine (hV _).trans ?_
          rw [show HH.p0 (HV.j Ua) = 1 from hUa0, one_smul, show HH.p1 (HV.j Ua) - P.e k = 0 from sub_self _]
          have e1 : Qr P k 0 = 0 := by simp [Qr, nk2, Vq]
          rw [e1, Real.sqrt_zero, norm_one, add_zero, mul_one]
        calc _ ≤ N W / √σ * KV := by gcongr; exact p1 W
          _ = KV / √σ * N W := by ring
          _ ≤ _ := by gcongr
      calc _ ≤ K1 * θ * N W + a * √δ * N W := add_le_add (b2 W hW0) c4
        _ ≤ K1 * θ * N W + a * θ * N W := by gcongr
        _ = _ := by rw [hr1]; ring
    have c6 : ‖⟪W, T W⟫‖ = ‖⟪W, T Ua⟫‖ := by rw [eq_neg_of_add_eq_zero_right c1, norm_neg]
    rw [c6] at c2
    have c7 := c2.trans c3
    rcases (hN0 W).eq_or_lt with h | h
    · rw [← h]; positivity
    · have : N W * N W ≤ (2 * r1 * θ) * N W := by nlinarith
      exact le_of_mul_le_mul_right this h
  have hs1 : ⟪U, T U⟫ = ⟪Ua, Fc P k δ τ R Ua⟫ + ⟪wL P (HV.j Ua), Vψ P (HV.j Ua)⟫ + (conj ⟪W, Fc P k δ τ R Ua⟫ + ⟪wL P (HV.j Ua), Vψ P (HV.j W)⟫) := by
    have d1 : ⟪U, T U⟫ = ⟪Ua, T U⟫ := by
      nth_rewrite 1 [eU]; rw [inner_add_left, hU0 W hW0, add_zero]
    have d2 : ⟪Ua, Fc P k δ τ R W⟫ = conj ⟪W, Fc P k δ τ R Ua⟫ := EmV_symm P k (bdd_const _) _ _ _ _
    rw [d1, eU, map_add, inner_add_right, hT, hT, d2]
  have f1 : ‖⟪wL P (HV.j Ua), Vψ P (HV.j Ua)⟫‖ ≤ a * √δ * B * (1 + B) := by
    refine (hw Ua Ua).trans ?_
    rw [hUa0, norm_one]
    have := hN0 Ua
    gcongr
  have f2 : ‖conj ⟪W, Fc P k δ τ R Ua⟫‖ ≤ K1 * θ * (2 * r1 * θ) := by
    rw [RCLike.norm_conj]; exact (b2 W hW0).trans (by gcongr)
  have f3 : ‖⟪wL P (HV.j Ua), Vψ P (HV.j W)⟫‖ ≤ a * √δ * B * (2 * r1 * θ) := by
    refine (hw Ua W).trans ?_
    rw [hW0, norm_zero, zero_add]
    have := hN0 Ua; have := hN0 W
    gcongr
  have hθ2 : θ ≤ 2 := by linarith
  rw [hs1]
  simp only [Complex.add_re]
  have g1 := (Complex.abs_re_le_norm _).trans f1
  have g2 := (Complex.abs_re_le_norm _).trans f2
  have g3 := (Complex.abs_re_le_norm _).trans f3
  have q1 : K1 * (δ + τ) ≤ K1 * θ := by gcongr
  have q2 : a * √δ * B * (1 + B) ≤ B * a * (1 + B) * θ := by
    calc _ = B * a * (1 + B) * √δ := by ring
      _ ≤ _ := by gcongr
  have q3 : K1 * θ * (2 * r1 * θ) ≤ 4 * K1 * r1 * θ := by
    calc _ = 2 * K1 * r1 * θ * θ := by ring
      _ ≤ 2 * K1 * r1 * θ * 2 := by gcongr
      _ = _ := by ring
  have q4 : a * √δ * B * (2 * r1 * θ) ≤ B * a * (4 * r1) * θ := by
    calc _ = B * a * (2 * r1) * θ * √δ := by ring
      _ ≤ B * a * (2 * r1) * θ * 2 := by gcongr; linarith
      _ = _ := by ring
  have q5 : 0 ≤ (2 * a + K1) * θ := by positivity
  rw [abs_le] at b1 g1 g2 g3 ⊢
  constructor <;> linarith [b1.1, b1.2, g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]

end

end Tearing
