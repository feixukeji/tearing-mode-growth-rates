import Tearing.Vts
import Tearing.Uniq

/-! # Residual of the viscous trial pair in the energy norm; the minimum -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C) {k : ℝ} (hk : 0 < k)

theorem wq_sqrt {ρ : ℝ → ℝ} (hρ : BddM ρ) (h0 : ∀ x > 0, 0 ≤ ρ x) {t : ℝ} (ht : 0 ≤ t) (w : L2) :
    BddM (fun x => √(t * ρ x)) ∧ ‖mulL (fun x => √(t * ρ x)) w‖ ^ 2 = t * wq ρ w := by
  have hb : BddM (fun x => √(t * ρ x)) := by
    obtain ⟨M, hM⟩ := hρ.bdd
    refine ⟨(Real.continuous_sqrt.comp_aestronglyMeasurable (hρ.meas.const_mul t)), √(t * M), fun x hx => ?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x hx)) ht)
  refine ⟨hb, ?_⟩
  rw [L2.norm_sq, wq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [mulL_ae hb w, ae_μp_pos] with x a hx
  rw [a, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (mul_nonneg ht (h0 x hx))]; ring

set_option maxHeartbeats 4000000 in
theorem vis_res {A R1 : ℝ} (hA : 0 ≤ A) (hR1 : 0 < R1) : ∃ K, 0 < K ∧ ∀ (ρ1 V1 : ℝ → ℝ), Wt ρ1 V1 A → ∀ (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (τ R : ℝ), 0 ≤ τ → 0 < R → R ≤ R1 → ∀ W : HV, HV.p0 W = 0 →
      ‖⟪W, EmV P k (fun x => R / δ * ρ1 x + V1 x) ((R / δ) ^ 2 * P.b ^ 2 * δ ^ 5 * τ) (R / δ * (P.b ^ 2 * δ ^ 6)) (UV P hk hδ hδ1)⟫‖ ≤
        K * (√δ + √τ) * NVv P k (fun x => R / δ * ρ1 x + V1 x) ((R / δ) ^ 2 * P.b ^ 2 * δ ^ 5 * τ) (R / δ * (P.b ^ 2 * δ ^ 6)) W := by
  obtain ⟨K1, hK1, h1⟩ := UV_res P hk
  obtain ⟨KL', hKL', hL⟩ := UV_L P hk
  obtain ⟨K, hK, h⟩ := nVr_bounds P hk
  obtain ⟨Kq, hKq, dq⟩ := vq_decay
  obtain ⟨K2, hK2, h2⟩ := H10_pointwise P.c_pos P.C_ge k hk
  have hb := P.b_pos
  have hC := P.C_pos
  set A3 := K2 * (1 + (√k)⁻¹) with hA3
  have hA30 : 0 < A3 := by positivity
  set S1 := √R1 with hS1
  have hS10 : 0 < S1 := Real.sqrt_pos.2 hR1
  set D1 := K1 * (1 + A) * (R1 * A3 + S1 / P.b + 2 * S1) with hD1
  set D2 := 2 * (A * Kq * K) * (R1 * A3 + C / k * S1 / P.b) with hD2
  set D3 := √A * Kq * K with hD3
  set D4 := R1 * P.b * KL' with hD4
  have hD10 : 0 < D1 := by positivity
  have hD20 : 0 ≤ D2 := by positivity
  have hD30 : 0 ≤ D3 := by positivity
  have hD40 : 0 < D4 := by positivity
  refine ⟨D1 + D2 + D3 + D4, by positivity, fun ρ1 V1 hW δ hδ hδ1 τ R hτ hR hR1' W hW0 => ?_⟩
  set σ := R / δ with hσ
  have hσ0 : 0 < σ := by positivity
  set κ := σ ^ 2 * P.b ^ 2 * δ ^ 5 * τ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set μ := σ * (P.b ^ 2 * δ ^ 6) with hμ
  have hμ0 : 0 < μ := by positivity
  set m : ℝ → ℝ := fun x => σ * ρ1 x + V1 x with hm
  have hm0 : ∀ x > 0, 0 ≤ m x := fun x hx => add_nonneg (mul_nonneg hσ0.le (hW.n1 x hx)) (hW.n2 x hx)
  set N := NVv P k m κ μ W with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  obtain ⟨n1, n2, n3, n4, n5⟩ := NVv_parts P hk hm0 hκ0 hμ0.le W
  rw [← hN] at n5
  have hW0' : HH.p0 (HV.j W) = 0 := hW0
  rw [hW0', zero_smul, sub_zero] at n1 n5
  set χ := HH.p1 (HV.j W) with hχd
  set ζ := HH.x (HV.j W) with hζd
  set wW := wL P (HV.j W) with hwW
  set Ua := UV P hk hδ hδ1 with hUa
  set wa := wL P (HV.j Ua) with hwa
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hss : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  have hsσ : 0 < √σ := Real.sqrt_pos.2 hσ0
  have hsσ2 : √σ * √σ = σ := Real.mul_self_sqrt hσ0.le
  have hσδ : √σ * √δ ≤ S1 := by
    rw [← Real.sqrt_mul hσ0.le, hσ, div_mul_cancel₀ _ hδ.ne']; exact Real.sqrt_le_sqrt hR1'
  have hσδ' : σ * δ ≤ R1 := by rw [hσ, div_mul_cancel₀ _ hδ.ne']; exact hR1'
  have wqs : wq m wW = σ * wq ρ1 wW + wq V1 wW := hW.wq_eq σ wW
  have w1 := wq_nonneg hW.n1 wW
  have w2 := wq_nonneg hW.n2 wW
  have w1' := mul_nonneg hσ0.le w1
  -- pointwise and norm bounds of the test pair
  have pχ : ∀ x, 0 ≤ x → ‖H1.f χ x‖ ≤ A3 * N * √x := by
    intro x hx
    have q1 := h2 P k hk le_rfl ⟨χ, hW0'⟩ x hx
    have q2 : √(Qr P k χ) ≤ N := by
      rw [← Real.sqrt_sq hN0]; exact Real.sqrt_le_sqrt (by linarith)
    have q3 : min x 1 ≤ √x := by
      rcases le_total x 1 with h | h
      · rw [min_eq_left h]; exact Real.le_sqrt_of_sq_le (by nlinarith)
      · rw [min_eq_right h]; exact Real.one_le_sqrt.2 h
    calc _ ≤ K2 * (√x + (√k)⁻¹ * min x 1) * √(Qr P k χ) := q1
      _ ≤ K2 * (√x + (√k)⁻¹ * √x) * N := by gcongr
      _ = _ := by rw [hA3]; ring
  have nL : ‖HV.Lx k W‖ ≤ N / (√σ * P.b * δ ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ hN0
    calc _ = (√σ * √σ) * P.b ^ 2 * δ ^ 6 * ‖HV.Lx k W‖ ^ 2 := by ring
      _ = μ * ‖HV.Lx k W‖ ^ 2 := by rw [hsσ2, hμ]; ring
      _ ≤ _ := by linarith
  set L := ‖HV.Lx k W‖ with hLd
  have hL0 : 0 ≤ L := norm_nonneg _
  have pζ : ∀ x, 0 ≤ x → ‖H1.f ζ x‖ ≤ √x * (L / k) := fun x hx => by
    refine (H10_le_sqrt k (HH.p2 (HV.j W)) hx).trans ?_
    gcongr; exact nk_le_Lx hk W
  have eW : wW = H1.toL2 χ - mulL P.F (H1.toL2 ζ) := rfl
  have pw : ∀ᵐ x ∂μp, ‖wW x‖ ≤ ‖H1.f χ x‖ + P.F x * ‖H1.f ζ x‖ := by
    filter_upwards [Lp.coeFn_sub (H1.toL2 χ) (mulL P.F (H1.toL2 ζ)), mulL_ae P.bddF (H1.toL2 ζ), H1.ae_eq χ, H1.ae_eq ζ, ae_μp_pos]
      with x a2 a3 a4 a5 hx
    rw [eW, a2, Pi.sub_apply, a3, a4, a5]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.F_nonneg hx.le)]
  -- layer term
  obtain ⟨b1, b2⟩ := wq_sqrt hW.b1 hW.n1 (show (0:ℝ) ≤ 2 by norm_num) wW
  set p := mulL (fun x => √(2 * ρ1 x)) wW with hp
  have np : ‖p‖ ≤ 2 * N / √σ := by
    rw [le_div_iff₀ hsσ]
    apply le_of_sq_le_sq _ (by positivity)
    calc _ = (√σ * √σ) * ‖p‖ ^ 2 := by ring
      _ = 2 * (σ * wq ρ1 wW) := by rw [hsσ2, b2]; ring
      _ ≤ 4 * N ^ 2 := by nlinarith
      _ = _ := by ring
  have t1 : ‖(σ : ℂ) * Blay P k δ Ua W‖ ≤ D1 * √δ * N := by
    have := h1 δ hδ hδ1 W p (A3 * N) A (by positivity) hA pχ (by
      filter_upwards [mulL_ae b1 wW, pw, ae_μp_pos] with x a1 a2 hx
      rw [← hwW, a1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc _ ≤ (√(2 * ρ1 x) + A * x) * ‖wW x‖ := le_mul_of_one_le_left (norm_nonneg _) (hW.s2 x hx)
        _ = √(2 * ρ1 x) * ‖wW x‖ + A * (x * ‖wW x‖) := by ring
        _ ≤ _ := by gcongr)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
    calc _ ≤ σ * (K1 * (1 + A) * (δ * √δ * (A3 * N) + δ ^ 4 * √δ * (N / (√σ * P.b * δ ^ 3)) + δ * √δ * (2 * N / √σ))) := by
          refine mul_le_mul_of_nonneg_left (this.trans ?_) hσ0.le; gcongr
      _ = K1 * (1 + A) * ((σ * δ) * A3 + (√σ * √δ) * √δ / P.b + 2 * (√σ * √δ) * √δ) * √δ * N := by
          nth_rewrite 1 [← hsσ2]
          have : σ * δ = √σ * √σ * δ := by rw [hsσ2]
          rw [this]; field_simp; rw [show √δ ^ 2 = δ by rw [sq, hss]]; ring
      _ ≤ K1 * (1 + A) * (R1 * A3 + S1 * 1 / P.b + 2 * S1 * 1) * √δ * N := by
          have : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
          gcongr
      _ = _ := by rw [hD1]; ring
  -- weight `ρ₁ - 1`
  have hb1 : BddM (fun x => ρ1 x - 1) := by
    obtain ⟨M, hM⟩ := hW.b1.bdd
    exact ⟨hW.b1.meas.sub aestronglyMeasurable_const, M + |1|, fun x hx => (abs_sub _ _).trans (by linarith [hM x hx])⟩
  have wab : ∀ x > 0, |vq (x / δ) * P.er k x| ≤ Kq * K * gd δ x ^ 6 := fun x hx => by
    rw [abs_mul]
    calc _ ≤ Kq * gd δ x ^ 6 * K := by
          have := gd_pos hδ (le_of_lt hx)
          gcongr; exacts [lay_dec dq hδ (le_of_lt hx), (h δ hδ hδ1 x hx).2.2.2.2.2.1]
      _ = _ := by ring
  have t2 : ‖(σ : ℂ) * ⟪wW, mulL (fun x => ρ1 x - 1) wa⟫‖ ≤ D2 * √δ * N := by
    have := lay_int hδ (f := fun x => mulL (fun x => ρ1 x - 1) wa x * conj (wW x)) (p := 0)
      (a := A * Kq * K * (A3 * N * (δ ^ 2 * √δ) + C * (L / k) * (δ ^ 3 * √δ))) (b := 0) le_rfl (by
        filter_upwards [mulL_ae hb1 wa, UV_w P hk hδ hδ1, pw, ae_μp_pos] with x a1 a2 a3 hx
        rw [norm_mul, RCLike.norm_conj, a1, hwa, a2, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, zero_mul, add_zero]
        have g0 := gd_pos hδ hx.le
        have g1 := lay_pow hδ hx.le (n := 2) (by norm_num)
        have g2 := lay_pow hδ hx.le (n := 3) (by norm_num)
        have hF0 := P.F_nonneg hx.le
        have q1 : ‖wW x‖ ≤ A3 * N * √x + C * x * (√x * (L / k)) := a3.trans (by gcongr; exacts [pχ x hx.le, P.F_le_mul hx.le, pζ x hx.le])
        calc _ ≤ A * x ^ 2 * (Kq * K * gd δ x ^ 6) * (A3 * N * √x + C * x * (√x * (L / k))) := by
              gcongr; exacts [hW.s1 x hx, wab x hx]
          _ = A * Kq * K * (A3 * N * (x ^ 2 * √x * gd δ x ^ 6) + C * (L / k) * (x ^ 3 * √x * gd δ x ^ 6)) := by ring
          _ ≤ A * Kq * K * (A3 * N * (δ ^ 2 * √δ * gq δ x) + C * (L / k) * (δ ^ 3 * √δ * gq δ x)) := by gcongr
          _ = _ := by ring)
    rw [← L2.inner_eq] at this
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
    calc _ ≤ σ * (2 * (A * Kq * K * (A3 * N * (δ ^ 2 * √δ) + C * (N / (√σ * P.b * δ ^ 3) / k) * (δ ^ 3 * √δ))) * δ) := by
          refine mul_le_mul_of_nonneg_left (this.trans ?_) hσ0.le
          rw [zero_mul, add_zero]; gcongr
      _ = 2 * (A * Kq * K) * ((σ * δ) * A3 * δ ^ 2 + C / k * (√σ * √δ) / P.b * √δ) * √δ * N := by
          nth_rewrite 1 [← hsσ2]
          have : σ * δ = √σ * √σ * δ := by rw [hsσ2]
          rw [this]; field_simp; rw [show √δ ^ 2 = δ by rw [sq, hss]]; ring
      _ ≤ 2 * (A * Kq * K) * (R1 * A3 * 1 + C / k * S1 / P.b * 1) * √δ * N := by
          have : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
          have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
          gcongr
      _ = _ := by rw [hD2]; ring
  -- weight `V₁`
  obtain ⟨b3, b4⟩ := wq_sqrt hW.b2 hW.n2 (show (0:ℝ) ≤ 1 by norm_num) wW
  set p' := mulL (fun x => √(1 * V1 x)) wW with hp'
  have np' : ‖p'‖ ≤ N := by
    apply le_of_sq_le_sq _ hN0
    rw [b4]; linarith
  have t3 : ‖⟪wW, mulL V1 wa⟫‖ ≤ D3 * √δ * N := by
    rw [L2.inner_eq]
    refine (lay_int hδ (p := p') (a := 0) (b := √A * (Kq * K)) (by positivity) ?_).trans ?_
    · filter_upwards [mulL_ae hW.b2 wa, UV_w P hk hδ hδ1, mulL_ae b3 wW, ae_μp_pos] with x a1 a2 a3 hx
      rw [norm_mul, RCLike.norm_conj, a1, hwa, a2, a3, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul, zero_mul, zero_add, abs_of_nonneg (hW.n2 x hx)]
      have g0 := gd_pos hδ hx.le
      have g1 := gd_le hδ hx.le
      have e : V1 x = √(V1 x) * √(V1 x) := (Real.mul_self_sqrt (hW.n2 x hx)).symm
      nth_rewrite 1 [e]
      calc _ ≤ √A * √(V1 x) * (Kq * K * gd δ x ^ 6) * ‖wW x‖ := by gcongr; exacts [hW.l2 x hx, wab x hx]
        _ ≤ √A * √(V1 x) * (Kq * K * gd δ x) * ‖wW x‖ := by gcongr; exact pow_le_of_le_one g0.le g1 (by norm_num)
        _ = _ := by ring
    · calc _ ≤ 2 * 0 * δ + √A * (Kq * K) * (√δ * N) := by gcongr
        _ = _ := by rw [hD3]; ring
  -- inertia
  have t4 : ‖(κ : ℂ) * ipk k (HH.x (HV.j Ua)) ζ‖ ≤ D4 * √τ * N := by
    have g1 : ‖ipk k (HH.x (HV.j Ua)) ζ‖ ≤ nk k (HH.x (HV.j Ua)) * nk k ζ := ipk_le k _ _
    have g2 := (hL δ hδ hδ1).2
    change nk k (HH.x (HV.j Ua)) ≤ _ at g2
    have g3 : √κ * nk k ζ ≤ N := by
      rw [nk, ← Real.sqrt_mul hκ0, ← Real.sqrt_sq hN0]; exact Real.sqrt_le_sqrt (by linarith)
    have g4 : √κ = σ * P.b * (δ ^ 2 * √δ) * √τ := by
      rw [Real.sqrt_eq_iff_mul_self_eq hκ0 (by positivity)]
      calc κ = σ ^ 2 * P.b ^ 2 * δ ^ 4 * δ * τ := by rw [hκ]; ring
        _ = σ ^ 2 * P.b ^ 2 * δ ^ 4 * (√δ * √δ) * (√τ * √τ) := by rw [hss, Real.mul_self_sqrt hτ]
        _ = _ := by ring
    have g5 : κ = √κ * √κ := (Real.mul_self_sqrt hκ0).symm
    have g6 := nk_nonneg k ζ
    have g7 := nk_nonneg k (HH.x (HV.j Ua))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0]
    calc _ ≤ √κ * √κ * ((KL' * (√δ / δ ^ 2)) * nk k ζ) := by nth_rewrite 1 [g5]; gcongr; exact g1.trans (by gcongr)
      _ = √κ * KL' * (√δ / δ ^ 2) * (√κ * nk k ζ) := by ring
      _ ≤ √κ * KL' * (√δ / δ ^ 2) * N := by gcongr
      _ = (σ * (√δ * √δ)) * P.b * KL' * √τ * N := by rw [g4]; field_simp
      _ ≤ R1 * P.b * KL' * √τ * N := by rw [hss]; gcongr
  -- assembly
  have e : ⟪W, EmV P k m κ μ Ua⟫ = (σ : ℂ) * Blay P k δ Ua W + (σ : ℂ) * ⟪wW, mulL (fun x => ρ1 x - 1) wa⟫ + ⟪wW, mulL V1 wa⟫ + (κ : ℂ) * ipk k (HH.x (HV.j Ua)) ζ := by
    have e1 : mulL m wa = (σ : ℂ) • (wa + mulL (fun x => ρ1 x - 1) wa) + mulL V1 wa := by
      apply Lp.ext
      filter_upwards [mulL_ae (hW.bm σ) wa, Lp.coeFn_add ((σ : ℂ) • (wa + mulL (fun x => ρ1 x - 1) wa)) (mulL V1 wa),
        Lp.coeFn_smul (σ : ℂ) (wa + mulL (fun x => ρ1 x - 1) wa), Lp.coeFn_add wa (mulL (fun x => ρ1 x - 1) wa), mulL_ae hb1 wa, mulL_ae hW.b2 wa] with x b1 b2 b3 b4 b5 b6
      rw [b1, b2, Pi.add_apply, b3, Pi.smul_apply, b4, Pi.add_apply, b5, b6, smul_eq_mul]; push_cast; ring
    have hQ0 : Qs P k (HH.p1 (HV.j Ua)) (HH.p1 (HV.j W)) = 0 := by
      rw [show HH.p1 (HV.j Ua) = P.e k from rfl, Qs_e P hk, show H1.f (HH.p1 (HV.j W)) 0 = 0 from hW0']; simp
    rw [inner_EmV, inner_Em, hQ0, ← hwa, e1, inner_add_right, inner_smul_right, inner_add_right, Blay_def, hμ]
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4).trans ?_)
  have z1 : 0 ≤ (D1 + D2 + D3) * √τ * N := by positivity
  have z2 : 0 ≤ D4 * √δ * N := by positivity
  linarith

/-- **the minimum of the viscous energy**, `-D + R (C_v + o(1))`, with control of the distance to the trial pair -/
theorem vis_main {A R1 : ℝ} (hA : 0 ≤ A) (hR1 : 0 < R1) : ∃ K, 0 < K ∧ ∀ (ρ1 V1 : ℝ → ℝ), Wt ρ1 V1 A → ∀ (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (τ R : ℝ), 0 ≤ τ → 0 < R → R ≤ R1 → ∀ (m : ℝ → ℝ) (κ μ : ℝ), m = (fun x => R / δ * ρ1 x + V1 x) → κ = (R / δ) ^ 2 * P.b ^ 2 * δ ^ 5 * τ →
      μ = R / δ * (P.b ^ 2 * δ ^ 6) →
      |(⟪UV P hk hδ hδ1, EmV P k m κ μ (UV P hk hδ hδ1)⟫).re - (-P.D k + R * Cv)| ≤ K * (δ + τ) ∧
      (∀ W, HV.p0 W = 0 → ‖⟪W, EmV P k m κ μ (UV P hk hδ hδ1)⟫‖ ≤ K * (√δ + √τ) * NVv P k m κ μ W) ∧
      ∀ U : HV, ‖HV.p0 U‖ ^ 2 * (-P.D k + R * Cv - K * (δ + τ)) + 1 / 2 * NVv P k m κ μ (U - HV.p0 U • UV P hk hδ hδ1) ^ 2 ≤ (⟪U, EmV P k m κ μ U⟫).re := by
  obtain ⟨K1, hK1, h1⟩ := vis_val P hk hA hR1
  obtain ⟨K2, hK2, h2⟩ := vis_res P hk hA hR1
  refine ⟨K1 + K2 + 4 * K2 ^ 2, by positivity, fun ρ1 V1 hW δ hδ hδ1 τ R hτ hR hR1' m κ μ em eκ eμ => ?_⟩
  have hb := P.b_pos
  have hκ0 : 0 ≤ κ := by rw [eκ]; positivity
  have hμ0 : 0 ≤ μ := by rw [eμ]; positivity
  have hbm : BddM m := by rw [em]; exact hW.bm _
  have hm0 : ∀ x > 0, 0 ≤ m x := fun x hx => by rw [em]; exact add_nonneg (mul_nonneg (by positivity) (hW.n1 x hx)) (hW.n2 x hx)
  have a1 := h1 ρ1 V1 hW δ hδ hδ1 τ R hτ hR hR1'
  have a2 := h2 ρ1 V1 hW δ hδ hδ1 τ R hτ hR hR1'
  rw [← em, ← eκ, ← eμ] at a1
  simp only [← em, ← eκ, ← eμ] at a2
  have hs := Real.sqrt_nonneg δ; have hs' := Real.sqrt_nonneg τ
  have hsum : 0 ≤ δ + τ := by positivity
  refine ⟨?_, fun W h0 => (a2 W h0).trans ?_, fun U => ?_⟩
  · rw [EmV_self P k hbm, Complex.ofReal_re]
    refine a1.trans (mul_le_mul_of_nonneg_right ?_ hsum); nlinarith [sq_nonneg K2]
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Real.sqrt_nonneg _); nlinarith [sq_nonneg K2]
  · have := form_lower_bound (EmV P k m κ μ) (EmV_symm P k hbm κ μ) HV.p0 (NVv P k m κ μ) (fun _ => Real.sqrt_nonneg _) one_pos
      (fun u hu => by
        obtain ⟨-, -, -, -, n5⟩ := NVv_parts P hk hm0 hκ0 hμ0 u
        have hu' : HH.p0 (HV.j u) = 0 := hu
        rw [hu', zero_smul, sub_zero] at n5
        rw [EmV_self P k hbm, Complex.ofReal_re, n5, one_mul]) a2 (NV_smul P k m κ μ) (UV_p0 P hk hδ hδ1) U
    refine le_trans ?_ this
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) le_rfl
    rw [EmV_self P k hbm, Complex.ofReal_re]
    have h3 : (√δ + √τ) ^ 2 ≤ 2 * (δ + τ) := by
      have := Real.sq_sqrt hδ.le; have := Real.sq_sqrt hτ; nlinarith [sq_nonneg (√δ - √τ)]
    have h4 : 2 * (K2 * (√δ + √τ)) ^ 2 / 1 ≤ 4 * K2 ^ 2 * (δ + τ) := by
      rw [div_one, mul_pow]; nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg K2)]
    have h5 := (abs_le.1 a1).1
    have h6 := mul_nonneg hK2.le hsum
    linarith

end

end Tearing
