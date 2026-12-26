import Tearing.Vtb

/-! # The viscous trial pair in the energy space, and its kinetic residual -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C)

theorem gd_bdd {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 0 < x) : 0 ≤ gd δ x ∧ gd δ x ≤ 1 := ⟨(gd_pos hδ hx.le).le, gd_le hδ hx.le⟩

theorem nV_C1 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : C1m (fun x => (nVr P δ x : ℂ)) (fun x => (nVr1 P δ x : ℂ)) := by
  obtain ⟨K, hK, h⟩ := nVr_bounds P one_pos
  refine ⟨Complex.continuous_ofReal.comp (nVr_cont P δ), (Complex.continuous_ofReal.comp (nVr1_cont P δ)).continuousOn,
    ⟨K * (1 / δ + 1), fun x hx => ?_⟩, ⟨K * (1 / δ ^ 2), fun x hx => ?_⟩, fun x hx => (nVr_deriv P δ hx).ofReal_comp⟩
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have := gd_bdd hδ hx
    refine (h δ hδ hδ1 x hx).1.trans ?_
    gcongr; exact this.2
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have := gd_bdd hδ hx
    refine (h δ hδ hδ1 x hx).2.1.trans ?_
    gcongr; exact this.2

theorem nV1_C1 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : C1m (fun x => (nVr1 P δ x : ℂ)) (fun x => (nVr2 P δ x : ℂ)) := by
  obtain ⟨K, hK, h⟩ := nVr_bounds P one_pos
  refine ⟨Complex.continuous_ofReal.comp (nVr1_cont P δ), Complex.continuous_ofReal.comp_continuousOn (nVr2_cont P δ),
    ⟨K * (1 / δ ^ 2), fun x hx => ?_⟩, ⟨K / δ ^ 3, fun x hx => ?_⟩, fun x hx => (nVr1_deriv P δ hx).ofReal_comp⟩
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have := gd_bdd hδ hx
    refine (h δ hδ hδ1 x hx).2.1.trans ?_
    gcongr; exact this.2
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact (h δ hδ hδ1 x hx).2.2.1

/-- `ξ_a = ρ v(x/δ) e/(bδ)` -/
def xiV {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : ℝ) : H10 :=
  ⟨mulHM (nV_C1 P hδ hδ1) (P.e k), by rw [mem_H10, mulHM_f _ _ le_rfl]; simp [nVr_zero]⟩
/-- `ξ_a'` -/
def xiV1 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : ℝ) : H1 :=
  mulHM (nV1_C1 P hδ hδ1) (P.e k) + mulHM (nV_C1 P hδ hδ1) (P.e1 k)

variable {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) (hδ1 : δ ≤ 1)

theorem xiV_f {x : ℝ} (hx : 0 ≤ x) : H1.f (xiV P hδ hδ1 k : H1) x = nVr P δ x * H1.f (P.e k) x := mulHM_f (nV_C1 P hδ hδ1) _ hx
theorem xiV1_f {x : ℝ} (hx : 0 ≤ x) : H1.f (xiV1 P hδ hδ1 k : H1) x = nVr1 P δ x * H1.f (P.e k) x + nVr P δ x * H1.f (P.e1 k) x := by
  unfold xiV1; rw [H1.f_add, mulHM_f _ _ hx, mulHM_f _ _ hx]

include hk in
theorem xiV_rel : H1.toL2 (xiV1 P hδ hδ1 k) = H1.d (xiV P hδ hδ1 k : H1) := by
  apply Lp.ext
  filter_upwards [H1.ae_eq (xiV1 P hδ hδ1 k), mulHM_d (nV_C1 P hδ hδ1) (P.e k), P.d_e hk, ae_μp_pos] with x a b d hx
  rw [a, xiV1_f P hδ hδ1 hx.le]
  change _ = (H1.d (mulHM (nV_C1 P hδ hδ1) (P.e k)) : ℝ → ℂ) x
  rw [b, d, P.f_e1 hk hx.le]

/-- the trial pair -/
def UV : HV := HV.mk (P.e k) (xiV P hδ hδ1 k) (xiV1 P hδ hδ1 k) (xiV_rel P hk hδ hδ1)

theorem UV_p1 : HH.p1 (HV.j (UV P hk hδ hδ1)) = P.e k := rfl
theorem UV_x : HH.x (HV.j (UV P hk hδ hδ1)) = (xiV P hδ hδ1 k : H1) := rfl
theorem UV_x1 : HV.x1 (UV P hk hδ hδ1) = xiV1 P hδ hδ1 k := rfl
theorem UV_p0 : HV.p0 (UV P hk hδ hδ1) = 1 := (P.outer hk).e0

/-- slip of the trial pair -/
theorem UV_w : (wL P (HV.j (UV P hk hδ hδ1)) : ℝ → ℂ) =ᵐ[μp] fun x => ((vq (x / δ) * P.er k x : ℝ) : ℂ) := by
  rw [wL_apply, UV_p1, UV_x]; unfold wv
  filter_upwards [Lp.coeFn_sub (H1.toL2 (P.e k)) (mulL P.F (H1.toL2 (xiV P hδ hδ1 k : H1))),
    mulL_ae P.bddF (H1.toL2 (xiV P hδ hδ1 k : H1)), H1.ae_eq (P.e k), H1.ae_eq (xiV P hδ hδ1 k : H1), ae_μp_pos] with x a1 a2 a3 a4 hx
  rw [a1, Pi.sub_apply, a2, a3, a4, xiV_f P hδ hδ1 hx.le, P.f_e hk hx.le]
  have : ((P.F x * nVr P δ x : ℝ) : ℂ) = ((1 - vq (x / δ) : ℝ) : ℂ) := by rw [F_nVr P hδ hx.le]
  push_cast at this ⊢
  linear_combination (-(P.er k x : ℂ)) * this

/-- the function `v''(x/δ)` in `H¹₀` with its derivatives -/
theorem layH (hδ : 0 < δ) : ∃ (g : H10) (g1 : H1), H1.toL2 g1 = H1.d (g : H1) ∧ (∀ x, 0 ≤ x → H1.f (g:H1) x = ((vv2 (x / δ) : ℝ) : ℂ)) ∧
    (H1.d g1 : ℝ → ℂ) =ᵐ[μp] fun x => ((x / δ * vq (x / δ) / δ ^ 2 : ℝ) : ℂ) := by
  have mem : ∀ (f : ℝ → ℝ) (K : ℝ), Continuous f → (∀ x > 0, |f x| ≤ K * gd δ x) → MemLp (fun x => (f x : ℂ)) 2 μp := fun f K hf h => by
    refine MemLp.of_le_mul (c := K) (gd_memLp hδ) (Complex.continuous_ofReal.comp hf).aestronglyMeasurable (ae_μp fun x hx => ?_)
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (gd_pos hδ hx.le).le]
    exact h x hx
  have hs : Continuous fun x : ℝ => x / δ := continuous_id.div_const δ
  obtain ⟨K2, hK2, d2⟩ := vv2_decay
  obtain ⟨K3, hK3, d3⟩ := vv3_decay
  obtain ⟨K4, hK4, d4⟩ := vq_decay
  have pw : ∀ (n : ℕ), 1 ≤ n → ∀ x > 0, gd δ x ^ n ≤ gd δ x := fun n hn x hx => pow_le_of_le_one (gd_pos hδ hx.le).le (gd_le hδ hx.le) (by omega)
  have m2 := mem (fun x => vv2 (x / δ)) K2 (vv2_cont.comp hs) fun x hx => (lay_dec d2 hδ hx.le).trans (by have := pw 3 (by norm_num) x hx; gcongr)
  have m3 := mem (fun x => vv3 (x / δ) / δ) (K3 / δ) ((vv3_cont.comp hs).div_const _) fun x hx => by
    rw [abs_div, abs_of_pos hδ, div_mul_eq_mul_div]
    have := (lay_dec d3 hδ hx.le).trans (mul_le_mul_of_nonneg_left (pw 4 (by norm_num) x hx) hK3.le)
    gcongr
  have m4 := mem (fun x => x / δ * vq (x / δ) / δ / δ) (K4 / δ / δ) (((hs.mul (vq_cont.comp hs)).div_const _).div_const _) fun x hx => by
    rw [abs_div, abs_div, abs_of_pos hδ, abs_mul, abs_of_pos (div_pos hx hδ)]
    have h1 := lay_dec d4 hδ hx.le
    have h2 := gd_pos hδ hx.le
    have h3 : x / δ * gd δ x ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hδ]; exact x_gd hδ hx.le
    have h4 := pw 5 (by norm_num) x hx
    have h5 : x / δ * |vq (x / δ)| ≤ K4 * gd δ x := by
      calc _ ≤ x / δ * (K4 * gd δ x ^ 6) := by gcongr
        _ = K4 * (x / δ * gd δ x) * gd δ x ^ 5 := by ring
        _ ≤ K4 * 1 * gd δ x := by gcongr
        _ = _ := by ring
    calc _ ≤ K4 * gd δ x / δ / δ := by gcongr
      _ = _ := by ring
  have ftc : ∀ (f f' : ℝ → ℝ), Continuous f' → (∀ x, HasDerivAt f (f' x) x) → ∀ x > 0, (f x : ℂ) = (f 0 : ℂ) + ∫ t in (0:ℝ)..x, (f' t : ℂ) := by
    intro f f' hc hd x _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hd t).ofReal_comp) ((Complex.continuous_ofReal.comp hc).intervalIntegrable _ _)]; ring
  let g : H1 := H1.mk _ _ m2 m3 (ftc _ _ ((vv3_cont.comp hs).div_const _) (lay_deriv vv_d2 δ))
  let g1 : H1 := H1.mk _ _ m3 m4 (ftc _ _ (((hs.mul (vq_cont.comp hs)).div_const _).div_const _) (fun x => (lay_deriv vv_d3 δ x).div_const δ))
  have hf : ∀ x, 0 ≤ x → H1.f g x = ((vv2 (x / δ) : ℝ) : ℂ) := fun x hx => H1.mk_f (Complex.continuous_ofReal.comp (vv2_cont.comp hs)).continuousOn hx
  refine ⟨⟨g, by rw [mem_H10, hf 0 le_rfl, zero_div, vv2_zero]; simp⟩, g1, ?_, hf, ?_⟩
  · apply Lp.ext
    filter_upwards [H1.ae_eq g1, (H1.mk_d : (H1.d g : ℝ → ℂ) =ᵐ[μp] _), ae_μp_pos] with x a b hx
    rw [a, b, show H1.f g1 x = _ from H1.mk_f (Complex.continuous_ofReal.comp ((vv3_cont.comp hs).div_const _)).continuousOn hx.le]; rfl
  · filter_upwards [(H1.mk_d : (H1.d g1 : ℝ → ℂ) =ᵐ[μp] _)] with x a
    rw [a]; congr 1; rw [div_div, ← sq]

/-- `L ξ_a + v''(x/δ)/(bδ³)` is `O(δ^{-3/2})`; and the size of `ξ_a` -/
theorem UV_L : ∃ K, 0 < K ∧ ∀ (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1),
    (∀ g : H10, (∀ x, 0 ≤ x → H1.f (g:H1) x = ((vv2 (x / δ) : ℝ) : ℂ)) →
      ‖HV.Lx k (UV P hk hδ hδ1) + (1 / (P.b * δ ^ 3) : ℂ) • H1.toL2 (g : H1)‖ ≤ K * (√δ / δ ^ 2)) ∧
    nk k (xiV P hδ hδ1 k : H1) ≤ K * (√δ / δ ^ 2) := by
  obtain ⟨K, hK, h⟩ := nVr_bounds P hk
  have hC := P.C_pos; have hb := P.b_pos
  set N1 := ‖H1.toL2 (P.e k)‖ with hN1
  set N2 := ‖H1.toL2 (P.e1 k)‖ with hN2
  have hN1' : 0 ≤ N1 := norm_nonneg _
  have hN2' : 0 ≤ N2 := norm_nonneg _
  have hc1 : ∀ δ, 0 < δ → δ ≤ 1 → 1 ≤ √δ / δ ^ 2 := fun δ hδ hδ1 => by
    rw [le_div_iff₀ (by positivity), one_mul]
    apply Real.le_sqrt_of_sq_le
    calc (δ ^ 2) ^ 2 = δ * δ ^ 3 := by ring
      _ ≤ δ * 1 := by gcongr; exact pow_le_one₀ hδ.le hδ1
      _ = δ := mul_one _
  refine ⟨(C * K * K + 2 * K * K + K) + C * K * N1 + 2 * K * K + K * N2 + K * k * (K + N1) + 1, by positivity, fun δ hδ hδ1 => ⟨fun g hg => ?_, ?_⟩⟩
  · have hc := hc1 δ hδ hδ1
    have key : ‖HV.Lx k (UV P hk hδ hδ1) + (1 / (P.b * δ ^ 3) : ℂ) • H1.toL2 (g : H1)‖ ≤
        (C * K * K + 2 * K * K + K) / δ ^ 2 * √δ + C * K * N1 := by
      refine L2_lay hδ (by positivity) (by positivity) ?_
      rw [HV.Lx_apply, UV_x, UV_x1]
      unfold xiV1
      rw [map_add]
      set e := P.e k with he
      set e1 := P.e1 k with he1
      have hde1 : (H1.d e1 : ℝ → ℂ) =ᵐ[μp] fun x => ((k:ℂ) ^ 2 - P.V x) * H1.f e x := by
        rw [(P.outer hk).h2]
        filter_upwards [Lp.coeFn_sub ((k:ℂ) ^ 2 • H1.toL2 e) (mulL P.V (H1.toL2 e)), Lp.coeFn_smul ((k:ℂ) ^ 2) (H1.toL2 e),
          mulL_ae P.bddV (H1.toL2 e), H1.ae_eq e] with x a b d f
        rw [a, Pi.sub_apply, b, Pi.smul_apply, d, f, smul_eq_mul]; ring
      filter_upwards [Lp.coeFn_add ((k:ℂ) ^ 2 • H1.toL2 (xiV P hδ hδ1 k : H1) - (H1.d (mulHM (nV1_C1 P hδ hδ1) e) + H1.d (mulHM (nV_C1 P hδ hδ1) e1))) ((1 / (P.b * δ ^ 3) : ℂ) • H1.toL2 (g : H1)),
        Lp.coeFn_sub ((k:ℂ) ^ 2 • H1.toL2 (xiV P hδ hδ1 k : H1)) (H1.d (mulHM (nV1_C1 P hδ hδ1) e) + H1.d (mulHM (nV_C1 P hδ hδ1) e1)),
        Lp.coeFn_add (H1.d (mulHM (nV1_C1 P hδ hδ1) e)) (H1.d (mulHM (nV_C1 P hδ hδ1) e1)),
        Lp.coeFn_smul ((k:ℂ) ^ 2) (H1.toL2 (xiV P hδ hδ1 k : H1)), Lp.coeFn_smul (1 / (P.b * δ ^ 3) : ℂ) (H1.toL2 (g : H1)),
        mulHM_d (nV1_C1 P hδ hδ1) e, mulHM_d (nV_C1 P hδ hδ1) e1, H1.ae_eq (xiV P hδ hδ1 k : H1), H1.ae_eq (g:H1), P.d_e hk, hde1, ae_μp_pos, H1.ae_eq e]
        with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hx a12
      rw [a1, Pi.add_apply, a2, Pi.sub_apply, a3, Pi.add_apply, a4, a5, Pi.smul_apply, Pi.smul_apply, a6, a7, a8, a9, a10, a11, a12,
        xiV_f P hδ hδ1 hx.le, hg x hx.le, P.f_e hk hx.le, P.f_e1 hk hx.le, smul_eq_mul, smul_eq_mul]
      obtain ⟨b0, b1, -, b3, -, b5, b6, -⟩ := h δ hδ hδ1 x hx
      have hg := gd_bdd hδ hx
      have e2 : (k:ℂ) ^ 2 * (nVr P δ x * P.er k x) - (nVr2 P δ x * P.er k x + nVr1 P δ x * P.er1 k x + (nVr1 P δ x * P.er1 k x + nVr P δ x * (((k:ℂ) ^ 2 - P.V x) * P.er k x))) +
          1 / (P.b * δ ^ 3) * ((vv2 (x / δ) : ℝ) : ℂ) =
          ((P.V x * nVr P δ x * P.er k x - 2 * (nVr1 P δ x * P.er1 k x) - (nVr2 P δ x * P.er k x - vv2 (x / δ) / (P.b * δ ^ 3)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [e2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hV := P.V_le hx.le
      have hdd : gd δ x / δ ≤ gd δ x / δ ^ 2 := by
        have : δ ^ 2 ≤ δ := by nlinarith
        exact div_le_div_of_nonneg_left hg.1 (by positivity) this
      have s1 : |P.V x * nVr P δ x * P.er k x| ≤ C * K * K * (gd δ x / δ ^ 2) + C * K * |P.er k x| := by
        rw [abs_mul, abs_mul]
        calc _ ≤ C * (K * (gd δ x / δ + 1)) * |P.er k x| := by gcongr
          _ = C * K * (gd δ x / δ) * |P.er k x| + C * K * |P.er k x| := by ring
          _ ≤ C * K * (gd δ x / δ ^ 2) * K + C * K * |P.er k x| := by have := hg.1; gcongr
          _ = _ := by ring
      have s2 : |2 * (nVr1 P δ x * P.er1 k x)| ≤ 2 * K * K * (gd δ x / δ ^ 2) := by
        rw [abs_mul, abs_mul, abs_two]
        calc _ ≤ 2 * (K * (gd δ x / δ ^ 2) * K) := by have := hg.1; gcongr
          _ = _ := by ring
      calc _ ≤ |P.V x * nVr P δ x * P.er k x| + |2 * (nVr1 P δ x * P.er1 k x)| + |nVr2 P δ x * P.er k x - vv2 (x / δ) / (P.b * δ ^ 3)| :=
            (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ ≤ (C * K * K * (gd δ x / δ ^ 2) + C * K * |P.er k x|) + 2 * K * K * (gd δ x / δ ^ 2) + K * (gd δ x / δ ^ 2) := by gcongr
        _ = _ := by ring
    refine key.trans ?_
    calc _ ≤ (C * K * K + 2 * K * K + K) * (√δ / δ ^ 2) + C * K * N1 * (√δ / δ ^ 2) := by
          refine add_le_add (le_of_eq (by ring)) (le_mul_of_one_le_right (by positivity) hc)
      _ ≤ _ := by
          rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ 2 * K * K + K * N2 + K * k * (K + N1) + 1 := by positivity
          linarith
  · have hc := hc1 δ hδ hδ1
    have d1 : ‖H1.d (xiV P hδ hδ1 k : H1)‖ ≤ 2 * K * K / δ ^ 2 * √δ + K * N2 := by
      rw [← xiV_rel P hk hδ hδ1]
      refine L2_lay hδ (by positivity) hK.le ?_
      filter_upwards [H1.ae_eq (xiV1 P hδ hδ1 k), H1.ae_eq (P.e1 k), ae_μp_pos] with x a b hx
      rw [a, b, xiV1_f P hδ hδ1 hx.le, P.f_e hk hx.le, P.f_e1 hk hx.le]
      obtain ⟨b0, b1, -, b3, -, b5, b6, -⟩ := h δ hδ hδ1 x hx
      have hg := gd_bdd hδ hx
      have hdd : gd δ x / δ ≤ gd δ x / δ ^ 2 := by
        have : δ ^ 2 ≤ δ := by nlinarith
        exact div_le_div_of_nonneg_left hg.1 (by positivity) this
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ K * (gd δ x / δ ^ 2) * K + K * (gd δ x / δ + 1) * |P.er1 k x| := by have := hg.1; gcongr
        _ = K * (gd δ x / δ ^ 2) * K + K * (gd δ x / δ) * |P.er1 k x| + K * |P.er1 k x| := by ring
        _ ≤ K * (gd δ x / δ ^ 2) * K + K * (gd δ x / δ ^ 2) * K + K * |P.er1 k x| := by have := hg.1; gcongr
        _ = _ := by ring
    have d2 : ‖H1.toL2 (xiV P hδ hδ1 k : H1)‖ ≤ K * K / δ * √δ + K * N1 := by
      refine L2_lay hδ (by positivity) hK.le ?_
      filter_upwards [H1.ae_eq (xiV P hδ hδ1 k : H1), H1.ae_eq (P.e k), ae_μp_pos] with x a b hx
      rw [a, b, xiV_f P hδ hδ1 hx.le, P.f_e hk hx.le]
      obtain ⟨b0, b1, -, b3, -, b5, b6, -⟩ := h δ hδ hδ1 x hx
      have hg := gd_bdd hδ hx
      rw [norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ K * (gd δ x / δ + 1) * |P.er k x| := by gcongr
        _ = K * (gd δ x / δ) * |P.er k x| + K * |P.er k x| := by ring
        _ ≤ K * (gd δ x / δ) * K + K * |P.er k x| := by have := hg.1; gcongr
        _ = _ := by ring
    have d3 : nk k (xiV P hδ hδ1 k : H1) ≤ ‖H1.d (xiV P hδ hδ1 k : H1)‖ + k * ‖H1.toL2 (xiV P hδ hδ1 k : H1)‖ := by
      rw [nk, nk2]
      apply Real.sqrt_le_iff.2
      refine ⟨by positivity, ?_⟩
      nlinarith [mul_nonneg (norm_nonneg (H1.d (xiV P hδ hδ1 k : H1))) (mul_nonneg hk.le (norm_nonneg (H1.toL2 (xiV P hδ hδ1 k : H1))))]
    have hdd : √δ / δ ≤ √δ / δ ^ 2 := by
      have : δ ^ 2 ≤ δ := by nlinarith
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) this
    calc _ ≤ (2 * K * K / δ ^ 2 * √δ + K * N2) + k * (K * K / δ * √δ + K * N1) := d3.trans (by gcongr)
      _ = 2 * K * K * (√δ / δ ^ 2) + K * N2 * 1 + k * (K * K * (√δ / δ) + K * N1 * 1) := by ring
      _ ≤ 2 * K * K * (√δ / δ ^ 2) + K * N2 * (√δ / δ ^ 2) + k * (K * K * (√δ / δ ^ 2) + K * N1 * (√δ / δ ^ 2)) := by gcongr
      _ = (2 * K * K + K * N2 + K * k * (K + N1)) * (√δ / δ ^ 2) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ C * K * K + 2 * K * K + K + C * K * N1 + 1 := by positivity
          linarith

end

end Tearing
