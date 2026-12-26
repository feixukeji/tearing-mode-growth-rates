import Tearing.Flux

/-! # The constant-flux energy: residual of the trial pair -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem sec_real {a : ℝ} (ha : 0 < a) : Sec (a : ℂ) := ⟨by simpa using ha, by
  rw [Complex.norm_real, Real.norm_of_nonneg ha.le, Complex.ofReal_re]; linarith⟩

/-- The energy form with a general weight `m`:
`Q(ψ,χ) + ∫ m w w̄_* + κ ⟨ξ,ζ⟩_k`. -/
def Em (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ : ℝ) : HH →L[ℂ] HH := penOp P k (mulL m) 0 κ

theorem inner_Em (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ : ℝ) (U W : HH) :
    ⟪W, Em P k m κ U⟫ = Qs P k (HH.p1 U) (HH.p1 W) + ⟪wL P W, mulL m (wL P U)⟫ +
      κ * ipk k (HH.x U) (HH.x W) := by rw [Em, inner_penOp]; simp

theorem Em_self (P : Prof c C) (k : ℝ) {m : ℝ → ℝ} (hm : BddM m) (κ : ℝ) (U : HH) :
    ⟪U, Em P k m κ U⟫ = ((Qr P k (HH.p1 U) + wq m (wL P U) + κ * nk2 k (HH.x U) : ℝ) : ℂ) := by
  rw [inner_Em, Qs_self, inner_mulL_self hm, ipk_self]; push_cast; ring

theorem Em_symm (P : Prof c C) (k : ℝ) {m : ℝ → ℝ} (hm : BddM m) (κ : ℝ) (U W : HH) :
    ⟪U, Em P k m κ W⟫ = conj ⟪W, Em P k m κ U⟫ := by
  rw [inner_Em, inner_Em]
  simp only [map_add, map_mul, Complex.conj_ofReal, Qs_conj, ipk_conj, inner_conj_symm]
  rw [mulL_symm hm]

/-- parameters of the constant-flux layer: `σ = s/η`, `κ = s²/k²`, `a = ℓ⁻²` -/
structure CFP (P : Prof c C) (kb k E σ κ a : ℝ) : Prop where
  hk : 0 < k
  hkb : k ≤ kb
  hE : EB P k E
  hkE : (√k)⁻¹ ≤ √E
  hσ : 1 ≤ σ
  ha : E ^ 2 ≤ a
  hκ : 0 < κ
  hrel : κ * a ^ 2 = σ * P.b ^ 2

variable {P : Prof c C} {kb k E σ κ a : ℝ}

theorem CFP.E0 (h : CFP P kb k E σ κ a) : 0 < E := one_pos.trans_le h.hE.E1
theorem CFP.a1 (h : CFP P kb k E σ κ a) : 1 ≤ a := (one_le_pow₀ h.hE.E1).trans h.ha
theorem CFP.a0 (h : CFP P kb k E σ κ a) : 0 < a := one_pos.trans_le h.a1
theorem CFP.Ea (h : CFP P kb k E σ κ a) : E ≤ √a := by
  rw [← Real.sqrt_sq h.E0.le]; exact Real.sqrt_le_sqrt h.ha
theorem CFP.ka (h : CFP P kb k E σ κ a) : (√k)⁻¹ ≤ a ^ (1/4:ℝ) := by
  refine h.hkE.trans ?_
  rw [Real.sqrt_eq_rpow, show (1/4:ℝ) = 1/2 * (1/2) by norm_num, Real.rpow_mul h.a0.le]
  exact Real.rpow_le_rpow h.E0.le (by rw [← Real.sqrt_eq_rpow]; exact h.Ea) (by norm_num)
theorem CFP.sκ (h : CFP P kb k E σ κ a) : √κ = √σ * P.b / a := by
  have h1 : κ = (√σ * P.b / a) ^ 2 := by
    have := h.a0
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith [h.hσ]), eq_div_iff (by positivity)]; exact h.hrel
  have := h.a0; have := P.b_pos
  rw [h1, Real.sqrt_sq (by positivity)]

/-- the trial pair -/
def Ua (P : Prof c C) (h : CFP P kb k E σ κ a) : HH := HH.mk (P.e k) (xiA P (sec_real h.a0) k)

theorem Ua_p0 (h : CFP P kb k E σ κ a) : HH.p0 (Ua P h) = 1 := (P.outer h.hk).e0

/-- `(Q(ψ - ψ(0) e_k) + κ ‖ξ‖_k²)^{1/2}` -/
def N0 (P : Prof c C) (k κ : ℝ) (U : HH) : ℝ :=
  √(Qr P k (HH.p1 U - HH.p0 U • P.e k) + κ * nk2 k (HH.x U))

theorem sub_mem (hk : 0 < k) (ψ : H1) : ψ - H1.f ψ 0 • P.e k ∈ H10 := by
  rw [mem_H10, H1.f_sub, H1.f_smul, (P.outer hk).e0]; ring

theorem N0_rad (hk : 0 < k) (hκ : 0 ≤ κ) (U : HH) :
    0 ≤ Qr P k (HH.p1 U - HH.p0 U • P.e k) ∧ 0 ≤ κ * nk2 k (HH.x U) :=
  ⟨le_trans (by positivity) (Qr_ge P k ⟨_, sub_mem hk (HH.p1 U)⟩), mul_nonneg hκ (nk2_nonneg _ _)⟩

theorem N0_sq (hk : 0 < k) (hκ : 0 ≤ κ) (U : HH) :
    N0 P k κ U ^ 2 = Qr P k (HH.p1 U - HH.p0 U • P.e k) + κ * nk2 k (HH.x U) :=
  Real.sq_sqrt (add_nonneg (N0_rad (P := P) hk hκ U).1 (N0_rad (P := P) hk hκ U).2)

theorem N0_nonneg (U : HH) : 0 ≤ N0 P k κ U := Real.sqrt_nonneg _

theorem N0_x (hk : 0 < k) (hκ : 0 ≤ κ) (U : HH) : √κ * nk k (HH.x U) ≤ N0 P k κ U := by
  rw [nk, ← Real.sqrt_mul hκ]
  exact Real.sqrt_le_sqrt (by linarith [(N0_rad (P := P) hk hκ U).1])

theorem N0_Q (hk : 0 < k) (hκ : 0 ≤ κ) (U : HH) :
    √(Qr P k (HH.p1 U - HH.p0 U • P.e k)) ≤ N0 P k κ U :=
  Real.sqrt_le_sqrt (by linarith [(N0_rad (P := P) hk hκ U).2])

theorem Qs_smul_smul (P : Prof c C) (k : ℝ) (a : ℂ) (u : H1) : Qr P k (a • u) = ‖a‖ ^ 2 * Qr P k u := by
  have h := Qs_self P k (a • u)
  rw [Qs_smul_left, Qs_smul_right, Qs_self, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h.symm

theorem nk2_smul (k : ℝ) (a : ℂ) (u : H1) : nk2 k (a • u) = ‖a‖ ^ 2 * nk2 k u := by
  have h := ipk_self k (a • u)
  rw [ipk_smul_left, ipk_smul_right, ipk_self, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h.symm

theorem N0_smul (a : ℂ) (U : HH) : N0 P k κ (a • U) = ‖a‖ * N0 P k κ U := by
  have h1 : HH.p1 (a • U) - HH.p0 (a • U) • P.e k = a • (HH.p1 U - HH.p0 U • P.e k) := by
    rw [map_smul, map_smul, smul_sub, smul_smul]; rfl
  unfold N0
  rw [h1, map_smul, Qs_smul_smul, nk2_smul]
  rw [show ‖a‖ ^ 2 * Qr P k (HH.p1 U - HH.p0 U • P.e k) + κ * (‖a‖ ^ 2 * nk2 k (HH.x U)) =
    ‖a‖ ^ 2 * (Qr P k (HH.p1 U - HH.p0 U • P.e k) + κ * nk2 k (HH.x U)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- slip of the trial pair, pointwise bound -/
theorem wUa (h : CFP P kb k E σ κ a) : (wL P (Ua P h) : ℝ → ℂ) =ᵐ[μp] fun x => qb a x * P.er k x := by
  rw [wL_apply]; exact wv_xiA P (sec_real h.a0) h.hk

theorem wUa_le (h : CFP P kb k E σ κ a) : ∀ᵐ x ∂μp, ‖wL P (Ua P h) x‖ ≤ (1 + E * x) * ‖qb a x‖ := by
  filter_upwards [wUa h, ae_μp_pos] with x hx hx0
  rw [hx, norm_mul, mul_comm]
  gcongr
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 := h.hE.e_sub h.hk hx0.le
  have h2 := abs_sub_abs_le_abs_sub (P.er k x) 1
  rw [abs_one] at h2; linarith

/-- size of the residual -/
def rhoR (E σ a : ℝ) : ℝ := E * √σ * a ^ (-(3/4):ℝ) + σ * a ^ (-(3/4):ℝ) + √σ * a ^ (-(3/8):ℝ) +
  (√σ)⁻¹ * a ^ (-(1/4):ℝ)

/-- the kinetic residual in energy units -/
theorem kin_real (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) : ∃ K, 0 < K ∧
    ∀ (P : Prof c C) (k E σ κ a : ℝ) (h : CFP P kb k E σ κ a) (ζ : H10),
      ‖(κ:ℂ) * ipk k (HH.x (Ua P h)) ζ - σ * ⟪H1.toL2 (ζ:H1), mulL P.F (wL P (Ua P h))⟫‖ ≤
        K * (E * √σ * a ^ (-(3/4):ℝ)) * (√κ * nk k ζ) := by
  obtain ⟨K1, hK1, h1⟩ := kin_res hc hC kb hkb
  have hC0 : 0 < C := by linarith
  refine ⟨K1 * (1 / c + 2 * C), by positivity, fun P k E σ κ a h ζ => ?_⟩
  have hk := h.hk; have ha0 := h.a0; have ha1 := h.a1; have hσ0 : 0 < σ := one_pos.trans_le h.hσ
  have hE0 := h.E0; have hb := P.b_pos
  have hbc : P.b⁻¹ ≤ 1 / c := by rw [one_div]; exact inv_anti₀ hc P.b_ge
  have hbC : P.b ≤ C := P.b_le
  have hsσ : 0 < √σ := Real.sqrt_pos.2 hσ0
  have hsσ2 : √σ * √σ = σ := Real.mul_self_sqrt hσ0.le
  have hna : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  set N := √κ * nk k ζ with hN
  have hN0 : 0 ≤ N := mul_nonneg (Real.sqrt_nonneg _) (nk_nonneg _ _)
  have hζN : nk k ζ = a * P.b⁻¹ * (√σ)⁻¹ * N := by
    rw [hN, h.sκ]; field_simp
  have := h1 P k E a σ κ (sec_real ha0) hk h.hkb (by rw [hna]; exact ha1) h.hE (by exact_mod_cast h.hrel) ζ
  rw [hna, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hσ0.le, Real.norm_of_nonneg h.hκ.le] at this
  refine this.trans ?_
  have g1 : κ = √σ * P.b / a * (√σ * P.b / a) := by rw [← h.sκ, Real.mul_self_sqrt h.hκ.le]
  have g2 : a * a ^ (-(7/4):ℝ) = a ^ (-(3/4):ℝ) := by
    nth_rewrite 1 [← Real.rpow_one a]; rw [← Real.rpow_add ha0]; norm_num
  have g3 : a⁻¹ * a ^ (1/4:ℝ) = a ^ (-(3/4):ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ha0]; norm_num
  have g4 : (√σ)⁻¹ * σ = √σ := by nth_rewrite 2 [← hsσ2]; rw [inv_mul_cancel_left₀ hsσ.ne']
  rw [hζN]
  calc _ ≤ K1 * E * (a * P.b⁻¹ * (√σ)⁻¹ * N) * (σ * a ^ (-(7/4):ℝ) + κ * (a ^ (1/4:ℝ) + a ^ (1/4:ℝ))) := by
        have := h.hκ.le
        gcongr
        exact h.ka
    _ = K1 * E * N * √σ * (P.b⁻¹ * (a * a ^ (-(7/4):ℝ)) + 2 * P.b * (a⁻¹ * a ^ (1/4:ℝ))) := by
        rw [g1]
        calc _ = K1 * E * N * (P.b⁻¹ * ((√σ)⁻¹ * σ) * (a * a ^ (-(7/4):ℝ)) +
              2 * (P.b⁻¹ * P.b) * P.b * ((√σ)⁻¹ * √σ) * √σ * (a * a⁻¹) * (a⁻¹ * a ^ (1/4:ℝ))) := by ring
          _ = _ := by rw [g4, inv_mul_cancel₀ hb.ne', inv_mul_cancel₀ hsσ.ne', mul_inv_cancel₀ ha0.ne']; ring
    _ = K1 * E * N * √σ * ((P.b⁻¹ + 2 * P.b) * a ^ (-(3/4):ℝ)) := by rw [g2, g3]; ring
    _ ≤ K1 * E * N * √σ * ((1 / c + 2 * C) * a ^ (-(3/4):ℝ)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem cf_res (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) {M0 : ℝ} (hM0 : 0 ≤ M0) :
    ∃ K, 0 < K ∧ ∀ (P : Prof c C) (k E σ κ a : ℝ) (h : CFP P kb k E σ κ a) (m : ℝ → ℝ), BddM m →
      (∀ x > 0, |m x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) → ∀ W : HH, HH.p0 W = 0 →
      ‖⟪W, Em P k m κ (Ua P h)⟫‖ ≤ K * rhoR E σ a * N0 P k κ W := by
  obtain ⟨K1, hK1, h1⟩ := kin_real hc hC kb hkb
  obtain ⟨K2, hK2, h2⟩ := H10_pointwise hc hC kb hkb
  obtain ⟨K3, hK3, h3⟩ := qe_six
  have hC0 : 0 < C := by linarith
  refine ⟨K1 + 2 * K3 * K2 + 4 * K3 * M0 * K2 + K3 * M0 * C / c, by positivity,
    fun P k E σ κ a h m hm hmσ W hW => ?_⟩
  have hk := h.hk; have ha0 := h.a0; have ha1 := h.a1; have hσ0 : 0 < σ := one_pos.trans_le h.hσ
  have hE0 := h.E0; have hb := P.b_pos
  have hbc : P.b⁻¹ ≤ 1 / c := by rw [one_div]; exact inv_anti₀ hc P.b_ge
  have hbC : P.b ≤ C := P.b_le
  have hsσ : 0 < √σ := Real.sqrt_pos.2 hσ0
  have hsσ2 : √σ * √σ = σ := Real.mul_self_sqrt hσ0.le
  set N := N0 P k κ W with hN
  have hN0 : 0 ≤ N := N0_nonneg W
  set wa := wL P (Ua P h) with hwa
  have hSec := sec_real ha0
  have hna : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  -- the test function
  have hχ0 : HH.p1 W ∈ H10 := hW
  have hχN : √(Qr P k (HH.p1 W)) ≤ N := by
    have := N0_Q (P := P) (κ := κ) hk h.hκ.le W; rwa [hW, zero_smul, sub_zero] at this
  have hζN : nk k (HH.x W) ≤ a * P.b⁻¹ * (√σ)⁻¹ * N := by
    have := N0_x (P := P) (κ := κ) hk h.hκ.le W
    rw [h.sκ] at this
    calc nk k (HH.x W) = a * P.b⁻¹ * (√σ)⁻¹ * (√σ * P.b / a * nk k (HH.x W)) := by field_simp
      _ ≤ _ := by gcongr
  have hnk0 := nk_nonneg k (HH.x W)
  have pχ : ∀ x, 0 ≤ x → ‖H1.f (HH.p1 W) x‖ ≤ K2 * N * (√x + a ^ (1/4:ℝ) * min x 1) := by
    intro x hx
    refine (h2 P k hk h.hkb ⟨_, hχ0⟩ x hx).trans ?_
    have : 0 ≤ min x 1 := le_min hx zero_le_one
    calc _ ≤ K2 * (√x + a ^ (1/4:ℝ) * min x 1) * N := by gcongr; exact h.ka
      _ = _ := by ring
  have pζ : ∀ x, 0 ≤ x → ‖H1.f (HH.x W) x‖ ≤ √x * nk k (HH.x W) := fun x hx => H10_le_sqrt k (HH.p2 W) hx
  -- decomposition
  have hQ0 : Qs P k (P.e k) (HH.p1 W) = 0 := by
    rw [Qs_e P hk, show H1.f (HH.p1 W) 0 = 0 from hW]; simp
  have hbm1 : BddM (fun x => m x - σ) := by
    obtain ⟨M, hM⟩ := hm.bdd
    exact ⟨hm.meas.sub aestronglyMeasurable_const, M + |σ|, fun x hx => (abs_sub _ _).trans (by linarith [hM x hx])⟩
  have e1 : mulL m wa = (σ:ℂ) • wa + mulL (fun x => m x - σ) wa := by
    apply Lp.ext
    filter_upwards [mulL_ae hm wa, Lp.coeFn_add ((σ:ℂ) • wa) (mulL (fun x => m x - σ) wa),
      Lp.coeFn_smul (σ:ℂ) wa, mulL_ae hbm1 wa] with x b1 b2 b3 b4
    rw [b1, b2, Pi.add_apply, b3, Pi.smul_apply, b4, smul_eq_mul]; push_cast; ring
  have eW : wL P W = H1.toL2 (HH.p1 W) - mulL P.F (H1.toL2 (HH.x W)) := rfl
  have e2 : ⟪W, Em P k m κ (Ua P h)⟫ =
      ((κ:ℂ) * ipk k (xiA P hSec k : H1) (HH.x W) - σ * ⟪H1.toL2 (HH.x W), mulL P.F wa⟫) +
      ((σ:ℂ) * ⟪H1.toL2 (HH.p1 W), wa⟫ + (⟪H1.toL2 (HH.p1 W), mulL (fun x => m x - σ) wa⟫ -
        ⟪mulL P.F (H1.toL2 (HH.x W)), mulL (fun x => m x - σ) wa⟫)) := by
    rw [inner_Em, ← hwa, e1, show HH.p1 (Ua P h) = P.e k from rfl,
      show HH.x (Ua P h) = (xiA P hSec k : H1) from rfl, hQ0, inner_add_right, inner_smul_right, eW,
      inner_sub_left, inner_sub_left, mulL_symm P.bddF]
    ring
  have hwle := wUa_le h
  rw [← hwa] at hwle
  -- (1) kinetic term
  have t1 : ‖(κ:ℂ) * ipk k (xiA P hSec k : H1) (HH.x W) - σ * ⟪H1.toL2 (HH.x W), mulL P.F wa⟫‖ ≤
      K1 * (E * √σ * a ^ (-(3/4):ℝ)) * N := by
    refine (h1 P k E σ κ a h (HH.p2 W)).trans ?_
    gcongr
    exact N0_x (P := P) (κ := κ) hk h.hκ.le W
  have sx : ∀ x : ℝ, √x = x ^ (1/2:ℝ) := fun x => Real.sqrt_eq_rpow x
  -- (2)
  have t2 : ‖⟪H1.toL2 (HH.p1 W), wa⟫‖ ≤ K3 * (K2 * N * a ^ (-(3/4):ℝ) + K2 * N * a ^ (1/4:ℝ) * a ^ (-1:ℝ)) := by
    rw [L2.inner_eq]
    have := h3 a E hSec hE0.le (by rw [hna]; exact h.Ea)
      (fun x => wa x * conj ((H1.toL2 (HH.p1 W) : ℝ → ℂ) x)) 0 (K2 * N) (K2 * N * a ^ (1/4:ℝ)) 0 0 0 le_rfl
      (by positivity) (by positivity) le_rfl le_rfl le_rfl
      (by
        filter_upwards [hwle, H1.ae_eq (HH.p1 W), ae_μp_pos] with x b1 b2 hx
        rw [norm_mul, RCLike.norm_conj, b2, mul_comm]
        gcongr
        refine (pχ x hx.le).trans ?_
        rw [sx x]
        have : min x 1 ≤ x := min_le_left _ _
        calc _ ≤ K2 * N * (x ^ (1/2:ℝ) + a ^ (1/4:ℝ) * x) := by gcongr
          _ = _ := by ring)
    rw [hna] at this
    simpa using this
  -- (3)
  have t3 : ‖⟪H1.toL2 (HH.p1 W), mulL (fun x => m x - σ) wa⟫‖ ≤ K3 * M0 * (K2 * N) *
      (a ^ (-(3/4):ℝ) + a ^ (1/4:ℝ) * a ^ (-1:ℝ) + σ * a ^ (-(9/8):ℝ) + σ * a ^ (1/4:ℝ) * a ^ (-(11/8):ℝ)) := by
    rw [L2.inner_eq]
    have := h3 a E hSec hE0.le (by rw [hna]; exact h.Ea)
      (fun x => (mulL (fun x => m x - σ) wa : ℝ → ℂ) x * conj ((H1.toL2 (HH.p1 W) : ℝ → ℂ) x)) 0
      (M0 * (K2 * N)) (M0 * (K2 * N) * a ^ (1/4:ℝ)) (M0 * (K2 * N) * σ) 0 (M0 * (K2 * N) * (σ * a ^ (1/4:ℝ))) le_rfl
      (by positivity) (by positivity) (by positivity) le_rfl (by positivity)
      (by
        filter_upwards [hwle, H1.ae_eq (HH.p1 W), mulL_ae hbm1 wa, ae_μp_pos] with x b1 b2 b3 hx
        rw [norm_mul, RCLike.norm_conj, b2, b3, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have g1 := pχ x hx.le
        rw [sx x] at g1
        have g2 : min x 1 ≤ x := min_le_left _ _
        have g4 : 0 ≤ min x 1 := le_min hx.le zero_le_one
        have p1 : x ^ (3/4:ℝ) * x ^ (1/2:ℝ) = x ^ (5/4:ℝ) := by rw [← Real.rpow_add hx]; norm_num
        have p2 : x ^ (3/4:ℝ) * x = x ^ (7/4:ℝ) := by
          nth_rewrite 2 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; norm_num
        calc _ ≤ (M0 * (1 + σ * x ^ (3/4:ℝ))) * ((1 + E * x) * ‖qb a x‖) *
              (K2 * N * (x ^ (1/2:ℝ) + a ^ (1/4:ℝ) * x)) := by
              gcongr
              · exact hmσ x hx
              · refine g1.trans ?_; gcongr
          _ = _ := by rw [← p1, ← p2]; ring)
    rw [hna] at this
    refine this.trans (le_of_eq (by ring))
  -- (4)
  have t4 : ‖⟪mulL P.F (H1.toL2 (HH.x W)), mulL (fun x => m x - σ) wa⟫‖ ≤ K3 * M0 * (C * nk k (HH.x W)) *
      (a ^ (-(5/4):ℝ) + σ * a ^ (-(11/8):ℝ)) := by
    rw [L2.inner_eq]
    have := h3 a E hSec hE0.le (by rw [hna]; exact h.Ea)
      (fun x => (mulL (fun x => m x - σ) wa : ℝ → ℂ) x * conj ((mulL P.F (H1.toL2 (HH.x W)) : ℝ → ℂ) x)) 0
      0 0 0 (M0 * (C * nk k (HH.x W))) (M0 * (C * nk k (HH.x W)) * σ) le_rfl
      le_rfl le_rfl le_rfl (by positivity) (by positivity)
      (by
        filter_upwards [hwle, H1.ae_eq (HH.x W), mulL_ae hbm1 wa, mulL_ae P.bddF (H1.toL2 (HH.x W)), ae_μp_pos]
          with x b1 b2 b3 b4 hx
        rw [norm_mul, RCLike.norm_conj, b4, b2, b3, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_of_nonneg (P.F_nonneg hx.le)]
        have g1 := pζ x hx.le
        have hF1 := P.F_le_mul hx.le
        have hF2 := P.F_le x hx.le
        have hF0 := P.F_nonneg hx.le
        have hF3 : P.F x ≤ C * √x := by
          rcases le_total x 1 with hx1 | hx1
          · refine hF1.trans ?_
            gcongr
            rw [Real.le_sqrt hx.le hx.le]; nlinarith
          · refine hF2.trans ?_
            have : 1 ≤ √x := Real.one_le_sqrt.2 hx1
            nlinarith
        have p1 : x * √x = x ^ (3/2:ℝ) := by
          rw [sx, ← Real.rpow_one_add' hx.le (by norm_num)]; norm_num
        have p2 : x ^ (3/4:ℝ) * (√x * √x) = x ^ (7/4:ℝ) := by
          rw [Real.mul_self_sqrt hx.le]
          nth_rewrite 2 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; norm_num
        calc _ ≤ (M0 * (1 + σ * x ^ (3/4:ℝ))) * ((1 + E * x) * ‖qb a x‖) *
              (P.F x * (√x * nk k (HH.x W))) := by
              gcongr; exact hmσ x hx
          _ = (M0 * (P.F x * (√x * nk k (HH.x W))) + M0 * σ * x ^ (3/4:ℝ) * (P.F x * (√x * nk k (HH.x W)))) *
              ((1 + E * x) * ‖qb a x‖) := by ring
          _ ≤ (M0 * (C * x * (√x * nk k (HH.x W))) + M0 * σ * x ^ (3/4:ℝ) * (C * √x * (√x * nk k (HH.x W)))) *
              ((1 + E * x) * ‖qb a x‖) := by gcongr
          _ = _ := by rw [← p1, ← p2]; ring)
    rw [hna] at this
    refine this.trans (le_of_eq (by ring))
  have r1 : a ^ (1/4:ℝ) * a ^ (-1:ℝ) = a ^ (-(3/4):ℝ) := by rw [← Real.rpow_add ha0]; norm_num
  have r2 : a ^ (1/4:ℝ) * a ^ (-(11/8):ℝ) = a ^ (-(9/8):ℝ) := by rw [← Real.rpow_add ha0]; norm_num
  have r3 : a ^ (-(9/8):ℝ) ≤ a ^ (-(3/4):ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have r4 : a * a ^ (-(5/4):ℝ) = a ^ (-(1/4):ℝ) := by
    nth_rewrite 1 [← Real.rpow_one a]; rw [← Real.rpow_add ha0]; norm_num
  have r5 : a * a ^ (-(11/8):ℝ) = a ^ (-(3/8):ℝ) := by
    nth_rewrite 1 [← Real.rpow_one a]; rw [← Real.rpow_add ha0]; norm_num
  have y0 : 0 ≤ a ^ (-(3/4):ℝ) := by positivity
  have t2' : ‖(σ:ℂ) * ⟪H1.toL2 (HH.p1 W), wa⟫‖ ≤ 2 * K3 * K2 * (σ * a ^ (-(3/4):ℝ)) * N := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
    calc _ ≤ σ * (K3 * (K2 * N * a ^ (-(3/4):ℝ) + K2 * N * a ^ (1/4:ℝ) * a ^ (-1:ℝ))) := by gcongr
      _ = _ := by rw [mul_assoc (K2 * N) (a ^ (1/4:ℝ)), r1]; ring
  have t3' : ‖⟪H1.toL2 (HH.p1 W), mulL (fun x => m x - σ) wa⟫‖ ≤ 4 * K3 * M0 * K2 * (σ * a ^ (-(3/4):ℝ)) * N := by
    refine t3.trans ?_
    rw [mul_assoc σ (a ^ (1/4:ℝ)), r1, r2]
    calc _ ≤ K3 * M0 * (K2 * N) * (σ * a ^ (-(3/4):ℝ) + σ * a ^ (-(3/4):ℝ) + σ * a ^ (-(3/4):ℝ) + σ * a ^ (-(3/4):ℝ)) := by
          gcongr <;> exact le_mul_of_one_le_left y0 h.hσ
      _ = _ := by ring
  have t4' : ‖⟪mulL P.F (H1.toL2 (HH.x W)), mulL (fun x => m x - σ) wa⟫‖ ≤
      K3 * M0 * C / c * (√σ * a ^ (-(3/8):ℝ) + (√σ)⁻¹ * a ^ (-(1/4):ℝ)) * N := by
    refine t4.trans ?_
    calc _ ≤ K3 * M0 * (C * (a * P.b⁻¹ * (√σ)⁻¹ * N)) * (a ^ (-(5/4):ℝ) + σ * a ^ (-(11/8):ℝ)) := by gcongr
      _ = K3 * M0 * C * P.b⁻¹ * ((√σ)⁻¹ * (a * a ^ (-(5/4):ℝ)) + (√σ)⁻¹ * σ * (a * a ^ (-(11/8):ℝ))) * N := by ring
      _ = K3 * M0 * C * P.b⁻¹ * (√σ * a ^ (-(3/8):ℝ) + (√σ)⁻¹ * a ^ (-(1/4):ℝ)) * N := by
          have g4 : (√σ)⁻¹ * σ = √σ := by nth_rewrite 2 [← hsσ2]; rw [inv_mul_cancel_left₀ hsσ.ne']
          rw [r4, r5, g4]; ring
      _ ≤ K3 * M0 * C * (1 / c) * (√σ * a ^ (-(3/8):ℝ) + (√σ)⁻¹ * a ^ (-(1/4):ℝ)) * N := by gcongr
      _ = _ := by ring
  rw [e2]
  refine (norm_add_le _ _).trans ((add_le_add t1 ((norm_add_le _ _).trans (add_le_add t2'
    ((norm_sub_le _ _).trans (add_le_add t3' t4'))))).trans ?_)
  set y1 := E * √σ * a ^ (-(3/4):ℝ)
  set y2 := σ * a ^ (-(3/4):ℝ)
  set y3 := √σ * a ^ (-(3/8):ℝ)
  set y4 := (√σ)⁻¹ * a ^ (-(1/4):ℝ)
  have hy1 : 0 ≤ y1 := by positivity
  have hy2 : 0 ≤ y2 := by positivity
  have hy3 : 0 ≤ y3 := by positivity
  have hy4 : 0 ≤ y4 := by positivity
  have hr : rhoR E σ a = y1 + y2 + (y3 + y4) := by unfold rhoR; ring
  rw [hr]
  set k1 := K1
  set k4 := K3 * M0 * C / c
  have hk1 : 0 ≤ k1 := by positivity
  have hk4 : 0 ≤ k4 := by positivity
  have hk2 : 0 ≤ 2 * K3 * K2 := by positivity
  have hk3 : 0 ≤ 4 * K3 * M0 * K2 := by positivity
  calc _ = (k1 * y1 + (2 * K3 * K2 + 4 * K3 * M0 * K2) * y2 + k4 * (y3 + y4)) * N := by ring
    _ ≤ ((k1 + 2 * K3 * K2 + 4 * K3 * M0 * K2 + k4) * (y1 + y2 + (y3 + y4))) * N := by
        gcongr
        nlinarith [mul_nonneg hk1 hy2, mul_nonneg hk1 (add_nonneg hy3 hy4), mul_nonneg hk4 hy1, mul_nonneg hk4 hy2,
          mul_nonneg (add_nonneg hk2 hk3) hy1, mul_nonneg (add_nonneg hk2 hk3) (add_nonneg hy3 hy4)]

end

end Tearing
