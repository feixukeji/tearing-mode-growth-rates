import Tearing.CFA
import Tearing.Hardy

/-! # The energy used for the diffusing background: coercivity -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem exp_w_int {a : ℝ} (ha : 0 < a) : IntegrableOn (fun x : ℝ => Real.exp (-(a * x))) (Ioi 0) ∧ ∫ x in Ioi (0:ℝ), Real.exp (-(a * x)) = 1 / a := by
  have h := integral_exp_mul_Ioi (show -a < 0 by linarith) 0
  have h2 := integrableOn_exp_mul_Ioi (show -a < 0 by linarith) 0
  simp only [neg_mul] at h h2
  refine ⟨h2, h.trans ?_⟩
  simp

/-- `L²` norm of a decaying function times a function growing like `1 + √x` -/
theorem wt_L2 {c' : ℝ} (hc' : 0 < c') : ∃ K, 0 < K ∧ ∀ (u : H1) (m : ℝ → ℝ) (S G : ℝ), 0 ≤ S → 0 ≤ G → BddM m →
    (∀ x, 0 ≤ x → |m x| ≤ S * Real.exp (-(c' * x))) → (∀ x, 0 ≤ x → ‖H1.f u x‖ ≤ G * (1 + √x)) → ‖mulL m (H1.toL2 u)‖ ≤ K * S * G := by
  refine ⟨√(2 * (1 + 1 / c') * (1 / c')), by positivity, fun u m S G hS hG hb hm hu => ?_⟩
  obtain ⟨i1, i2⟩ := exp_w_int hc'
  refine L2_norm_le_of (G := fun x => (S * G) ^ 2 * (2 * (1 + 1 / c')) * Real.exp (-(c' * x))) (by positivity) ?_ (i1.const_mul _) ?_
  · filter_upwards [mulL_ae hb (H1.toL2 u), H1.ae_eq u, ae_μp_pos] with x a b hx
    rw [a, b, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hm x hx.le; have h2 := hu x hx.le
    have h3 : (1 + √x) ^ 2 ≤ 2 * (1 + x) := by nlinarith [Real.sq_sqrt hx.le, sq_nonneg (1 - √x)]
    have h4 : (1 + x) * Real.exp (-(c' * x)) ≤ 1 + 1 / c' := by
      have e1 : Real.exp (-(c' * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have e2 : c' * x * Real.exp (-(c' * x)) ≤ 1 := by
        calc _ ≤ Real.exp (c' * x) * Real.exp (-(c' * x)) := by gcongr; linarith [Real.add_one_le_exp (c' * x)]
          _ = 1 := by rw [← Real.exp_add]; simp
      have e3 : x * Real.exp (-(c' * x)) ≤ 1 / c' := by rw [le_div_iff₀ hc']; linarith
      linarith
    have h5 : 0 ≤ Real.exp (-(c' * x)) := (Real.exp_pos _).le
    calc (|m x| * ‖H1.f u x‖) ^ 2 ≤ (S * Real.exp (-(c' * x)) * (G * (1 + √x))) ^ 2 := by gcongr
      _ = (S * G) ^ 2 * (Real.exp (-(c' * x)) ^ 2 * (1 + √x) ^ 2) := by ring
      _ ≤ (S * G) ^ 2 * (Real.exp (-(c' * x)) ^ 2 * (2 * (1 + x))) := by gcongr
      _ = (S * G) ^ 2 * 2 * ((1 + x) * Real.exp (-(c' * x))) * Real.exp (-(c' * x)) := by ring
      _ ≤ (S * G) ^ 2 * 2 * (1 + 1 / c') * Real.exp (-(c' * x)) := by gcongr
      _ = _ := by ring
  · rw [integral_const_mul, i2]
    have e : (√(2 * (1 + 1 / c') * (1 / c')) * S * G) ^ 2 = (2 * (1 + 1 / c') * (1 / c')) * (S * G) ^ 2 := by
      rw [mul_assoc, mul_pow, Real.sq_sqrt (by positivity)]
    rw [e]; exact le_of_eq (by ring)

/-- mean over `(0,a)` -/
def mnL (a : ℝ) : L2 →L[ℂ] ℂ := ((a⁻¹ : ℝ) : ℂ) • innerSL ℂ (indicatorConstLp 2 (measurableSet_Ioo (a := (0:ℝ)) (b := a)) (by
  refine ((Measure.restrict_apply_le _ _).trans_lt ?_).ne; simp) (1 : ℂ) : L2)

theorem mnL_apply {a : ℝ} (g : L2) : mnL a g = ((a⁻¹ : ℝ) : ℂ) * ∫ x in Ioo 0 a, g x := by
  unfold mnL
  rw [smul_apply, innerSL_apply_apply, L2.inner_indicatorConstLp_eq_inner_setIntegral]
  have : (μp).restrict (Ioo 0 a) = volume.restrict (Ioo 0 a) := by
    rw [Measure.restrict_restrict measurableSet_Ioo]; congr 1; exact inter_eq_left.2 fun x (hx : x ∈ Ioo 0 a) => hx.1
  rw [this]; simp

theorem mnL_le {a : ℝ} (ha : 0 < a) (g : L2) : ‖mnL a g‖ ≤ (√a)⁻¹ * ‖g‖ := by
  unfold mnL
  rw [smul_apply, innerSL_apply_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (indicatorConstLp 2 (measurableSet_Ioo (a := (0:ℝ)) (b := a)) (by
    refine ((Measure.restrict_apply_le _ _).trans_lt ?_).ne; simp) (1 : ℂ) : L2) g
  have h2 : ‖(indicatorConstLp 2 (measurableSet_Ioo (a := (0:ℝ)) (b := a)) (by
    refine ((Measure.restrict_apply_le _ _).trans_lt ?_).ne; simp) (1 : ℂ) : L2)‖ = √a := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    have : (μp).real (Ioo 0 a) = a := by
      rw [Measure.real, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (show Ioo 0 a ⊆ Ioi 0 from fun x hx => hx.1), Real.volume_Ioo]
      simp [ha.le]
    rw [this, norm_one, one_mul, Real.sqrt_eq_rpow]; norm_num
  rw [h2] at h1
  have h3 : a⁻¹ * √a = (√a)⁻¹ := by
    have : 0 < √a := by positivity
    field_simp; exact Real.sq_sqrt ha.le
  calc _ ≤ a⁻¹ * (√a * ‖g‖) := by gcongr
    _ = _ := by rw [← mul_assoc, h3]

theorem mnL_f {a : ℝ} (u : H1) : mnL a (H1.toL2 u) = ((a⁻¹ : ℝ) : ℂ) * ∫ x in Ioo 0 a, H1.f u x := by
  rw [mnL_apply]; congr 1
  refine integral_congr_ae ?_
  exact ae_mono (Measure.restrict_mono (show Ioo 0 a ⊆ Ioi 0 from fun x hx => hx.1) le_rfl) (H1.ae_eq u)

theorem mnL_pt {a : ℝ} (ha : 0 < a) (u : H1) (p : ℂ) {G : ℝ} (h : ∀ x, 0 ≤ x → x ≤ a → ‖H1.f u x - p‖ ≤ G) : ‖mnL a (H1.toL2 u) - p‖ ≤ G := by
  rw [mnL_f]
  have i1 : IntegrableOn (H1.f u) (Ioo 0 a) := ((H1.f_continuous u).continuousOn.integrableOn_Icc (a := 0) (b := a)).mono_set Ioo_subset_Icc_self
  have i2 : IntegrableOn (fun _ : ℝ => p) (Ioo 0 a) := integrableOn_const (by simp)
  have e : ((a⁻¹ : ℝ) : ℂ) * (∫ x in Ioo 0 a, H1.f u x) - p = ((a⁻¹ : ℝ) : ℂ) * ∫ x in Ioo 0 a, (H1.f u x - p) := by
    rw [integral_sub i1 i2, setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha.le, mul_sub]
    congr 1
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne']; simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo 0 a) (f := fun x => H1.f u x - p) (C := G) (by simp) fun x hx => h x hx.1.le hx.2.le
  rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha.le] at this
  calc _ ≤ a⁻¹ * (G * a) := by gcongr
    _ = G := by field_simp

variable {c C : ℝ}

/-- magnetic part of the energy, `Q(ψ) + (C₁/k)|P_a ψ|²` -/
def XC (P : Prof c C) (k a C1 : ℝ) (ψ : H1) : ℝ := Qr P k ψ + C1 / k * ‖mnL a (H1.toL2 ψ)‖ ^ 2

set_option maxHeartbeats 1000000 in
/-- coercivity (`(8.4)`–`(8.5)` of the paper) -/
theorem XC_coer (hc : 0 < c) (hC : 1 ≤ C) (kb : ℝ) (hkb : 0 < kb) : ∃ t0 > 0, ∃ C1 > 0, ∃ K, 1 ≤ K ∧ t0 * kb ≤ 1 ∧
    ∀ (P : Prof c C) (k : ℝ), 0 < k → k ≤ kb → ∀ ψ : H1,
      0 ≤ XC P k (t0 * k) C1 ψ ∧
      ‖mnL (t0 * k) (H1.toL2 ψ)‖ ≤ K * √(k * XC P k (t0 * k) C1 ψ) ∧
      (∀ x, 0 ≤ x → ‖H1.f ψ x‖ ≤ K * √(XC P k (t0 * k) C1 ψ / k) * (1 + √x)) ∧
      ‖mulL P.V (H1.toL2 ψ)‖ ≤ K * √(XC P k (t0 * k) C1 ψ / k) ∧
      nk2 k ψ ≤ K / k * XC P k (t0 * k) C1 ψ := by
  obtain ⟨K1, hK1, h1⟩ := EB_of hc hC kb hkb
  obtain ⟨K2, hK2, h2⟩ := H10_pointwise hc hC kb hkb
  obtain ⟨K3, hK3, h3⟩ := wt_L2 hc
  have hC0 : 0 < C := by linarith
  -- `t₀`
  set t0 := min (1 / kb) (min (1 / (2 * K1)) (1 / (64 * K1 * K2 ^ 2 + 1))) with ht0
  have ht : 0 < t0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have t1 : t0 * kb ≤ 1 := by
    calc _ ≤ 1 / kb * kb := by gcongr; exact min_le_left _ _
      _ = 1 := by field_simp
  have t2 : K1 * t0 ≤ 1 / 2 := by
    calc _ ≤ K1 * (1 / (2 * K1)) := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = _ := by field_simp
  have t3 : 64 * K1 * K2 ^ 2 * t0 ≤ 1 := by
    calc _ ≤ 64 * K1 * K2 ^ 2 * (1 / (64 * K1 * K2 ^ 2 + 1)) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have t4 : t0 ≤ 1 := by nlinarith
  obtain ⟨K4, hK4, h4⟩ := wt_L2 (half_pos hc)
  set K5 := 4 * K1 + 2 * K2 * (1 + √kb) with hK5
  have hK50 : 0 < K5 := by positivity
  refine ⟨t0, ht, 16 * K1, by positivity, 1 + K5 + K3 * C * K5 + (kb + C * (K4 * 1 * K5) ^ 2), by
    have : 0 ≤ K5 + K3 * C * K5 + (kb + C * (K4 * 1 * K5) ^ 2) := by positivity
    linarith, t1, fun P k hk hkb' ψ => ?_⟩
  obtain ⟨hE, -, hD⟩ := h1 P k hk hkb'
  set a := t0 * k with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := le_trans (by rw [ha]; gcongr) t1
  set X := XC P k a (16 * K1) ψ with hX
  have hXd : X = Qr P k ψ + 16 * K1 / k * ‖mnL a (H1.toL2 ψ)‖ ^ 2 := rfl
  set μ := ‖mnL a (H1.toL2 ψ)‖ with hμ
  have hμ0 : 0 ≤ μ := norm_nonneg _
  set p := H1.f ψ 0 with hp
  have hvm : ψ - p • P.e k ∈ H10 := by rw [mem_H10, H1.f_sub, H1.f_smul, (P.outer hk).e0, ← hp]; ring
  set v : H10 := ⟨ψ - p • P.e k, hvm⟩ with hv
  have hvc : (v : H1) = ψ - p • P.e k := rfl
  have hQ := Q_split P hk ψ
  rw [← hp, ← hvc] at hQ
  have hqv : 0 ≤ Qr P k v := le_trans (by positivity) (Qr_ge P k v)
  set q := √(Qr P k v) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = Qr P k v := Real.sq_sqrt hqv
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hsk2 : √k ^ 2 = k := Real.sq_sqrt hk.le
  have hst : √t0 ^ 2 = t0 := Real.sq_sqrt ht.le
  have hst1 : t0 ≤ √t0 := by have : √t0 ≤ 1 := Real.sqrt_le_one.2 t4; nlinarith [Real.sqrt_nonneg t0]
  have hvp := h2 P k hk hkb' v
  -- mean of `v`
  have m1 : ‖mnL a (H1.toL2 (v:H1))‖ ≤ 2 * K2 * (√t0 * √k) * q := by
    have := mnL_pt ha0 (v:H1) 0 (G := 2 * K2 * (√t0 * √k) * q) fun x hx hxa => by
      rw [sub_zero]
      refine (hvp x hx).trans ?_
      have e1 : √x ≤ √t0 * √k := by rw [← Real.sqrt_mul ht.le]; exact Real.sqrt_le_sqrt hxa
      have e2 : (√k)⁻¹ * min x 1 ≤ √t0 * √k := by
        calc _ ≤ (√k)⁻¹ * (√t0 * k) := by gcongr; exact (min_le_left _ _).trans (hxa.trans (by rw [ha]; gcongr))
          _ = √t0 * √k := by nth_rw 2 [← hsk2]; field_simp
      calc _ ≤ K2 * (√t0 * √k + √t0 * √k) * q := by gcongr
        _ = _ := by ring
    rwa [sub_zero] at this
  -- mean of `e`
  have m2 : ‖mnL a (H1.toL2 (P.e k)) - 1‖ ≤ 1 / 2 := by
    refine mnL_pt ha0 (P.e k) 1 fun x hx hxa => ?_
    have e1 := hE.e_sub hk hx
    rw [P.f_e hk hx, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine e1.trans ?_
    calc _ ≤ K1 / k * a := by gcongr
      _ = K1 * t0 := by rw [ha]; field_simp
      _ ≤ _ := t2
  have m3 : 1 / 2 ≤ ‖mnL a (H1.toL2 (P.e k))‖ := by
    have := norm_sub_norm_le (1:ℂ) (1 - mnL a (H1.toL2 (P.e k)))
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
  have m4 : ‖p‖ ≤ 2 * μ + 4 * K2 * (√t0 * √k) * q := by
    have e1 : p * mnL a (H1.toL2 (P.e k)) = mnL a (H1.toL2 ψ) - mnL a (H1.toL2 (v:H1)) := by
      rw [hvc]; simp only [map_sub, map_smul, smul_eq_mul]; ring
    have e2 := norm_sub_le (mnL a (H1.toL2 ψ)) (mnL a (H1.toL2 (v:H1)))
    rw [← e1, norm_mul] at e2
    have e3 := mul_le_mul_of_nonneg_left m3 (norm_nonneg p)
    linarith
  have m5 : ‖p‖ ^ 2 ≤ 8 * μ ^ 2 + 32 * K2 ^ 2 * t0 * k * q ^ 2 := by
    calc _ ≤ (2 * μ + 4 * K2 * (√t0 * √k) * q) ^ 2 := by gcongr
      _ ≤ 2 * (2 * μ) ^ 2 + 2 * (4 * K2 * (√t0 * √k) * q) ^ 2 := by nlinarith [sq_nonneg (2 * μ - 4 * K2 * (√t0 * √k) * q)]
      _ = 8 * μ ^ 2 + 32 * K2 ^ 2 * (√t0 ^ 2) * (√k ^ 2) * q ^ 2 := by ring
      _ = _ := by rw [hst, hsk2]
  have m6 : q ^ 2 / 2 + 8 * K1 / k * μ ^ 2 ≤ X := by
    have e1 : P.D k * ‖p‖ ^ 2 ≤ K1 / k * (8 * μ ^ 2 + 32 * K2 ^ 2 * t0 * k * q ^ 2) := by
      calc _ ≤ K1 / k * ‖p‖ ^ 2 := by gcongr; exact (le_abs_self _).trans hD
        _ ≤ _ := by gcongr
    have e2 : K1 / k * (8 * μ ^ 2 + 32 * K2 ^ 2 * t0 * k * q ^ 2) = 8 * K1 / k * μ ^ 2 + (64 * K1 * K2 ^ 2 * t0) * q ^ 2 / 2 := by field_simp; ring
    have e3 : (64 * K1 * K2 ^ 2 * t0) * q ^ 2 ≤ 1 * q ^ 2 := by gcongr
    have e4 : 16 * K1 / k * μ ^ 2 = 8 * K1 / k * μ ^ 2 + 8 * K1 / k * μ ^ 2 := by ring
    rw [hXd, hQ, e4, ← hq2]; linarith
  have hX0 : 0 ≤ X := le_trans (by positivity) m6
  have a0 : 0 ≤ 8 * K1 / k * μ ^ 2 := by positivity
  have a1 : q ^ 2 ≤ 2 * X := by nlinarith
  have a2 : μ ^ 2 ≤ k * X := by
    have : 8 * K1 / k * μ ^ 2 ≤ X := by nlinarith [sq_nonneg q]
    rw [div_mul_eq_mul_div, div_le_iff₀ hk] at this
    nlinarith [sq_nonneg μ]
  have a3 : ‖p‖ ^ 2 ≤ 10 * (k * X) := by
    have : 32 * K2 ^ 2 * t0 * k * q ^ 2 ≤ 1 * (k * (2 * X)) := by
      have : 32 * K2 ^ 2 * t0 ≤ 1 := by nlinarith [show 0 ≤ K2 ^ 2 * t0 by positivity]
      calc _ = 32 * K2 ^ 2 * t0 * (k * q ^ 2) := by ring
        _ ≤ _ := by gcongr
    linarith
  set Y := √(X / k) with hY
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hY2 : Y ^ 2 = X / k := Real.sq_sqrt (by positivity)
  have hYX : k ^ 2 * Y ^ 2 = k * X := by rw [hY2]; field_simp
  have hYX' : (√k * Y) ^ 2 = X := by rw [mul_pow, hsk2, hY2]; field_simp
  have b1 : μ ≤ √(k * X) := Real.le_sqrt_of_sq_le a2
  have b2 : ‖p‖ ≤ 4 * (k * Y) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, hYX]; nlinarith [show 0 ≤ k * X by positivity]
  have b3 : q ≤ 2 * (√k * Y) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, hYX']; linarith
  have pt : ∀ x, 0 ≤ x → ‖H1.f ψ x‖ ≤ K5 * Y * (1 + √x) := fun x hx => by
    have e0 : H1.f ψ x = p * H1.f (P.e k) x + H1.f (v:H1) x := by rw [hvc, H1.f_sub, H1.f_smul]; ring
    have e1 : ‖H1.f (P.e k) x‖ ≤ K1 / k := by
      rw [P.f_e hk hx, Complex.norm_real, Real.norm_eq_abs]; exact hE.e_le x hx
    have hsx := Real.sqrt_nonneg x
    have e2 : ‖H1.f (v:H1) x‖ ≤ 2 * K2 * (1 + √kb) * Y * (1 + √x) := by
      refine (hvp x hx).trans ?_
      calc K2 * (√x + (√k)⁻¹ * min x 1) * q ≤ K2 * (√x + (√k)⁻¹ * 1) * (2 * (√k * Y)) := by gcongr; exact min_le_right _ _
        _ = 2 * K2 * (√x * √k + 1) * Y := by field_simp
        _ ≤ 2 * K2 * (√x * √kb + 1) * Y := by gcongr
        _ ≤ 2 * K2 * ((1 + √kb) * (1 + √x)) * Y := by gcongr; nlinarith [Real.sqrt_nonneg kb]
        _ = _ := by ring
    rw [e0]
    calc _ ≤ ‖p‖ * ‖H1.f (P.e k) x‖ + ‖H1.f (v:H1) x‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 4 * (k * Y) * (K1 / k) + 2 * K2 * (1 + √kb) * Y * (1 + √x) := by gcongr
      _ = 4 * K1 * Y * 1 + 2 * K2 * (1 + √kb) * Y * (1 + √x) := by field_simp
      _ ≤ 4 * K1 * Y * (1 + √x) + 2 * K2 * (1 + √kb) * Y * (1 + √x) := by gcongr; linarith
      _ = _ := by rw [hK5]; ring
  have n0 : 0 ≤ K5 + K3 * C * K5 + (kb + C * (K4 * 1 * K5) ^ 2) := by positivity
  refine ⟨hX0, ?_, fun x hx => ?_, ?_, ?_⟩
  · refine b1.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith))
  · refine (pt x hx).trans ?_
    gcongr
    have : 0 ≤ K3 * C * K5 + (kb + C * (K4 * 1 * K5) ^ 2) := by positivity
    linarith
  · refine (h3 ψ P.V C (K5 * Y) hC0.le (by positivity) P.bddV P.V_dec pt).trans ?_
    calc _ = K3 * C * K5 * Y := by ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ (kb + C * (K4 * 1 * K5) ^ 2) := by positivity
        linarith
  · -- the potential energy
    have hme : BddM (fun x => Real.exp (-(c / 2 * x))) := .of_continuous (by fun_prop) ⟨1, fun x hx => by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by have := mul_pos (half_pos hc) hx; linarith)⟩
    have w1 := h4 ψ (fun x => Real.exp (-(c / 2 * x))) 1 (K5 * Y) zero_le_one (by positivity) hme (fun x _ => by rw [abs_of_pos (Real.exp_pos _), one_mul]) pt
    have w2 : Vq P ψ ≤ C * ‖mulL (fun x => Real.exp (-(c / 2 * x))) (H1.toL2 ψ)‖ ^ 2 := by
      rw [L2.norm_sq, ← integral_const_mul]
      refine integral_mono_ae (Vq_integrable P ψ) (((L2.memLp _).norm.integrable_sq).const_mul C) ?_
      filter_upwards [mulL_ae hme (H1.toL2 ψ), H1.ae_eq ψ, ae_μp_pos] with x e1 e2 hx
      rw [e1, e2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul, ← mul_assoc]
      have : ((2:ℕ):ℝ) * (-(c / 2 * x)) = -(c * x) := by push_cast; ring
      rw [this]
      gcongr
      exact (le_abs_self _).trans (P.V_dec x hx.le)
    have w3 : nk2 k ψ = Qr P k ψ + Vq P ψ := by unfold Qr; ring
    have w4 : Qr P k ψ ≤ X := by rw [hXd]; have : 0 ≤ 16 * K1 / k * μ ^ 2 := by positivity
                                 linarith
    calc nk2 k ψ ≤ X + C * (K4 * 1 * (K5 * Y)) ^ 2 := by
          rw [w3]; exact add_le_add w4 (w2.trans (by gcongr))
      _ = X + C * (K4 * 1 * K5) ^ 2 * Y ^ 2 := by ring
      _ = (k + C * (K4 * 1 * K5) ^ 2) / k * X := by rw [hY2]; field_simp
      _ ≤ _ := by
        have : 0 ≤ K5 + K3 * C * K5 := by positivity
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hk.le) hX0

end

end Tearing
