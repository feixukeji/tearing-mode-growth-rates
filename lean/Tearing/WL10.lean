import Tearing.WL9

/-! # Whole line, near the fastest wavenumber: bounds of the trial pair and of test functions -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- pointwise bounds of one side of a pair -/
structure TB (k δ T : ℝ) (W : HS) : Prop where
  T0 : 0 ≤ T
  chi : ∀ x, 0 ≤ x → ‖H1.f (HS.p W) x‖ ≤ T * √δ * (1 + x / δ)
  zet : ∀ x, 0 ≤ x → ‖H1.f (HS.x W) x‖ ≤ T / δ * (√x + √δ)
  kin : δ * nk k (HS.x W) ≤ T

/-- `y₂' - q + α y₁' + (α-1) R'` -/
def Dz {P : Prof c C} {Ko Ki l0 l1 k δ l : ℝ} (h : TQ P Ko Ki l0 l1 k δ l) (α : ℝ) : L2 :=
  H1.d (ZA h) - H1.toL2 (QB h) + (α:ℂ) • H1.d (YA h) + ((α - 1 : ℝ) : ℂ) • H1.d (RB P)

theorem YA_norm (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 : ℝ} (hKo : 1 ≤ Ko) : ∃ K, 1 ≤ K ∧
    ∀ (P : Prof c C) (k δ l : ℝ) (h : TQ P Ko Ki l0 l1 k δ l), ‖H1.d (YA h)‖ ≤ K ∧ k * ‖H1.toL2 (YA h)‖ ≤ K := by
  obtain ⟨K2, hK2, h2⟩ := y1_bounds hc hC Ko hKo
  have hsc : 0 < √(c / 2) := by positivity
  have hKs : 0 < K2 / √(c / 2) := by positivity
  refine ⟨K2 / √(c / 2) + 2 * K2, by linarith, fun P k δ l h => ?_⟩
  have hk := h.hk; have hk1 := h.hk1
  obtain ⟨b2, b3⟩ := h2 P k hk hk1 h.hO
  have hK20 : 0 ≤ K2 := zero_le_one.trans hK2
  have hsk : √k * √k = k := Real.mul_self_sqrt hk.le
  have hsk0 : 0 < √k := Real.sqrt_pos.2 hk
  have hsk1 : √k ≤ 1 := by rw [Real.sqrt_le_one]; exact hk1
  have cY : ContinuousOn (y1' P k) (Ioi 0) := by
    intro x hx
    have hF := (P.F_pos hx).ne'
    exact ((((nO1_cont P k).continuousAt).div P.F_cont.continuousAt hF).sub
      ((((nO_cont P k).continuousAt).mul P.F1_cont.continuousAt).div (P.F_cont.continuousAt.pow 2) (pow_ne_zero 2 hF))).continuousWithinAt
  have n2 : ‖H1.d (YA h)‖ ≤ K2 / √(c / 2) + K2 := by
    refine ((memLp_exp2 cY (a1 := c / 2) (a2 := k) (by positivity) hk hK20 (by positivity) b3).2 _ H1.ofR_d).trans ?_
    gcongr
    rw [div_le_iff₀ hsk0]
    have := mul_le_mul_of_nonneg_left hsk1 hsk0.le
    nlinarith
  have n4 : k * ‖H1.toL2 (YA h)‖ ≤ 2 * K2 := by
    have := (memLp_exp2 ((y1_mem h).1.mono Ioi_subset_Ici_self) (a1 := k / 2) (a2 := 1) (by positivity) one_pos hK20 le_rfl
      fun x hx => ((b2 x (le_of_lt hx)).2).trans (by simp)).2 (H1.toL2 (YA h)) (by
        filter_upwards [H1.ae_eq (YA h), ae_μp_pos] with x d hx
        rw [d, YA, H1.ofR_f (le_of_lt hx)])
    rw [zero_div, add_zero] at this
    have e : √k / 2 ≤ √(k / 2) := by
      apply Real.le_sqrt_of_sq_le; rw [div_pow, Real.sq_sqrt hk.le]; linarith
    calc _ ≤ k * (K2 / √(k / 2)) := by gcongr
      _ ≤ k * (K2 / (√k / 2)) := by gcongr
      _ = 2 * K2 * √k := by rw [div_div_eq_mul_div]; nth_rewrite 1 [← hsk]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsk1
  exact ⟨by linarith, by linarith⟩

/-- norms of the remainder -/
theorem Dz_norm (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) : ∃ K, 1 ≤ K ∧
    ∀ (P : Prof c C) (k δ l α : ℝ) (h : TQ P Ko Ki l0 l1 k δ l), 0 ≤ α → α ≤ 2 →
      ‖Dz h α‖ ≤ K ∧ k * ‖H1.toL2 (xsS h α)‖ ≤ K := by
  obtain ⟨K1, hK1, h1⟩ := RA_norm (l0 := l0) (l1 := l1) hc hC hKo hKi
  obtain ⟨K2, hK2, h2⟩ := YA_norm (Ki := Ki) (l0 := l0) (l1 := l1) hc hC hKo
  have hR : 0 < Rk c C := by have : 0 < C := by linarith
                             unfold Rk Kr; positivity
  refine ⟨K1 + K2 + 2 * Rk c C, by linarith, fun P k δ l α h h0 h2' => ?_⟩
  obtain ⟨a1, a2⟩ := h1 P k δ l h
  obtain ⟨b1, b2⟩ := h2 P k δ l h
  obtain ⟨d1, d2⟩ := RB_norm P
  have hα : ‖((α - 1 : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have key : ∀ a y r : L2, ‖a + (α:ℂ) • y + ((α - 1 : ℝ) : ℂ) • r‖ ≤ ‖a + y‖ + ‖y‖ + ‖r‖ := fun a y r => by
    have e : a + (α:ℂ) • y + ((α - 1 : ℝ) : ℂ) • r = (a + y) + ((α - 1 : ℝ) : ℂ) • y + ((α - 1 : ℝ) : ℂ) • r := by
      push_cast; module
    rw [e]
    refine norm_add₃_le.trans (add_le_add (add_le_add le_rfl ?_) ?_)
    · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hα
    · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hα
  constructor
  · refine (key _ _ _).trans ?_
    linarith
  · have e : H1.toL2 (xsS h α) = H1.toL2 (ZA h) + (α:ℂ) • H1.toL2 (YA h) + ((α - 1 : ℝ) : ℂ) • H1.toL2 (RB P) := by
      rw [xsS, map_add, map_add, map_smul, map_smul]
    rw [e]
    have hk := h.hk
    calc _ ≤ k * (‖H1.toL2 (ZA h) + H1.toL2 (YA h)‖ + ‖H1.toL2 (YA h)‖ + ‖H1.toL2 (RB P)‖) := by gcongr; exact key _ _ _
      _ = k * ‖H1.toL2 (ZA h + YA h)‖ + k * ‖H1.toL2 (YA h)‖ + k * ‖H1.toL2 (RB P)‖ := by rw [map_add]; ring
      _ ≤ K1 + K2 + 1 * (2 * Rk c C) := by gcongr; exact h.hk1
      _ = _ := by ring

/-- the interior residual is `O(√δ δ^{1/4})` -/
theorem Rz_bound (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 M0 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hM0 : 0 ≤ M0) : ∃ K, 1 ≤ K ∧
    ∀ (P : Prof c C) (k δ l σ κ α : ℝ) (m : ℝ → ℝ) (h : TQ P Ko Ki l0 l1 k δ l), 0 ≤ α → α ≤ 2 → σ = l / δ ^ 2 → κ = (l * P.b * δ) ^ 2 →
      (∀ x > 0, |m x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) → ∀ (W : HS) (T : ℝ), TB k δ T W →
      ‖Rz h α σ κ m W‖ ≤ K * (√δ * δ ^ (1/4:ℝ)) * T := by
  obtain ⟨K2, hK2, h2⟩ := rs1_bound (Ko := Ko) hc hC hKi hl0 hl01 hM0
  obtain ⟨K3, hK3, h3⟩ := rs2_bound (Ko := Ko) hc hC hKi hl0 hl01 hM0
  obtain ⟨K3', hK3', h3'⟩ := rs2_bound0 (Ko := Ko) hc hC hKi hl0 hl01 hM0
  obtain ⟨K4, hK4, h4⟩ := Dz_norm (l0 := l0) (l1 := l1) hc hC hKo hKi
  have hC0 : 0 < C := by linarith
  have hl1 : 0 < l1 := hl0.trans_le hl01
  refine ⟨K2 + (K3 + K3') + 2 * (l1 * C) ^ 2 * K4, by have : 0 ≤ 2 * (l1 * C) ^ 2 * K4 := by positivity
                                                      linarith, fun P k δ l σ κ α m h h0 h2' hσ hκ hms W T hT => ?_⟩
  have hδ := h.hδ; have hδ1 := h.hδ1; have hl := h.l_pos; have hb := P.b_pos
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hT0 := hT.T0
  obtain ⟨G1, g1, g2, g3⟩ := h2 P k δ l σ m h hσ hms
  obtain ⟨G2, f1, f2, f3⟩ := h3 P k δ l σ κ m h hσ hκ hms
  obtain ⟨G3, f1', f2', f3'⟩ := h3' P k δ l σ κ m h hσ hκ hms
  obtain ⟨r1, r2⟩ := h4 P k δ l α h h0 h2'
  have hd14 : 0 < δ ^ (1/4:ℝ) := by positivity
  have hδs : δ ≤ √δ * δ ^ (1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hδ]
    nth_rewrite 1 [← Real.rpow_one δ]; exact dpow hδ hδ1 (by norm_num)
  have b1 : ‖∫ x in Ioi (0:ℝ), conj (H1.f (HS.p W) x) * (rs1 P k δ l σ m x : ℂ)‖ ≤ K2 * (√δ * δ ^ (1/4:ℝ)) * T := by
    refine int_bound (g := fun x => √δ * T * G1 x) (fun x hx => ?_) (g1.const_mul _) ?_
    · rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (T * √δ * (1 + x / δ)) * |rs1 P k δ l σ m x| := by gcongr; exact hT.chi x hx.le
        _ = √δ * T * ((1 + x / δ) * |rs1 P k δ l σ m x|) := by ring
        _ ≤ _ := by gcongr; exact g3 x hx
    · rw [integral_const_mul]
      calc _ ≤ √δ * T * (K2 * δ ^ (1/4:ℝ)) := by gcongr
        _ = _ := by ring
  have b2 : ‖∫ x in Ioi (0:ℝ), conj (H1.f (HS.x W) x) * (rs2 P δ l σ κ m x : ℂ)‖ ≤ (K3 + K3') * (√δ * δ ^ (1/4:ℝ)) * T := by
    refine int_bound (g := fun x => T / δ * (G2 x + G3 x)) (fun x hx => ?_) ((f1.add f1').const_mul _) ?_
    · rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (T / δ * (√x + √δ)) * |rs2 P δ l σ κ m x| := by gcongr; exact hT.zet x hx.le
        _ = T / δ * (√x * |rs2 P δ l σ κ m x| + √δ * |rs2 P δ l σ κ m x|) := by ring
        _ ≤ _ := by gcongr; exacts [f3 x hx, f3' x hx]
    · rw [integral_const_mul, integral_add f1 f1']
      calc _ ≤ T / δ * (K3 * δ ^ 2 + K3' * δ ^ 2) := by gcongr
        _ = (K3 + K3') * δ * T := by field_simp
        _ ≤ _ := by gcongr
  have hk := h.hk
  have b3 : ‖(κ:ℂ) * Tz h α (HS.x W)‖ ≤ 2 * (l1 * C) ^ 2 * K4 * (√δ * δ ^ (1/4:ℝ)) * T := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0.le]
    have c1 : ‖⟪H1.d (HS.x W), Dz h α⟫‖ ≤ nk k (HS.x W) * K4 :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (d_le_nk k _) r1 (norm_nonneg _) (nk_nonneg _ _))
    have c2 : ‖(k:ℂ) ^ 2 * ⟪H1.toL2 (HS.x W), H1.toL2 (xsS h α)⟫‖ ≤ nk k (HS.x W) * K4 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
      calc _ ≤ k ^ 2 * (‖H1.toL2 (HS.x W)‖ * ‖H1.toL2 (xsS h α)‖) := by gcongr; exact norm_inner_le_norm _ _
        _ = (k * ‖H1.toL2 (HS.x W)‖) * (k * ‖H1.toL2 (xsS h α)‖) := by ring
        _ ≤ _ := mul_le_mul (L2_le_nk hk _) r2 (by positivity) (nk_nonneg _ _)
    have hn := nk_nonneg k (HS.x W)
    calc _ ≤ κ * (nk k (HS.x W) * K4 + nk k (HS.x W) * K4) := by gcongr; exact (norm_add_le _ _).trans (add_le_add c1 c2)
      _ = 2 * (l * P.b) ^ 2 * K4 * δ * (δ * nk k (HS.x W)) := by rw [hκ]; ring
      _ ≤ 2 * (l1 * C) ^ 2 * K4 * (√δ * δ ^ (1/4:ℝ)) * T := by
          have := h.hl1; have := P.b_le; have := hT.kin
          gcongr
  unfold Rz
  refine norm_add₃_le.trans ?_
  calc _ ≤ K2 * (√δ * δ ^ (1/4:ℝ)) * T + (K3 + K3') * (√δ * δ ^ (1/4:ℝ)) * T + 2 * (l1 * C) ^ 2 * K4 * (√δ * δ ^ (1/4:ℝ)) * T := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- test functions with `ψ(0) = 0` -/
theorem test_side (hc : 0 < c) (hC : 1 ≤ C) {l0 M0 c1 : ℝ} (hl0 : 0 < l0) (hM0 : 0 ≤ M0) (hc1 : 0 < c1) : ∃ K d1, 1 ≤ K ∧ 0 < d1 ∧ d1 ≤ 1 ∧
    ∀ (P : Prof c C) (k δ l σ κ N : ℝ) (m : ℝ → ℝ) (W : HS), 0 < δ → δ ≤ d1 → c1 * δ ≤ k → k ≤ 1 → l0 ≤ l → σ = l / δ ^ 2 → κ = (l * P.b * δ) ^ 2 →
      BddM m → (∀ x > 0, 0 ≤ m x) → (∀ x > 0, |m x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) → H1.f (HS.p W) 0 = 0 → 0 ≤ N →
      Qr P k (HS.p W) + wq m (wS P W) + κ * nk2 k (HS.x W) ≤ N ^ 2 → TB k δ (K * N) W := by
  obtain ⟨K1, hK1, h1⟩ := H10_pointwise hc hC 1 one_pos
  have hC0 : 0 < C := by linarith
  set A := K1 * (1 + (√c1)⁻¹) with hA
  have hA0 : 0 < A := by positivity
  set d1 := min (1/2) (min (l0 / (8 * (M0 + 1))) (1 / (32 * (M0 + 1) ^ 2))) with hd1
  have hd10 : 0 < d1 := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  set B := 1 / (l0 * c) with hB
  have hB0 : 0 < B := by positivity
  set Z := √(6 / l0 + (27 * A ^ 2 + 24 * C ^ 2 * B ^ 2)) / c with hZ
  have hZ0 : 0 < Z := by positivity
  refine ⟨1 + A + B + Z, d1, by linarith, hd10, (min_le_left _ _).trans (by norm_num), fun P k δ l σ κ N m W hδ hδ1 hck hk1 hl hσ hκ hm hm0 hms hχ hN hE => ?_⟩
  have hb := P.b_pos
  have hlp := hl0.trans_le hl
  have hk : 0 < k := (mul_pos hc1 hδ).trans_le hck
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have s1 : δ ≤ 1/2 := hδ1.trans (min_le_left _ _)
  have s2 : δ ≤ l0 / (8 * (M0 + 1)) := hδ1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s3 : δ ≤ 1 / (32 * (M0 + 1) ^ 2) := hδ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have q0 := Qr_nonneg0 P k (HS.p W) hχ
  have q1 := wq_nonneg hm0 (wS P W)
  have q2 : 0 ≤ κ * nk2 k (HS.x W) := mul_nonneg hκ0.le (nk2_nonneg _ _)
  -- the flux
  have a1 : ∀ x, 0 ≤ x → ‖H1.f (HS.p W) x‖ ≤ A * N * √δ * (1 + x / δ) := fun x hx => by
    have b1 := h1 P k hk hk1 ⟨HS.p W, hχ⟩ x hx
    have b2 : √(Qr P k (HS.p W)) ≤ N := Real.sqrt_le_iff.2 ⟨hN, by linarith⟩
    have hX : 0 ≤ x / δ := by positivity
    have b4 : √x ≤ √δ * (1 + x / δ) := by
      have : √x = √δ * √(x / δ) := by rw [← Real.sqrt_mul hδ.le]; congr 1; field_simp
      rw [this]; gcongr; exact sqrt_le_one_add hX
    have b5 : (√k)⁻¹ * min x 1 ≤ (√c1)⁻¹ * (√δ * (1 + x / δ)) := by
      have e1 : √c1 * √δ ≤ √k := by rw [← Real.sqrt_mul hc1.le]; exact Real.sqrt_le_sqrt hck
      have hsc : 0 < √c1 := Real.sqrt_pos.2 hc1
      calc _ ≤ (√c1 * √δ)⁻¹ * x := by gcongr; exact min_le_left _ _
        _ = (√c1)⁻¹ * (√δ * (x / δ)) := by
            rw [mul_inv]
            have : (√δ)⁻¹ = √δ / δ := by rw [eq_div_iff hδ.ne', inv_mul_eq_div, div_eq_iff hsδ.ne', Real.mul_self_sqrt hδ.le]
            rw [this]; ring
        _ ≤ _ := by gcongr; linarith
    calc _ ≤ K1 * (√x + (√k)⁻¹ * min x 1) * √(Qr P k (HS.p W)) := b1
      _ ≤ K1 * (√δ * (1 + x / δ) + (√c1)⁻¹ * (√δ * (1 + x / δ))) * N := by gcongr
      _ = _ := by rw [hA]; ring
  -- the kinetic part
  have a2 : δ * nk k (HS.x W) ≤ B * N := by
    have e1 : √κ = l * P.b * δ := by rw [hκ, Real.sqrt_sq (by positivity)]
    have e2 : √κ * nk k (HS.x W) ≤ N := by
      rw [nk, ← Real.sqrt_mul hκ0.le]; exact Real.sqrt_le_iff.2 ⟨hN, by linarith⟩
    rw [e1] at e2
    have hn := nk_nonneg k (HS.x W)
    rw [hB, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    refine le_trans ?_ e2
    calc _ = l0 * c * δ * nk k (HS.x W) := by ring
      _ ≤ _ := by gcongr; exact P.b_ge
  have a3 : ∀ x, 0 ≤ x → ‖H1.f (HS.x W) x - H1.f (HS.x W) 0‖ ≤ B * N / δ * √x := fun x hx => by
    refine (H1.f_sub_zero_le (HS.x W) hx).trans ?_
    have : ‖H1.d (HS.x W)‖ ≤ B * N / δ := by
      rw [le_div_iff₀ hδ, mul_comm]; exact le_trans (by gcongr; exact d_le_nk k _) a2
    rw [mul_comm]; gcongr
  -- the value at zero
  have a4 : ‖H1.f (HS.x W) 0‖ ≤ Z * N / δ * √δ := by
    set z0 := ‖H1.f (HS.x W) 0‖ with hz0
    have hz00 : 0 ≤ z0 := norm_nonneg _
    have hSm : Ioo δ (2 * δ) ⊆ Ioi (0:ℝ) := fun x hx => hδ.trans hx.1
    have mlow : ∀ x ∈ Ioo δ (2 * δ), σ / 2 ≤ m x := fun x hx => by
      have hx0 : 0 < x := hδ.trans hx.1
      have h2 := (abs_le.1 (hms x hx0)).1
      have e1 : x ^ (3/4:ℝ) ≤ 1 / (4 * (M0 + 1)) := by
        have hx1 : x ≤ 1 := by linarith [hx.2]
        calc x ^ (3/4:ℝ) ≤ x ^ (1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num)
          _ = √x := (Real.sqrt_eq_rpow x).symm
          _ ≤ √((1 / (4 * (M0 + 1))) ^ 2) := by
              apply Real.sqrt_le_sqrt
              have e : (1 / (4 * (M0 + 1))) ^ 2 = 2 * (1 / (32 * (M0 + 1) ^ 2)) := by field_simp; norm_num
              rw [e]; linarith [hx.2]
          _ = _ := Real.sqrt_sq (by positivity)
      have e2 : M0 ≤ σ / 4 := by
        have : 4 * M0 * δ ^ 2 ≤ l := by
          have h3 : δ ^ 2 ≤ δ := by nlinarith
          calc _ ≤ 4 * (M0 + 1) * (l0 / (8 * (M0 + 1))) := by gcongr; exacts [by linarith, h3.trans s2]
            _ = l0 / 2 := by field_simp; norm_num
            _ ≤ _ := by linarith
        rw [hσ, div_div, le_div_iff₀ (by positivity)]; linarith
      have e3 : M0 * (σ * x ^ (3/4:ℝ)) ≤ σ / 4 := by
        calc _ ≤ (M0 + 1) * (σ * (1 / (4 * (M0 + 1)))) := by gcongr; linarith
          _ = _ := by field_simp
      linarith
    have key : ∀ᵐ x ∂μp, (Ioo δ (2 * δ)).indicator (fun _ => (c * δ * z0) ^ 2) x ≤
        6 / σ * (m x * ‖wS P W x‖ ^ 2) + (Ioo δ (2 * δ)).indicator (fun _ => (27 * A ^ 2 + 24 * C ^ 2 * B ^ 2) * N ^ 2 * δ) x := by
      filter_upwards [Lp.coeFn_sub (H1.toL2 (HS.p W)) (mulL P.F (H1.toL2 (HS.x W))), H1.ae_eq (HS.p W), H1.ae_eq (HS.x W), mulL_ae P.bddF (H1.toL2 (HS.x W)), ae_μp_pos] with x e1 e2 e3 e4 hxp
      by_cases hx : x ∈ Ioo δ (2 * δ)
      swap
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, add_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (hm0 x hxp) (sq_nonneg _))
      rw [indicator_of_mem hx, indicator_of_mem hx]
      have hx0 : 0 < x := hδ.trans hx.1
      have ew : wS P W x = H1.f (HS.p W) x - P.F x * H1.f (HS.x W) x := by
        have : wS P W x = (H1.toL2 (HS.p W) - mulL P.F (H1.toL2 (HS.x W)) : L2) x := rfl
        rw [this, e1, Pi.sub_apply, e2, e4, e3]
      have hFl : c * δ ≤ P.F x := by
        refine le_trans ?_ (P.F_ge x hx0.le)
        gcongr; exact le_min hx.1.le (by linarith)
      have hFu : P.F x ≤ 2 * C * δ := (P.F_le_mul hx0.le).trans (by nlinarith [hx.2])
      have hF0 : 0 ≤ P.F x := P.F_nonneg hx0.le
      have f1 : c * δ * z0 ≤ ‖wS P W x‖ + 3 * A * N * √δ + 2 * C * δ * (B * N / δ * √x) := by
        have e5 : (P.F x : ℂ) * H1.f (HS.x W) 0 = -(wS P W x) + H1.f (HS.p W) x - P.F x * (H1.f (HS.x W) x - H1.f (HS.x W) 0) := by rw [ew]; ring
        have e6 : P.F x * z0 = ‖(P.F x : ℂ) * H1.f (HS.x W) 0‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hF0]
        have e7 := a1 x hx0.le
        have e8 : 1 + x / δ ≤ 3 := by
          have : x / δ ≤ 2 := by rw [div_le_iff₀ hδ]; exact hx.2.le
          linarith
        calc _ ≤ P.F x * z0 := by gcongr
          _ = ‖-(wS P W x) + H1.f (HS.p W) x - P.F x * (H1.f (HS.x W) x - H1.f (HS.x W) 0)‖ := by rw [e6, e5]
          _ ≤ ‖wS P W x‖ + ‖H1.f (HS.p W) x‖ + P.F x * ‖H1.f (HS.x W) x - H1.f (HS.x W) 0‖ := by
              refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by rw [norm_neg])) ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hF0]
          _ ≤ _ := by
              gcongr
              · refine e7.trans ?_
                calc _ ≤ A * N * √δ * 3 := by gcongr
                  _ = _ := by ring
              · exact a3 x hx0.le
      have f2 : (2 * C * δ * (B * N / δ * √x)) ^ 2 ≤ 8 * C ^ 2 * B ^ 2 * N ^ 2 * δ := by
        have : 2 * C * δ * (B * N / δ * √x) = 2 * C * B * N * √x := by field_simp
        rw [this, mul_pow, Real.sq_sqrt hx0.le]
        calc _ ≤ (2 * C * B * N) ^ 2 * (2 * δ) := by gcongr; exact hx.2.le
          _ = _ := by ring
      have f3 : (3 * A * N * √δ) ^ 2 = 9 * A ^ 2 * N ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ.le]; ring
      have f4 : ‖wS P W x‖ ^ 2 ≤ 2 / σ * (m x * ‖wS P W x‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_right (mlow x hx) (sq_nonneg ‖wS P W x‖)
        calc _ = 2 / σ * (σ / 2 * ‖wS P W x‖ ^ 2) := by field_simp
          _ ≤ _ := by gcongr
      have f5 : ∀ a b d : ℝ, (a + b + d) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * d ^ 2 := fun a b d => by
        nlinarith [sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
      have f6 := (pow_le_pow_left₀ (by positivity) f1 2).trans (f5 _ _ _)
      rw [f3] at f6
      have f7 : 6 / σ * (m x * ‖wS P W x‖ ^ 2) = 3 * (2 / σ * (m x * ‖wS P W x‖ ^ 2)) := by ring
      rw [f7]
      linarith
    have hfin : volume (Ioo δ (2 * δ)) ≠ ⊤ := by simp
    have hi : ∀ a : ℝ, IntegrableOn ((Ioo δ (2 * δ)).indicator (fun _ : ℝ => a)) (Ioi 0) := fun a =>
      ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const hfin)).integrableOn
    have hv : ∀ a : ℝ, ∫ x in Ioi (0:ℝ), (Ioo δ (2 * δ)).indicator (fun _ : ℝ => a) x = a * δ := fun a => by
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hSm, setIntegral_const, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
    have g1 := integral_mono_ae (hi _) (((wq_int hm (wS P W)).const_mul (6 / σ)).add (hi _)) key
    have g0 := integral_add ((wq_int hm (wS P W)).const_mul (6 / σ)) (hi ((27 * A ^ 2 + 24 * C ^ 2 * B ^ 2) * N ^ 2 * δ))
    rw [integral_const_mul, hv] at g0
    rw [hv] at g1
    have g1 := g1.trans (le_of_eq g0)
    have g2 : wq m (wS P W) ≤ N ^ 2 := by linarith
    have g3 : (c * z0) ^ 2 * δ ≤ (6 / l0 + (27 * A ^ 2 + 24 * C ^ 2 * B ^ 2)) * N ^ 2 := by
      have e1 : 6 / σ * wq m (wS P W) ≤ 6 / l0 * N ^ 2 * δ ^ 2 := by
        calc _ ≤ 6 / σ * N ^ 2 := by gcongr
          _ = 6 / l * N ^ 2 * δ ^ 2 := by rw [hσ]; field_simp
          _ ≤ _ := by gcongr
      have e2 : (c * z0) ^ 2 * δ * δ ^ 2 ≤ (6 / l0 + (27 * A ^ 2 + 24 * C ^ 2 * B ^ 2)) * N ^ 2 * δ ^ 2 := by
        change _ ≤ 6 / σ * wq m (wS P W) + _ at g1
        calc _ = (c * δ * z0) ^ 2 * δ := by ring
          _ ≤ _ := g1
          _ ≤ 6 / l0 * N ^ 2 * δ ^ 2 + (27 * A ^ 2 + 24 * C ^ 2 * B ^ 2) * N ^ 2 * δ * δ := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right e2 (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    have g4 : (Z * N / δ * √δ) ^ 2 = (6 / l0 + (27 * A ^ 2 + 24 * C ^ 2 * B ^ 2)) * N ^ 2 / (c ^ 2 * δ) := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hδ.le, hZ, div_pow, Real.sq_sqrt (by positivity)]; field_simp
    rw [g4, le_div_iff₀ (by positivity)]
    calc _ = (c * z0) ^ 2 * δ := by ring
      _ ≤ _ := g3
  have hN0 : ∀ a : ℝ, 0 < a → a ≤ 1 + A + B + Z → a * N ≤ (1 + A + B + Z) * N := fun a _ ha => by gcongr
  refine ⟨by positivity, fun x hx => (a1 x hx).trans ?_, fun x hx => ?_, a2.trans (hN0 B hB0 (by linarith))⟩
  · gcongr; linarith
  · have h2 : ‖H1.f (HS.x W) x‖ ≤ ‖H1.f (HS.x W) x - H1.f (HS.x W) 0‖ + ‖H1.f (HS.x W) 0‖ := by
      have := norm_add_le (H1.f (HS.x W) x - H1.f (HS.x W) 0) (H1.f (HS.x W) 0)
      rwa [sub_add_cancel] at this
    calc _ ≤ B * N / δ * √x + Z * N / δ * √δ := h2.trans (add_le_add (a3 x hx) a4)
      _ ≤ (1 + A + B + Z) * N / δ * √x + (1 + A + B + Z) * N / δ * √δ := by gcongr <;> linarith
      _ = _ := by ring

end

end Tearing
