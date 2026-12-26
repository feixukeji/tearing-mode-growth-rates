import Tearing.WL5
import Tearing.Vts

/-! # From a trial pair to the growth rate on the whole line -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem wq_two {m : ℝ → ℝ} (hm : BddM m) (h0 : ∀ x > 0, 0 ≤ m x) (a b : L2) : wq m (a + b) ≤ 2 * wq m a + 2 * wq m b := by
  have h : ((wq m (a + b) + wq m (a - b) : ℝ) : ℂ) = ((2 * wq m a + 2 * wq m b : ℝ) : ℂ) := by
    push_cast
    rw [← inner_mulL_self hm, ← inner_mulL_self hm, ← inner_mulL_self hm, ← inner_mulL_self hm]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]; ring
  have h2 : wq m (a + b) + wq m (a - b) = 2 * wq m a + 2 * wq m b := by exact_mod_cast h
  linarith [wq_nonneg h0 (a - b)]

theorem nk2_smul' (k : ℝ) (a : ℂ) (u : H1) : nk2 k (a • u) = ‖a‖ ^ 2 * nk2 k u := nk2_smul k a u

/-- dissipation plus kinetic part: `σ ∫ρ|w|² + κ‖ξ‖_k²` summed over the sides -/
def SL (P1 P2 : Prof c C) (k : ℝ) (ρ1 ρ2 : ℝ → ℝ) (σ κ : ℝ) (U : HR) : ℝ :=
  σ * (wq ρ1 (wS P1 (HR.P U)) + wq ρ2 (wS P2 (HR.M U))) + κ * NtL k U

/-- weights: `m = σρ + v`, everything nonnegative and bounded -/
structure WW (σ : ℝ) (m ρ : ℝ → ℝ) : Prop where
  bm : BddM m
  bρ : BddM ρ
  ρ0 : ∀ x > 0, 0 ≤ ρ x
  le : ∀ x > 0, σ * ρ x ≤ m x

theorem WW.m0 {σ : ℝ} {m ρ : ℝ → ℝ} (hσ : 0 ≤ σ) (h : WW σ m ρ) : ∀ x > 0, 0 ≤ m x := fun x hx => (mul_nonneg hσ (h.ρ0 x hx)).trans (h.le x hx)
theorem WW.wq {σ : ℝ} {m ρ : ℝ → ℝ} (h : WW σ m ρ) (w : L2) : σ * wq ρ w ≤ wq m w := by
  unfold Tearing.wq
  rw [← integral_const_mul]
  refine integral_mono_ae ((wq_int h.bρ w).const_mul σ) (wq_int h.bm w) ?_
  filter_upwards [ae_μp_pos] with x hx
  have := mul_le_mul_of_nonneg_right (h.le x hx) (sq_nonneg ‖w x‖)
  linarith

variable {P1 P2 : Prof c C} {k σ κ : ℝ} {m1 m2 ρ1 ρ2 : ℝ → ℝ}

theorem SL_nonneg (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (h1 : WW σ m1 ρ1) (h2 : WW σ m2 ρ2) (U : HR) : 0 ≤ SL P1 P2 k ρ1 ρ2 σ κ U :=
  add_nonneg (mul_nonneg hσ (add_nonneg (wq_nonneg h1.ρ0 _) (wq_nonneg h2.ρ0 _))) (mul_nonneg hκ (add_nonneg (nk2_nonneg _ _) (nk2_nonneg _ _)))

theorem SL_split (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (h1 : WW σ m1 ρ1) (h2 : WW σ m2 ρ2) (α : ℂ) (U0 Y : HR) :
    ‖α‖ ^ 2 * SL P1 P2 k ρ1 ρ2 σ κ U0 ≤ 2 * SL P1 P2 k ρ1 ρ2 σ κ (α • U0 + Y) + 2 * SL P1 P2 k ρ1 ρ2 σ κ Y := by
  set U := α • U0 + Y with hU
  have e : α • U0 = U + (-1 : ℂ) • Y := by rw [hU]; module
  have a1 : ‖α‖ ^ 2 * wq ρ1 (wS P1 (HR.P U0)) ≤ 2 * wq ρ1 (wS P1 (HR.P U)) + 2 * wq ρ1 (wS P1 (HR.P Y)) := by
    rw [← wq_smul, ← map_smul, ← map_smul, e]
    have := wq_two h1.bρ h1.ρ0 (wS P1 (HR.P U)) (wS P1 (HR.P ((-1:ℂ) • Y)))
    rw [map_smul HR.P, map_smul (wS P1), wq_smul, norm_neg, norm_one, one_pow, one_mul] at this
    rw [map_add, map_add, map_smul HR.P, map_smul (wS P1)]; exact this
  have a2 : ‖α‖ ^ 2 * wq ρ2 (wS P2 (HR.M U0)) ≤ 2 * wq ρ2 (wS P2 (HR.M U)) + 2 * wq ρ2 (wS P2 (HR.M Y)) := by
    rw [← wq_smul, ← map_smul, ← map_smul, e]
    have := wq_two h2.bρ h2.ρ0 (wS P2 (HR.M U)) (wS P2 (HR.M ((-1:ℂ) • Y)))
    rw [map_smul HR.M, map_smul (wS P2), wq_smul, norm_neg, norm_one, one_pow, one_mul] at this
    rw [map_add, map_add, map_smul HR.M, map_smul (wS P2)]; exact this
  have key : ∀ T : HR →L[ℂ] HS, ‖α‖ ^ 2 * nk2 k (HS.x (T U0)) ≤ 2 * nk2 k (HS.x (T U)) + 2 * nk2 k (HS.x (T Y)) := fun T => by
    rw [← nk2_smul, ← map_smul, ← map_smul, e]
    have := nk2_le_two k (HS.x (T U)) (HS.x (T ((-1:ℂ) • Y)))
    rw [map_smul T, map_smul HS.x, nk2_smul, norm_neg, norm_one, one_pow, one_mul] at this
    rw [map_add, map_add, map_smul T, map_smul HS.x]; exact this
  have a3 := key HR.P
  have a4 := key HR.M
  have b1 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) hσ
  have b2 := mul_le_mul_of_nonneg_left (add_le_add a3 a4) hκ
  unfold SL NtL; linarith

theorem Qr_nonneg0 (P : Prof c C) (k : ℝ) (u : H1) (h : H1.f u 0 = 0) : 0 ≤ Qr P k u :=
  le_trans (by positivity) (Qr_ge P k ⟨u, h⟩)

/-- on `{ψ(0) = 0}` the energy dominates `S` and `Q ≥ 0` -/
theorem SL_le (h1 : WW σ m1 ρ1) (h2 : WW σ m2 ρ2) {Y : HR} (hY : HR.p0 Y = 0) :
    0 ≤ QtL P1 P2 k Y ∧ QtL P1 P2 k Y + SL P1 P2 k ρ1 ρ2 σ κ Y ≤ ELv P1 P2 k m1 m2 κ Y := by
  have a1 := Qr_nonneg0 P1 k (HS.p (HR.P Y)) hY
  have a2 := Qr_nonneg0 P2 k (HS.p (HR.M Y)) (by rw [← HR.p0_M]; exact hY)
  have a3 := h1.wq (wS P1 (HR.P Y))
  have a4 := h2.wq (wS P2 (HR.M Y))
  refine ⟨add_nonneg a1 a2, ?_⟩
  unfold SL ELv ESv QtL NtL; linarith

/-- trial pair data: `e(U₀) ≥ -εE₀`, `S(U₀) ≥ E₀/K`, small residual on `{ψ(0)=0}` -/
structure TrD (P1 P2 : Prof c C) (k σ κ : ℝ) (m1 m2 ρ1 ρ2 : ℝ → ℝ) (ε K E0 : ℝ) (U0 : HR) : Prop where
  hk : 0 < k
  hσ : 0 < σ
  hκ : 0 < κ
  hE0 : 0 < E0
  hK : 1 ≤ K
  hε : 0 ≤ ε
  w1 : WW σ m1 ρ1
  w2 : WW σ m2 ρ2
  p : HR.p0 U0 ≠ 0
  low : -(ε * E0) ≤ ELv P1 P2 k m1 m2 κ U0
  S : E0 / K ≤ SL P1 P2 k ρ1 ρ2 σ κ U0
  res : ∀ Y : HR, HR.p0 Y = 0 → ‖⟪Y, EmL P1 P2 k m1 m2 κ U0⟫‖ ≤ ε * √E0 * √(ELv P1 P2 k m1 m2 κ Y)

theorem ELv_expand (hb1 : BddM m1) (hb2 : BddM m2) (α : ℂ) (U0 Y : HR) :
    ELv P1 P2 k m1 m2 κ (α • U0 + Y) = ‖α‖ ^ 2 * ELv P1 P2 k m1 m2 κ U0 + 2 * (α * ⟪Y, EmL P1 P2 k m1 m2 κ U0⟫).re + ELv P1 P2 k m1 m2 κ Y := by
  have q : ((ELv P1 P2 k m1 m2 κ (α • U0 + Y) : ℝ) : ℂ) = ((‖α‖ ^ 2 * ELv P1 P2 k m1 m2 κ U0 + 2 * (α * ⟪Y, EmL P1 P2 k m1 m2 κ U0⟫).re + ELv P1 P2 k m1 m2 κ Y : ℝ) : ℂ) := by
    rw [← EmL_self P1 P2 k hb1 hb2, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, EmL_symm P1 P2 k hb1 hb2 κ U0 Y, EmL_self P1 P2 k hb1 hb2, EmL_self P1 P2 k hb1 hb2]
    have e2 : (α * ⟪Y, EmL P1 P2 k m1 m2 κ U0⟫) + conj α * conj ⟪Y, EmL P1 P2 k m1 m2 κ U0⟫ =
        ((2 * (α * ⟪Y, EmL P1 P2 k m1 m2 κ U0⟫).re : ℝ) : ℂ) := by rw [← map_mul, Complex.add_conj]
    have e3 : conj α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    push_cast at e2 e3 ⊢
    linear_combination e2 + (ELv P1 P2 k m1 m2 κ U0 : ℂ) * e3
  exact_mod_cast q

theorem ELv_nn (h1 : WW σ m1 ρ1) (h2 : WW σ m2 ρ2) (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) {Y : HR} (hY : HR.p0 Y = 0) :
    0 ≤ ELv P1 P2 k m1 m2 κ Y ∧ SL P1 P2 k ρ1 ρ2 σ κ Y ≤ ELv P1 P2 k m1 m2 κ Y := by
  obtain ⟨a, b⟩ := SL_le (P1 := P1) (P2 := P2) (k := k) (κ := κ) h1 h2 hY
  have := SL_nonneg (P1 := P1) (P2 := P2) (k := k) hσ hκ h1 h2 Y
  exact ⟨by linarith, by linarith⟩

/-- lower bound of `e(U) + t S(U)` along the splitting `U = αU₀ + Y` -/
theorem TrD.lower {ε K E0 : ℝ} {U0 : HR} (h : TrD P1 P2 k σ κ m1 m2 ρ1 ρ2 ε K E0 U0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 8) (hεt : ε ≤ t / (16 * K)) (U : HR) :
    ∃ (α : ℂ) (Y : HR), U = α • U0 + Y ∧ HR.p0 Y = 0 ∧
      t / (4 * K) * (‖α‖ ^ 2 * E0) + 1 / 2 * ELv P1 P2 k m1 m2 κ Y ≤ ELv P1 P2 k m1 m2 κ U + t * SL P1 P2 k ρ1 ρ2 σ κ U := by
  have hK := h.hK
  have hK0 : 0 < K := by linarith
  have hE0 := h.hE0
  set α := HR.p0 U / HR.p0 U0 with hα
  set Y := U - α • U0 with hY
  have hY0 : HR.p0 Y = 0 := by rw [hY, map_sub, map_smul, hα, smul_eq_mul, div_mul_cancel₀ _ h.p, sub_self]
  have eU : U = α • U0 + Y := by rw [hY]; abel
  refine ⟨α, Y, eU, hY0, ?_⟩
  obtain ⟨y0, y1⟩ := ELv_nn (P1 := P1) (P2 := P2) (k := k) h.w1 h.w2 h.hσ.le h.hκ.le hY0
  have e1 := ELv_expand (P1 := P1) (P2 := P2) (k := k) (κ := κ) h.w1.bm h.w2.bm α U0 Y
  have s1 := SL_split (P1 := P1) (P2 := P2) (k := k) h.hσ.le h.hκ.le h.w1 h.w2 α U0 Y
  rw [← eU] at e1 s1
  have r1 := h.res Y hY0
  set y := √(ELv P1 P2 k m1 m2 κ Y) with hy
  have hyy : y ^ 2 = ELv P1 P2 k m1 m2 κ Y := Real.sq_sqrt y0
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  set q := √E0 with hq
  have hqq : q ^ 2 = E0 := Real.sq_sqrt hE0.le
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hε := h.hε
  have r2 : -(2 * (ε * (‖α‖ * q * y))) ≤ 2 * (α * ⟪Y, EmL P1 P2 k m1 m2 κ U0⟫).re := by
    have : ‖α * ⟪Y, EmL P1 P2 k m1 m2 κ U0⟫‖ ≤ ε * (‖α‖ * q * y) := by
      rw [norm_mul]
      calc _ ≤ ‖α‖ * (ε * q * y) := by gcongr
        _ = _ := by ring
    linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans this)]
  have r3 : 2 * (‖α‖ * q * y) ≤ ‖α‖ ^ 2 * E0 + ELv P1 P2 k m1 m2 κ Y := by
    rw [← hqq, ← hyy]; nlinarith [sq_nonneg (‖α‖ * q - y)]
  have r4 := mul_le_mul_of_nonneg_left r3 hε
  have r5 := mul_le_mul_of_nonneg_left h.low (sq_nonneg ‖α‖)
  have r6 := mul_le_mul_of_nonneg_left h.S (sq_nonneg ‖α‖)
  have hA : 0 ≤ ‖α‖ ^ 2 * E0 := by positivity
  have r7 : ε * (‖α‖ ^ 2 * E0) ≤ t / (16 * K) * (‖α‖ ^ 2 * E0) := by gcongr
  have r8 : t * (‖α‖ ^ 2 * (E0 / K)) ≤ t * (2 * SL P1 P2 k ρ1 ρ2 σ κ U + 2 * SL P1 P2 k ρ1 ρ2 σ κ Y) := by
    gcongr; linarith
  have r9 : t * SL P1 P2 k ρ1 ρ2 σ κ Y ≤ 1 / 8 * ELv P1 P2 k m1 m2 κ Y := by
    calc _ ≤ t * ELv P1 P2 k m1 m2 κ Y := by gcongr
      _ ≤ _ := by gcongr
  have r10 : ε * ELv P1 P2 k m1 m2 κ Y ≤ 1 / 16 * ELv P1 P2 k m1 m2 κ Y := by
    have : t / (16 * K) ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    gcongr; exact hεt.trans this
  have e2 : t * (‖α‖ ^ 2 * (E0 / K)) = 4 * (t / (4 * K) * (‖α‖ ^ 2 * E0)) := by field_simp
  have e3 : t / (16 * K) * (‖α‖ ^ 2 * E0) = 1 / 4 * (t / (4 * K) * (‖α‖ ^ 2 * E0)) := by field_simp; ring
  rw [e2] at r8; rw [e3] at r7
  have hB : 0 ≤ t / (4 * K) * (‖α‖ ^ 2 * E0) := by positivity
  rw [e1]; linarith

theorem TrD.pos {ε K E0 : ℝ} {U0 : HR} (h : TrD P1 P2 k σ κ m1 m2 ρ1 ρ2 ε K E0 U0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 8) (hεt : ε ≤ t / (16 * K)) {U : HR} (hU : U ≠ 0) :
    0 < ELv P1 P2 k m1 m2 κ U + t * SL P1 P2 k ρ1 ρ2 σ κ U := by
  obtain ⟨α, Y, e, hY, hl⟩ := h.lower ht ht1 hεt U
  have hK0 : 0 < K := by linarith [h.hK]
  have hE0 := h.hE0
  obtain ⟨d, hd, hdY⟩ := line_coer P1 P2 h.hk h.hκ
  have a1 := hdY Y hY m1 m2 (h.w1.m0 h.hσ.le) (h.w2.m0 h.hσ.le)
  by_contra hcon
  push Not at hcon
  have b1 : 0 ≤ t / (4 * K) * (‖α‖ ^ 2 * E0) := by positivity
  have b2 : 0 ≤ d * ‖Y‖ ^ 2 := by positivity
  have b3 : ‖Y‖ ^ 2 = 0 := (mul_eq_zero.1 (show d * ‖Y‖ ^ 2 = 0 by linarith)).resolve_left hd.ne'
  have b4 : ‖α‖ ^ 2 * E0 = 0 := (mul_eq_zero.1 (show t / (4 * K) * (‖α‖ ^ 2 * E0) = 0 by linarith)).resolve_left (by positivity)
  have b5 : α = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 b4).resolve_right hE0.ne'))
  have b6 : Y = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 b3)
  exact hU (by rw [e, b5, b6, zero_smul, add_zero])

/-! ### Transported resistivity -/

theorem WW_T (P : Prof c C) (hP : P.Mono) (σ : ℝ) : WW σ (mT P σ) P.r where
  bm := mT_bdd P σ
  bρ := P.bddr
  ρ0 x hx := (div_pos (hP.F1_pos x (le_of_lt hx)) P.b_pos).le
  le x hx := by unfold mT; linarith [hP.V_nonneg x (le_of_lt hx)]

theorem wq_mT (P : Prof c C) (σ : ℝ) (w : L2) : wq (mT P σ) w = σ * wq P.r w + wq P.V w := by
  unfold wq
  rw [← integral_const_mul]
  refine Eq.trans ?_ (integral_add ((wq_int P.bddr _).const_mul _) (wq_int P.bddV _))
  apply integral_congr_ae; filter_upwards with x; unfold mT; ring

/-- change of the energy with the growth rate, transported model -/
theorem ELt_shift (η s τ : ℝ) (U : HR) :
    ELv P1 P2 k (mT P1 (τ * s / η)) (mT P2 (τ * s / η)) ((τ * s) ^ 2 / k ^ 2) U =
      ELv P1 P2 k (mT P1 (s / η)) (mT P2 (s / η)) (s ^ 2 / k ^ 2) U +
        (τ - 1) * (s / η * (wq P1.r (wS P1 (HR.P U)) + wq P2.r (wS P2 (HR.M U)))) + (τ ^ 2 - 1) * (s ^ 2 / k ^ 2 * NtL k U) := by
  unfold ELv ESv NtL; rw [wq_mT, wq_mT, wq_mT, wq_mT]; ring

variable {F V r : ℝ → ℝ} {η s : ℝ}

theorem parts_nonneg (hP1 : P1.Mono) (hP2 : P2.Mono) (hη : 0 < η) (hs : 0 < s) (U : HR) :
    0 ≤ s / η * (wq P1.r (wS P1 (HR.P U)) + wq P2.r (wS P2 (HR.M U))) ∧ 0 ≤ s ^ 2 / k ^ 2 * NtL k U :=
  ⟨mul_nonneg (by positivity) (add_nonneg (wqr_nonneg P1 hP1 _) (wqr_nonneg P2 hP2 _)),
    mul_nonneg (by positivity) (add_nonneg (nk2_nonneg _ _) (nk2_nonneg _ _))⟩

/-- upper bound of the growth rate, transported model -/
theorem TrD.exclT {ε K E0 : ℝ} {U0 : HR} (h : TrD P1 P2 k (s / η) (s ^ 2 / k ^ 2) (mT P1 (s / η)) (mT P2 (s / η)) P1.r P2.r ε K E0 U0)
    (L : LP F V r P1 P2) (hP1 : P1.Mono) (hP2 : P2.Mono) (hη : 0 < η) (hs : 0 < s) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 8) (hεt : ε ≤ t / (16 * K)) :
    ∀ z : ℂ, (1 + t) * s ≤ z.re → z ∈ (GtR F V r k η).resolventSet := by
  refine Tearing.exclT L hP1 hP2 h.hk hη (by positivity) (fun U hU => ?_)
  rw [ELt_shift]
  have a := h.pos ht ht1 hεt hU
  obtain ⟨b1, b2⟩ := parts_nonneg (k := k) hP1 hP2 hη hs U
  unfold SL at a
  have b3 := mul_nonneg ht.le b2
  have b4 := mul_nonneg (sq_nonneg t) b2
  rw [show ((1 + t) ^ 2 - 1 : ℝ) = t + t + t ^ 2 by ring, add_sub_cancel_left]
  linarith

/-- existence of a growing mode, transported model -/
theorem TrD.existT {ε K E0 : ℝ} {U0 : HR} (h : TrD P1 P2 k (s / η) (s ^ 2 / k ^ 2) (mT P1 (s / η)) (mT P2 (s / η)) P1.r P2.r ε K E0 U0)
    (L : LP F V r P1 P2) (hP1 : P1.Mono) (hP2 : P2.Mono) (hη : 0 < η) (hs : 0 < s) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 8) (hεt : ε ≤ t / (16 * K))
    (hup : ELv P1 P2 k (mT P1 (s / η)) (mT P2 (s / η)) (s ^ 2 / k ^ 2) U0 ≤ ε * E0) :
    ∃ γ : ℝ, (1 - t) * s < γ ∧ (γ : ℂ) ∉ (GtR F V r k η).resolventSet := by
  refine Tearing.existT L hP1 hP2 h.hk hη (mul_pos (by linarith) hs) ⟨U0, ?_⟩
  rw [ELt_shift]
  obtain ⟨b1, b2⟩ := parts_nonneg (k := k) hP1 hP2 hη hs U0
  have a := h.S
  have hK0 : 0 < K := by linarith [h.hK]
  have hE0 := h.hE0
  unfold SL at a
  have c1 : ε * E0 ≤ t / 16 * (E0 / K) := by
    calc _ ≤ t / (16 * K) * E0 := by gcongr
      _ = _ := by field_simp
  have c2 : 0 < t * (E0 / K) := by positivity
  have c3 := mul_le_mul_of_nonneg_left a ht.le
  have c4 := mul_nonneg (show 0 ≤ t - t ^ 2 by nlinarith) b2
  rw [show ((1 - t) ^ 2 - 1 : ℝ) = -(t + (t - t ^ 2)) by ring, show (1 - t - 1 : ℝ) = -t by ring]
  linarith

end

end Tearing
