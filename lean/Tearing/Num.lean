import Tearing.ThmB

/-! # The decimal constants of Theorem B for `F = tanh x` (`b = B = 1`) -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

/-- `Ψ(x+½) - Ψ(x)` -/
def GG (x : ℝ) : ℝ := Psi (x + 1/2) - Psi x

theorem Psi_succ {x : ℝ} (hx : 0 < x) : Psi (x + 1) = Psi x + 1 / x := by
  have h1 : HasDerivAt (fun x => Real.log (Real.Gamma (x + 1))) (Psi (x + 1) * 1) x :=
    hd_comp (g := fun x : ℝ => x + 1) (logGamma_deriv (x := x + 1) (by linarith)) ((hasDerivAt_id x).add_const 1)
  have h2 : HasDerivAt (fun x => Real.log x + Real.log (Real.Gamma x)) (x⁻¹ + Psi x) x := (Real.hasDerivAt_log hx.ne').add (logGamma_deriv hx)
  have h3 : (fun x => Real.log (Real.Gamma (x + 1))) =ᶠ[𝓝 x] fun x => Real.log x + Real.log (Real.Gamma x) := by
    filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.2 hx)] with y hy
    have hy : 0 < y := hy
    rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']
  have := h1.unique (h2.congr_of_eventuallyEq h3)
  rw [mul_one] at this; rw [this, one_div]; ring

theorem GG_add {x : ℝ} (hx : 0 < x) : GG x + GG (x + 1/2) = 1 / x := by
  unfold GG
  rw [show x + 1/2 + 1/2 = x + 1 by ring, Psi_succ hx]; ring

theorem logR_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt (fun a => Real.log (Real.Gamma (a + 1/2)) - Real.log (Real.Gamma a)) (GG x) x := by
  have h1 : HasDerivAt (fun x => Real.log (Real.Gamma (x + 1/2))) (Psi (x + 1/2) * 1) x :=
    hd_comp (g := fun x : ℝ => x + 1/2) (logGamma_deriv (x := x + 1/2) (by linarith)) ((hasDerivAt_id x).add_const (1/2))
  rw [mul_one] at h1
  exact h1.sub (logGamma_deriv hx)

theorem GG_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : GG y ≤ GG x := by
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  · have hy := hx.trans h
    have h1 := logR_concave.le_slope_of_hasDerivAt (mem_Ioi.2 hx) (mem_Ioi.2 hy) h (logR_deriv hy)
    have h2 := logR_concave.slope_le_of_hasDerivAt (mem_Ioi.2 hx) (mem_Ioi.2 hy) h (logR_deriv hx)
    exact h1.trans h2

theorem GG_low {x : ℝ} (hx : 0 < x) : 1 / (2 * x) ≤ GG x := by
  have h1 := GG_add hx
  have h2 := GG_anti hx (show x ≤ x + 1/2 by linarith)
  have : 1 / (2 * x) = 1 / x / 2 := by field_simp
  rw [this]; linarith
theorem GG_up {x : ℝ} (hx : 1/2 < x) : GG x ≤ 1 / (2 * (x - 1/2)) := by
  have hx' : 0 < x - 1/2 := by linarith
  have h1 := GG_add hx'
  have h2 := GG_anti hx' (show x - 1/2 ≤ x by linarith)
  rw [sub_add_cancel] at h1
  have : 1 / (2 * (x - 1/2)) = 1 / (x - 1/2) / 2 := by field_simp
  rw [this]; linarith

theorem GG_step {x : ℝ} (hx : 0 < x) : GG x - GG (x + 1) = 1 / x - 1 / (x + 1/2) := by
  have h1 := GG_add hx
  have h2 := GG_add (show 0 < x + 1/2 by linarith)
  rw [show x + 1/2 + 1/2 = x + 1 by ring] at h2
  linarith

theorem GG_tendsto : Tendsto GG atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 1 / (2 * (x - 1/2))) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop two_pos (tendsto_atTop_add_const_right _ _ tendsto_id))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact le_trans (by positivity) (GG_low hx)
  · filter_upwards [eventually_gt_atTop (1/2)] with x hx
    exact GG_up hx

theorem tele {D : ℝ → ℝ} {x0 L : ℝ} (h : ∀ x, x0 ≤ x → D (x + 1) ≤ D x) (hl : Tendsto D atTop (𝓝 L)) {x : ℝ} (hx : x0 ≤ x) : L ≤ D x := by
  have h1 : ∀ n : ℕ, D (x + n) ≤ D x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine le_trans ?_ ih
      have := h (x + n) (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n
                            linarith)
      push_cast; rwa [← add_assoc]
  exact le_of_tendsto (hl.comp (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)) (Eventually.of_forall h1)

theorem inv_pow_tendsto (n : ℕ) (hn : n ≠ 0) (a : ℝ) : Tendsto (fun x : ℝ => a / x ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn)

theorem GG_ge {x : ℝ} (hx : 20 ≤ x) : 1 / (2 * x) + 1 / (8 * x ^ 2) - 1 / (64 * x ^ 4) ≤ GG x := by
  have l : Tendsto (fun x : ℝ => GG x - (1 / 2 / x ^ 1 + 1 / 8 / x ^ 2 - 1 / 64 / x ^ 4)) atTop (𝓝 (0 - (0 + 0 - 0))) :=
    GG_tendsto.sub (((inv_pow_tendsto 1 (by norm_num) _).add (inv_pow_tendsto 2 (by norm_num) _)).sub (inv_pow_tendsto 4 (by norm_num) _))
  have := tele (x0 := 20) (fun x hx => ?_) l hx
  · have e : 1 / (2 * x) + 1 / (8 * x ^ 2) - 1 / (64 * x ^ 4) = 1 / 2 / x ^ 1 + 1 / 8 / x ^ 2 - 1 / 64 / x ^ 4 := by
      have : 0 < x := by linarith
      field_simp
    rw [e]; linarith
  · have h1 := GG_step (show 0 < x by linarith)
    have h2 : 0 ≤ (1 / x - 1 / (x + 1/2)) - ((1 / 2 / x ^ 1 + 1 / 8 / x ^ 2 - 1 / 64 / x ^ 4) - (1 / 2 / (x + 1) ^ 1 + 1 / 8 / (x + 1) ^ 2 - 1 / 64 / (x + 1) ^ 4)) := by
      obtain ⟨t, rfl⟩ : ∃ t, x = 20 + t := ⟨x - 20, by ring⟩
      have ht : 0 ≤ t := by linarith
      have e : (1 / (20 + t) - 1 / (20 + t + 1/2)) - ((1 / 2 / (20 + t) ^ 1 + 1 / 8 / (20 + t) ^ 2 - 1 / 64 / (20 + t) ^ 4) -
          (1 / 2 / (20 + t + 1) ^ 1 + 1 / 8 / (20 + t + 1) ^ 2 - 1 / 64 / (20 + t + 1) ^ 4)) =
          (6*t^2 + 246*t + 2521) / (64*(20+t)^4*(20+t+1)^4*(2*(20+t)+1)) := by field_simp; ring
      rw [e]; positivity
    linarith

theorem GG_le {x : ℝ} (hx : 20 ≤ x) : GG x ≤ 1 / (2 * x) + 1 / (8 * x ^ 2) - 1 / (64 * x ^ 4) + 1 / (128 * x ^ 6) := by
  have l : Tendsto (fun x : ℝ => (1 / 2 / x ^ 1 + 1 / 8 / x ^ 2 - 1 / 64 / x ^ 4 + 1 / 128 / x ^ 6) - GG x) atTop (𝓝 ((0 + 0 - 0 + 0) - 0)) :=
    ((((inv_pow_tendsto 1 (by norm_num) _).add (inv_pow_tendsto 2 (by norm_num) _)).sub (inv_pow_tendsto 4 (by norm_num) _)).add (inv_pow_tendsto 6 (by norm_num) _)).sub GG_tendsto
  have := tele (x0 := 20) (fun x hx => ?_) l hx
  · have e : 1 / (2 * x) + 1 / (8 * x ^ 2) - 1 / (64 * x ^ 4) + 1 / (128 * x ^ 6) = 1 / 2 / x ^ 1 + 1 / 8 / x ^ 2 - 1 / 64 / x ^ 4 + 1 / 128 / x ^ 6 := by
      have : 0 < x := by linarith
      field_simp
    rw [e]; linarith
  · have h1 := GG_step (show 0 < x by linarith)
    have h2 : 0 ≤ ((1 / 2 / x ^ 1 + 1 / 8 / x ^ 2 - 1 / 64 / x ^ 4 + 1 / 128 / x ^ 6) - (1 / 2 / (x + 1) ^ 1 + 1 / 8 / (x + 1) ^ 2 - 1 / 64 / (x + 1) ^ 4 + 1 / 128 / (x + 1) ^ 6)) - (1 / x - 1 / (x + 1/2)) := by
      obtain ⟨t, rfl⟩ : ∃ t, x = 20 + t := ⟨x - 20, by ring⟩
      have ht : 0 ≤ t := by linarith
      have e : ((1 / 2 / (20 + t) ^ 1 + 1 / 8 / (20 + t) ^ 2 - 1 / 64 / (20 + t) ^ 4 + 1 / 128 / (20 + t) ^ 6) -
          (1 / 2 / (20 + t + 1) ^ 1 + 1 / 8 / (20 + t + 1) ^ 2 - 1 / 64 / (20 + t + 1) ^ 4 + 1 / 128 / (20 + t + 1) ^ 6)) - (1 / (20 + t) - 1 / (20 + t + 1/2)) =
          (17*t^4 + 1394*t^3 + 42865*t^2 + 585808*t + 3002161) / (128*(20+t)^6*(20+t+1)^6*(2*(20+t)+1)) := by field_simp; ring
      rw [e]; positivity
    linarith

theorem GG_sum {x : ℝ} (hx : 0 < x) (n : ℕ) : GG x = ∑ j ∈ Finset.range n, (1 / (x + j) - 1 / (x + j + 1/2)) + GG (x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have := GG_step (show 0 < x + n by positivity)
    push_cast; rw [← add_assoc]; linarith

/-- `(Γ(x+½)/Γ(x))²` -/
def Rr (x : ℝ) : ℝ := (Real.Gamma (x + 1/2) / Real.Gamma x) ^ 2

theorem Rr_pos {x : ℝ} (hx : 0 < x) : 0 < Rr x := by
  have := Real.Gamma_pos_of_pos hx; have := Real.Gamma_pos_of_pos (show 0 < x + 1/2 by linarith)
  unfold Rr; positivity

theorem R_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Real.Gamma (x + 1/2) / Real.Gamma x ≤ Real.Gamma (y + 1/2) / Real.Gamma y := by
  have hy := hx.trans_le hxy
  have h1 : MonotoneOn (fun a => Real.log (Real.Gamma (a + 1/2)) - Real.log (Real.Gamma a)) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun t ht => (logR_deriv ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]; exact fun t ht => (logR_deriv ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro t ht
      have ht : 0 < t := ht
      rw [(logR_deriv ht).deriv]; exact le_trans (by positivity) (GG_low ht)
  have g : ∀ t : ℝ, 0 < t → 0 < Real.Gamma t := fun t ht => Real.Gamma_pos_of_pos ht
  have h2 := h1 (mem_Ioi.2 hx) (mem_Ioi.2 hy) hxy
  simp only at h2
  rw [← Real.log_div (g _ (by linarith)).ne' (g _ hx).ne', ← Real.log_div (g _ (by linarith)).ne' (g _ hy).ne'] at h2
  exact (Real.log_le_log_iff (div_pos (g _ (by linarith)) (g _ hx)) (div_pos (g _ (by linarith)) (g _ hy))).1 h2

theorem Rr_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Rr x ≤ Rr y := by
  have h1 := Real.Gamma_pos_of_pos hx; have h2 := Real.Gamma_pos_of_pos (show 0 < x + 1/2 by linarith)
  unfold Rr; gcongr ?_ ^ 2; exact R_mono hx hxy

theorem R_mul {x : ℝ} (hx : 0 < x) : Real.Gamma (x + 1/2) / Real.Gamma x * (Real.Gamma (x + 1/2 + 1/2) / Real.Gamma (x + 1/2)) = x := by
  have h1 := Real.Gamma_pos_of_pos hx; have h2 := Real.Gamma_pos_of_pos (show 0 < x + 1/2 by linarith)
  rw [show x + 1/2 + 1/2 = x + 1 by ring, Real.Gamma_add_one hx.ne']; field_simp

theorem Rr_le {x : ℝ} (hx : 0 < x) : Rr x ≤ x := by
  have h1 := Real.Gamma_pos_of_pos hx; have h2 := Real.Gamma_pos_of_pos (show 0 < x + 1/2 by linarith)
  have h := R_mono hx (show x ≤ x + 1/2 by linarith)
  calc Rr x = Real.Gamma (x + 1/2) / Real.Gamma x * (Real.Gamma (x + 1/2) / Real.Gamma x) := by unfold Rr; ring
    _ ≤ Real.Gamma (x + 1/2) / Real.Gamma x * (Real.Gamma (x + 1/2 + 1/2) / Real.Gamma (x + 1/2)) := by gcongr
    _ = x := R_mul hx

theorem Rr_ge {x : ℝ} (hx : 1/2 < x) : x - 1/2 ≤ Rr x := by
  have hx' : 0 < x - 1/2 := by linarith
  have h1 := Real.Gamma_pos_of_pos (show 0 < x by linarith); have h2 := Real.Gamma_pos_of_pos (show 0 < x + 1/2 by linarith)
  have h := R_mono hx' (show x - 1/2 ≤ x by linarith)
  have h3 := R_mul hx'
  rw [sub_add_cancel] at h h3
  calc x - 1/2 = _ := h3.symm
    _ ≤ Real.Gamma (x + 1/2) / Real.Gamma x * (Real.Gamma (x + 1/2) / Real.Gamma x) := by gcongr
    _ = Rr x := by unfold Rr; ring

theorem Rr_step {x : ℝ} (hx : 0 < x) : Rr (x + 1) = Rr x * ((x + 1/2) / x) ^ 2 := by
  have h1 := Real.Gamma_pos_of_pos hx; have h2 := Real.Gamma_pos_of_pos (show 0 < x + 1/2 by linarith)
  have h3 : 0 < x + 1/2 := by linarith
  unfold Rr
  rw [show x + 1 + 1/2 = (x + 1/2) + 1 by ring, Real.Gamma_add_one hx.ne', Real.Gamma_add_one h3.ne']; field_simp

theorem Rr_prod {x : ℝ} (hx : 0 < x) (n : ℕ) : Rr x = (∏ j ∈ Finset.range n, ((x + j) / (x + j + 1/2)) ^ 2) * Rr (x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Rr_step (show 0 < x + n by positivity)
    have h2 : 0 < x + n := by positivity
    rw [Finset.prod_range_succ, ih]
    push_cast; rw [← add_assoc, h]
    have e : ((x + n) / (x + n + 1/2)) ^ 2 * ((x + n + 1/2) / (x + n)) ^ 2 = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm (x + n), div_self (by positivity), one_pow]
    linear_combination (-(∏ j ∈ Finset.range n, ((x + j) / (x + j + 1/2)) ^ 2) * Rr (x + n)) * e

theorem Rr_div_tendsto : Tendsto (fun x => Rr x / x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 - 1 / 2 / x ^ 1) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub (inv_pow_tendsto 1 (by norm_num) _)
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1/2)] with x hx
    have h0 : 0 < x := by linarith
    have : 1 - 1 / 2 / x ^ 1 = (x - 1/2) / x := by field_simp
    rw [this]; gcongr; exact Rr_ge hx
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [div_le_one hx]; exact Rr_le hx

def P2 (x : ℝ) : ℝ := x - 1/4 + 1 / 32 / x + 1 / 128 / x ^ 2
def P1 (x : ℝ) : ℝ := P2 x - 1 / 256 / x ^ 3

theorem P2_t : Tendsto (fun x => P2 x / x) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => 1 - 1 / 4 / x ^ 1 + 1 / 32 / x ^ 2 + 1 / 128 / x ^ 3) atTop (𝓝 (1 - 0 + 0 + 0)) :=
    ((tendsto_const_nhds.sub (inv_pow_tendsto 1 (by norm_num) _)).add (inv_pow_tendsto 2 (by norm_num) _)).add (inv_pow_tendsto 3 (by norm_num) _)
  rw [sub_zero, add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold P2; field_simp
theorem P1_t : Tendsto (fun x => P1 x / x) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => P2 x / x - 1 / 256 / x ^ 4) atTop (𝓝 (1 - 0)) := P2_t.sub (inv_pow_tendsto 4 (by norm_num) _)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold P1; field_simp

theorem P2_pos {x : ℝ} (hx : 20 ≤ x) : 0 < P2 x := by
  have h1 : 0 < x := by linarith
  have h2 : 0 < 1 / 32 / x := by positivity
  have h3 : 0 < 1 / 128 / x ^ 2 := by positivity
  unfold P2; linarith
theorem P1_pos {x : ℝ} (hx : 20 ≤ x) : 0 < P1 x := by
  have h1 : 0 < x := by linarith
  have h2 : 0 < 1 / 32 / x := by positivity
  have h3 : 0 < 1 / 128 / x ^ 2 := by positivity
  have h4 : 1 / 256 / x ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1:ℝ) ≤ x ^ 3 := one_le_pow₀ (by linarith)
    linarith
  unfold P1 P2; linarith

theorem Rr_low {x : ℝ} (hx : 20 ≤ x) : P1 x ≤ Rr x := by
  have l : Tendsto (fun x => Rr x / P1 x) atTop (𝓝 1) := by
    have := Rr_div_tendsto.div P1_t one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 20] with x hx
    have h1 : 0 < x := by linarith
    have := P1_pos hx
    simp only [Pi.div_apply]; field_simp
  have := tele (x0 := 20) (fun x hx => ?_) l hx
  · rwa [le_div_iff₀ (P1_pos hx), one_mul] at this
  · have h1 : 0 < x := by linarith
    have p1 := P1_pos hx; have p2 := P1_pos (show 20 ≤ x + 1 by linarith)
    have h2 : 0 ≤ P1 (x + 1) * x ^ 2 - (x + 1/2) ^ 2 * P1 x := by
      obtain ⟨t, rfl⟩ : ∃ t, x = 20 + t := ⟨x - 20, by ring⟩
      have ht : 0 ≤ t := by linarith
      have e : P1 (20 + t + 1) * (20 + t) ^ 2 - (20 + t + 1/2) ^ 2 * P1 (20 + t) =
          (6*t^4 + 475*t^3 + 14097*t^2 + 185885*t + 918901) / (1024*(20+t)^3*(20+t+1)^3) := by unfold P1 P2; field_simp; ring
      rw [e]; positivity
    rw [Rr_step h1, div_le_div_iff₀ p2 p1, div_pow]
    have h3 := Rr_pos h1
    have e : Rr x * ((x + 1/2) ^ 2 / x ^ 2) * P1 x = Rr x * ((x + 1/2) ^ 2 * P1 x / x ^ 2) := by ring
    rw [e]
    gcongr
    rw [div_le_iff₀ (by positivity)]; linarith

theorem Rr_high {x : ℝ} (hx : 20 ≤ x) : Rr x ≤ P2 x := by
  have l : Tendsto (fun x => -(Rr x / P2 x)) atTop (𝓝 (-1)) := by
    refine Tendsto.neg ?_
    have := Rr_div_tendsto.div P2_t one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 20] with x hx
    have h1 : 0 < x := by linarith
    have := P2_pos hx
    simp only [Pi.div_apply]; field_simp
  have := tele (x0 := 20) (fun x hx => ?_) l hx
  · have := neg_le_neg_iff.1 this
    rwa [div_le_iff₀ (P2_pos hx), one_mul] at this
  · have h1 : 0 < x := by linarith
    have p1 := P2_pos hx; have p2 := P2_pos (show 20 ≤ x + 1 by linarith)
    have h2 : 0 ≤ (x + 1/2) ^ 2 * P2 x - P2 (x + 1) * x ^ 2 := by
      obtain ⟨t, rfl⟩ : ∃ t, x = 20 + t := ⟨x - 20, by ring⟩
      have ht : 0 ≤ t := by linarith
      have e : (20 + t + 1/2) ^ 2 * P2 (20 + t) - P2 (20 + t + 1) * (20 + t) ^ 2 =
          (5*t^2 + 210*t + 2201) / (512*(20+t)^2*(20+t+1)^2) := by unfold P2; field_simp; ring
      rw [e]; positivity
    refine neg_le_neg ?_
    rw [Rr_step h1, div_le_div_iff₀ p1 p2, div_pow]
    have h3 := Rr_pos h1
    have e : Rr x * ((x + 1/2) ^ 2 / x ^ 2) * P2 x = Rr x * ((x + 1/2) ^ 2 * P2 x / x ^ 2) := by ring
    rw [e]
    gcongr
    rw [le_div_iff₀ (by positivity)]; linarith

end

end Tearing
