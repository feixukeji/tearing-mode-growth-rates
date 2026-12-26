import Tearing.NB10

/-! # The MHD equations in physical space, for one state -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate ContDiff

namespace Tearing

noncomputable section

variable {k : ℝ}

variable (k) in
/-- Fourier transform of component `i` of the state `w` -/
def uh (w : H4) (i : Fin 4) (p : ℝ × ℤ) : ℂ := ((La k p ^ (-(7/4):ℝ) : ℝ) : ℂ) * w i p

theorem uh_int (hk : 0 < k) (w : H4) (i : Fin 4) {m : ℝ × ℤ → ℂ} (hm : Measurable m) (h : ∀ p, ‖m p‖ ≤ La k p) : Integrable (fun p => m p * uh k w i p) μZ := by
  refine (wt_int hk (s := -(3/4)) le_rfl (Lp.memLp (w i))).norm.mono' (hm.aestronglyMeasurable.mul (((Complex.measurable_ofReal.comp (La_rpow_meas k _)).aestronglyMeasurable).mul
    (Lp.memLp (w i)).aestronglyMeasurable)) (Eventually.of_forall fun p => ?_)
  have hL := La_pos k p
  unfold uh
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have e : La k p ^ (-(3/4):ℝ) = La k p * La k p ^ (-(7/4):ℝ) := by nth_rw 2 [← Real.rpow_one (La k p)]; rw [← Real.rpow_add hL]; norm_num
  rw [e, mul_assoc]; gcongr; exact h p

theorem zx_le (p : ℝ × ℤ) : |zx p| ≤ La k p := by rw [La_zz, abs_le]; constructor <;> nlinarith [sq_nonneg (zx p - 1), sq_nonneg (zx p + 1), sq_nonneg (zy k p)]
theorem zy_le (p : ℝ × ℤ) : |zy k p| ≤ La k p := by rw [La_zz, abs_le]; constructor <;> nlinarith [sq_nonneg (zy k p - 1), sq_nonneg (zy k p + 1), sq_nonneg (zx p)]

theorem mzx : Measurable fun p => (zx p : ℂ) * Complex.I := by have := zx_meas; fun_prop
theorem mzy : Measurable fun p => (zy k p : ℂ) * Complex.I := by have := zy_meas k; fun_prop

theorem uh0 (hk : 0 < k) (w : H4) (i : Fin 4) : Integrable (uh k w i) μZ := by
  have := uh_int hk w i (m := fun _ => 1) measurable_const (fun p => by rw [norm_one]; exact La_one k p); simpa using this
theorem uhx (hk : 0 < k) (w : H4) (i : Fin 4) : Integrable (ix (uh k w i)) μZ :=
  uh_int hk w i mzx fun p => by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact zx_le p
theorem uhy (hk : 0 < k) (w : H4) (i : Fin 4) : Integrable (iy k (uh k w i)) μZ :=
  uh_int hk w i mzy fun p => by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact zy_le p

theorem uh2 (hk : 0 < k) (w : H4) (i : Fin 4) : Integrable (ix (ix (uh k w i))) μZ ∧ Integrable (iy k (ix (uh k w i))) μZ ∧ Integrable (ix (iy k (uh k w i))) μZ ∧
    Integrable (iy k (iy k (uh k w i))) μZ := by
  have key : ∀ a b : ℝ × ℤ → ℝ, Measurable (fun p => (a p : ℂ) * Complex.I) → Measurable (fun p => (b p : ℂ) * Complex.I) → (∀ p, |a p| * |b p| ≤ La k p) →
      Integrable (fun p => (a p : ℂ) * Complex.I * ((b p : ℂ) * Complex.I * uh k w i p)) μZ := fun a b ha hb h => by
    have := uh_int hk w i (ha.mul hb) (fun p => by rw [Pi.mul_apply, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one, Complex.norm_real, Complex.norm_real]; exact h p)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.mul_apply]; ring
  have hs : ∀ a b : ℝ, |a| * |b| ≤ 1 + a ^ 2 + b ^ 2 := fun a b => by nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
  refine ⟨key zx zx mzx mzx fun p => ?_, key (zy k) zx mzy mzx fun p => ?_, key zx (zy k) mzx mzy fun p => ?_, key (zy k) (zy k) mzy mzy fun p => ?_⟩
  · rw [La_zz, abs_mul_abs_self]; nlinarith [sq_nonneg (zy k p)]
  · rw [La_zz]; have := hs (zy k p) (zx p); linarith
  · rw [La_zz]; exact hs _ _
  · rw [La_zz, abs_mul_abs_self]; nlinarith [sq_nonneg (zx p)]

theorem uhI (hk : 0 < k) (w : H4) (i : Fin 4) : I1 k (uh k w i) := ⟨uh0 hk w i, uhx hk w i, uhy hk w i⟩
theorem uhIx (hk : 0 < k) (w : H4) (i : Fin 4) : I1 k (ix (uh k w i)) := ⟨uhx hk w i, (uh2 hk w i).1, (uh2 hk w i).2.1⟩
theorem uhIy (hk : 0 < k) (w : H4) (i : Fin 4) : I1 k (iy k (uh k w i)) := ⟨uhy hk w i, (uh2 hk w i).2.2.1, (uh2 hk w i).2.2.2⟩


theorem ph_S (w : H4) (i : Fin 4) (x y : ℝ) : ph k (cS0 k i w) x y = ev k (uh k w i) x y := by
  obtain ⟨C, hC, b⟩ := sg_Bd k
  refine ev_congr ?_ x y
  filter_upwards [mG_ae hC b (w i)] with p hp
  have hL := La_pos k p
  have e : La k p ^ (-(7/4):ℝ) = La k p ^ (-1:ℝ) * La k p ^ (-(3/4):ℝ) := by rw [← Real.rpow_add hL]; norm_num
  unfold wf uh cS0
  rw [ContinuousLinearMap.comp_apply]
  change _ * (mG μZ (sg k) (w i)) p = _
  rw [hp, e]; unfold sg; simp only [rc]; push_cast; ring
theorem ph_X (w : H4) (i : Fin 4) (x y : ℝ) : ph k (cX k i w) x y = ev k (ix (uh k w i)) x y := by
  obtain ⟨C, hC, b⟩ := dx_Bd k
  refine ev_congr ?_ x y
  filter_upwards [mG_ae hC b (w i)] with p hp
  have hL := La_pos k p
  have e : La k p ^ (-(7/4):ℝ) = La k p ^ (-1:ℝ) * La k p ^ (-(3/4):ℝ) := by rw [← Real.rpow_add hL]; norm_num
  unfold wf ix uh cX
  rw [ContinuousLinearMap.comp_apply]
  change _ * (mG μZ (dx k) (w i)) p = _
  rw [hp, e]; unfold dx; push_cast; ring
theorem ph_Y (w : H4) (i : Fin 4) (x y : ℝ) : ph k (cY k i w) x y = ev k (iy k (uh k w i)) x y := by
  obtain ⟨C, hC, b⟩ := dy_Bd k
  refine ev_congr ?_ x y
  filter_upwards [mG_ae hC b (w i)] with p hp
  have hL := La_pos k p
  have e : La k p ^ (-(7/4):ℝ) = La k p ^ (-1:ℝ) * La k p ^ (-(3/4):ℝ) := by rw [← Real.rpow_add hL]; norm_num
  unfold wf iy uh cY
  rw [ContinuousLinearMap.comp_apply]
  change _ * (mG μZ (dy k) (w i)) p = _
  rw [hp, e]; unfold dy; push_cast; ring

theorem ph_add (hk : 0 < k) (f g : LG) (x y : ℝ) : ph k (f + g : LG) x y = ph k f x y + ph k g x y := by
  have e : wf k (f + g : LG) =ᵐ[μZ] fun p => (1:ℂ) * wf k f p + wf k g p := by
    filter_upwards [Lp.coeFn_add f g] with p hp; unfold wf; rw [hp, Pi.add_apply]; ring
  unfold ph; rw [ev_congr e, ev_lin _ (wf_L1 hk (Lp.memLp f)) (wf_L1 hk (Lp.memLp g)), one_mul]
theorem ph_neg (f : LG) (x y : ℝ) : ph k (-f : LG) x y = -ph k f x y := by
  have e : wf k (-f : LG) =ᵐ[μZ] fun p => -wf k f p := by
    filter_upwards [Lp.coeFn_neg f] with p hp; unfold wf; rw [hp, Pi.neg_apply]; ring
  unfold ph; rw [ev_congr e]; unfold ev; rw [← integral_neg]; congr 1; funext p; ring
theorem ph_sub (hk : 0 < k) (f g : LG) (x y : ℝ) : ph k (f - g : LG) x y = ph k f x y - ph k g x y := by
  rw [sub_eq_add_neg, ph_add hk, ph_neg, sub_eq_add_neg]

/-! ### real fields -/

variable (k) in
/-- component `i` in physical space, and its derivatives -/
def fd (w : H4) (i : Fin 4) (x y : ℝ) : ℝ := (ev k (uh k w i) x y).re
variable (k) in
def fx (w : H4) (i : Fin 4) (x y : ℝ) : ℝ := (ev k (ix (uh k w i)) x y).re
variable (k) in
def fy (w : H4) (i : Fin 4) (x y : ℝ) : ℝ := (ev k (iy k (uh k w i)) x y).re

theorem uh_herm {w : H4} (hw : cH w = w) (i : Fin 4) : ∀ᵐ p ∂μZ, conj (uh k w i (-p)) = uh k w i p := by
  have h1 : cG (w i) = w i := congrFun hw i
  filter_upwards [cG_ae (w i)] with p hp
  rw [h1] at hp
  unfold uh; rw [La_neg, map_mul, Complex.conj_ofReal, hp]

theorem re_of_conj {z : ℂ} (h : conj z = z) : ((z.re : ℝ) : ℂ) = z := Complex.conj_eq_iff_re.1 h

theorem fd_c {w : H4} (hw : cH w = w) (i : Fin 4) (x y : ℝ) : (fd k w i x y : ℂ) = ev k (uh k w i) x y := re_of_conj (ev_real (uh_herm hw i) x y)
theorem fx_c {w : H4} (hw : cH w = w) (i : Fin 4) (x y : ℝ) : (fx k w i x y : ℂ) = ev k (ix (uh k w i)) x y := by
  refine re_of_conj (ev_real ?_ x y)
  filter_upwards [uh_herm hw i] with p hp
  unfold ix; rw [map_mul, map_mul, hp, zx_neg, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
theorem fy_c {w : H4} (hw : cH w = w) (i : Fin 4) (x y : ℝ) : (fy k w i x y : ℂ) = ev k (iy k (uh k w i)) x y := by
  refine re_of_conj (ev_real ?_ x y)
  filter_upwards [uh_herm hw i] with p hp
  unfold iy; rw [map_mul, map_mul, hp, zy_neg, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

theorem hd_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) : HasDerivAt (fun x => (f x).re) f'.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

theorem fd_dx (hk : 0 < k) (w : H4) (i : Fin 4) (x y : ℝ) : HasDerivAt (fun x => fd k w i x y) (fx k w i x y) x := hd_re (ev_dx (uhI hk w i) x y)
theorem fd_dy (hk : 0 < k) (w : H4) (i : Fin 4) (x y : ℝ) : HasDerivAt (fun y => fd k w i x y) (fy k w i x y) y := hd_re (ev_dy (uhI hk w i) x y)
theorem fx_dx (hk : 0 < k) (w : H4) (i : Fin 4) (x y : ℝ) : HasDerivAt (fun x => fx k w i x y) (ev k (ix (ix (uh k w i))) x y).re x := hd_re (ev_dx (uhIx hk w i) x y)
theorem fx_dy (hk : 0 < k) (w : H4) (i : Fin 4) (x y : ℝ) : HasDerivAt (fun y => fx k w i x y) (ev k (iy k (ix (uh k w i))) x y).re y := hd_re (ev_dy (uhIx hk w i) x y)
theorem fy_dx (hk : 0 < k) (w : H4) (i : Fin 4) (x y : ℝ) : HasDerivAt (fun x => fy k w i x y) (ev k (ix (iy k (uh k w i))) x y).re x := hd_re (ev_dx (uhIy hk w i) x y)
theorem fy_dy (hk : 0 < k) (w : H4) (i : Fin 4) (x y : ℝ) : HasDerivAt (fun y => fy k w i x y) (ev k (iy k (iy k (uh k w i))) x y).re y := hd_re (ev_dy (uhIy hk w i) x y)

theorem fd_C2 (hk : 0 < k) (w : H4) (i : Fin 4) : ContDiff ℝ 2 fun z : ℝ × ℝ => fd k w i z.1 z.2 :=
  Complex.reCLM.contDiff.comp (ev_C2 (uhI hk w i) (uhIx hk w i) (uhIy hk w i))
theorem fd_per (hk : 0 < k) (w : H4) (i : Fin 4) (x y : ℝ) : fd k w i x (y + 2 * Real.pi / k) = fd k w i x y := by unfold fd; rw [ev_per hk]

/-- `ix` and `iy` commute -/
theorem ixy (f : ℝ × ℤ → ℂ) : ix (iy k f) = iy k (ix f) := by funext p; unfold ix iy; ring

/-! ### divergence -/

theorem P0_div {w : H4} (hP : P0 k w = w) : (∀ᵐ p ∂μZ, (zx p : ℂ) * w 0 p + (zy k p : ℂ) * w 1 p = 0) ∧ ∀ᵐ p ∂μZ, (zx p : ℂ) * w 2 p + (zy k p : ℂ) * w 3 p = 0 := by
  obtain ⟨C1, hC1, b1⟩ := pxx_Bd k; obtain ⟨C2, hC2, b2⟩ := pxy_Bd k; obtain ⟨C3, hC3, b3⟩ := pyy_Bd k
  have key : ∀ a b a' b' : LG, a' = mG μZ (rc (pxx k)) a + mG μZ (rc (pxy k)) b → b' = mG μZ (rc (pxy k)) a + mG μZ (rc (pyy k)) b →
      ∀ᵐ p ∂μZ, (zx p : ℂ) * a' p + (zy k p : ℂ) * b' p = 0 := fun a b a' b' ha hb => by
    filter_upwards [mG_ae hC1 b1 a, mG_ae hC2 b2 b, mG_ae hC2 b2 a, mG_ae hC3 b3 b, Lp.coeFn_add (mG μZ (rc (pxx k)) a) (mG μZ (rc (pxy k)) b),
      Lp.coeFn_add (mG μZ (rc (pxy k)) a) (mG μZ (rc (pyy k)) b)] with p a1 a2 a3 a4 a5 a6
    rw [ha, hb, a5, a6, Pi.add_apply, Pi.add_apply, a1, a2, a3, a4]
    have e1 : zx p * pxx k p + zy k p * pxy k p = 0 := by
      unfold pxx pxy
      rcases eq_or_ne (zx p ^ 2 + zy k p ^ 2) 0 with h | h
      · have : zx p = 0 := by nlinarith [sq_nonneg (zx p), sq_nonneg (zy k p)]
        rw [this]; simp
      · field_simp; ring
    have e2 : zx p * pxy k p + zy k p * pyy k p = 0 := by
      unfold pyy pxy
      rcases eq_or_ne (zx p ^ 2 + zy k p ^ 2) 0 with h | h
      · have : zy k p = 0 := by nlinarith [sq_nonneg (zx p), sq_nonneg (zy k p)]
        rw [this]; simp
      · field_simp; ring
    have e1' : (zx p : ℂ) * (pxx k p : ℂ) + (zy k p : ℂ) * (pxy k p : ℂ) = 0 := by exact_mod_cast e1
    have e2' : (zx p : ℂ) * (pxy k p : ℂ) + (zy k p : ℂ) * (pyy k p : ℂ) = 0 := by exact_mod_cast e2
    simp only [rc]
    linear_combination (a p) * e1' + (b p) * e2'
  exact ⟨key (w 0) (w 1) (w 0) (w 1) (by have := congrFun hP 0; rw [P0_0] at this; exact this.symm) (by have := congrFun hP 1; rw [P0_1] at this; exact this.symm),
    key (w 2) (w 3) (w 2) (w 3) (by have := congrFun hP 2; rw [P0_2] at this; exact this.symm) (by have := congrFun hP 3; rw [P0_3] at this; exact this.symm)⟩

/-- the four second derivatives needed -/
theorem fd_div (hk : 0 < k) {w : H4} (hP : P0 k w = w) (x y : ℝ) :
    fx k w 0 x y + fy k w 1 x y = 0 ∧ fx k w 2 x y + fy k w 3 x y = 0 ∧
    -- `∂_y j = -Δ h_x`, `∂_x j = Δ h_y`
    (ev k (iy k (ix (uh k w 3))) x y).re - (ev k (iy k (iy k (uh k w 2))) x y).re = -((ev k (ix (ix (uh k w 2))) x y).re + (ev k (iy k (iy k (uh k w 2))) x y).re) ∧
    (ev k (ix (ix (uh k w 3))) x y).re - (ev k (ix (iy k (uh k w 2))) x y).re = (ev k (ix (ix (uh k w 3))) x y).re + (ev k (iy k (iy k (uh k w 3))) x y).re := by
  obtain ⟨d1, d2⟩ := P0_div hP
  have z : ∀ {f g : ℝ × ℤ → ℂ}, Integrable f μZ → Integrable g μZ → (∀ᵐ p ∂μZ, f p + g p = 0) → (ev k f x y).re + (ev k g x y).re = 0 := fun {f g} hf hg h => by
    have h1 := ev_lin (k := k) 1 hf hg x y
    have h2 : ev k (fun p => (1:ℂ) * f p + g p) x y = 0 := by
      rw [ev_congr (g := fun _ => 0) (by filter_upwards [h] with p hp; rw [one_mul, hp])]; unfold ev; simp
    rw [h2, one_mul] at h1
    have := congrArg Complex.re h1; simpa using this.symm
  refine ⟨z (uhx hk w 0) (uhy hk w 1) ?_, z (uhx hk w 2) (uhy hk w 3) ?_, ?_, ?_⟩
  · filter_upwards [d1] with p hp; unfold ix iy uh; linear_combination (Complex.I * ((La k p ^ (-(7/4):ℝ) : ℝ) : ℂ)) * hp
  · filter_upwards [d2] with p hp; unfold ix iy uh; linear_combination (Complex.I * ((La k p ^ (-(7/4):ℝ) : ℝ) : ℂ)) * hp
  · have := z (uh2 hk w 2).1 (uh2 hk w 3).2.1 (by
      filter_upwards [d2] with p hp; unfold ix iy uh; linear_combination ((zx p : ℂ) * Complex.I * Complex.I * ((La k p ^ (-(7/4):ℝ) : ℝ) : ℂ)) * hp)
    linarith
  · have := z (uh2 hk w 2).2.2.1 (uh2 hk w 3).2.2.2 (by
      filter_upwards [d2] with p hp; unfold ix iy uh; linear_combination ((zy k p : ℂ) * Complex.I * Complex.I * ((La k p ^ (-(7/4):ℝ) : ℝ) : ℂ)) * hp)
    linarith

end

end Tearing
