import Tearing.NB12

/-! # Classical solutions of the MHD equations; norms on the strip -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate ContDiff

namespace Tearing

noncomputable section

/-! ### definitions: these are part of the statement of Theorem F -/

section defs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- `∂_x f` -/
def pX (f : ℝ → ℝ → E) (x y : ℝ) : E := deriv (fun s => f s y) x
/-- `∂_y f` -/
def pY (f : ℝ → ℝ → E) (x y : ℝ) : E := deriv (fun s => f x s) y
/-- `Δ f` -/
def lap (f : ℝ → ℝ → E) (x y : ℝ) : E := pX (pX f) x y + pY (pY f) x y
/-- the current `J_z = ∂_x B_y - ∂_y B_x` -/
def curJ (b1 b2 : ℝ → ℝ → E) (x y : ℝ) : E := pX b2 x y - pY b1 x y
/-- square of the `L²` norm over the strip `Ω = ℝ × (ℝ/(2π/k)ℤ)` -/
def L2sq (k : ℝ) (f : ℝ → ℝ → E) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y in Ioc 0 (2 * Real.pi / k), ‖f x y‖ₑ ^ 2
/-- square of the `H²` norm over the strip -/
def H2sq (k : ℝ) (f : ℝ → ℝ → E) : ℝ≥0∞ :=
  L2sq k f + L2sq k (pX f) + L2sq k (pY f) + L2sq k (pX (pX f)) + L2sq k (pX (pY f)) + L2sq k (pY (pY f))

end defs

/-- the `z`-component of `u × B - η J + E_ext`, `E_ext = η F'(x) e_z` -/
def emf (F : ℝ → ℝ) (η : ℝ) (u1 u2 b1 b2 : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := u1 x y * b2 x y - u2 x y * b1 x y - η * curJ b1 b2 x y + η * deriv F x

/-- `(u, B, p)` is a classical solution on `[0,T]`, `2π/k`-periodic in `y`, of
`∂_t u + u·∇u = -∇p + J×B + νΔu`, `∂_t B = ∇×(u×B - ηJ + ηF' e_z)`, `∇·u = ∇·B = 0`  (equation (1) of the paper, constant resistivity).
All functions have arguments `t x y`. -/
structure IsMHD (F : ℝ → ℝ) (k ν η T : ℝ) (u1 u2 b1 b2 p : ℝ → ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z : ℝ × ℝ => u1 t z.1 z.2) ∧ ContDiff ℝ 2 (fun z : ℝ × ℝ => u2 t z.1 z.2) ∧
    ContDiff ℝ 2 (fun z : ℝ × ℝ => b1 t z.1 z.2) ∧ ContDiff ℝ 2 (fun z : ℝ × ℝ => b2 t z.1 z.2) ∧ ContDiff ℝ 1 (fun z : ℝ × ℝ => p t z.1 z.2)
  per : ∀ t ∈ Icc 0 T, ∀ x y, u1 t x (y + 2 * Real.pi / k) = u1 t x y ∧ u2 t x (y + 2 * Real.pi / k) = u2 t x y ∧
    b1 t x (y + 2 * Real.pi / k) = b1 t x y ∧ b2 t x (y + 2 * Real.pi / k) = b2 t x y ∧ p t x (y + 2 * Real.pi / k) = p t x y
  div_u : ∀ t ∈ Icc 0 T, ∀ x y, pX (u1 t) x y + pY (u2 t) x y = 0
  div_b : ∀ t ∈ Icc 0 T, ∀ x y, pX (b1 t) x y + pY (b2 t) x y = 0
  mom1 : ∀ t ∈ Icc 0 T, ∀ x y, HasDerivWithinAt (fun s => u1 s x y) (-(u1 t x y * pX (u1 t) x y + u2 t x y * pY (u1 t) x y) - pX (p t) x y
    - curJ (b1 t) (b2 t) x y * b2 t x y + ν * lap (u1 t) x y) (Icc 0 T) t
  mom2 : ∀ t ∈ Icc 0 T, ∀ x y, HasDerivWithinAt (fun s => u2 s x y) (-(u1 t x y * pX (u2 t) x y + u2 t x y * pY (u2 t) x y) - pY (p t) x y
    + curJ (b1 t) (b2 t) x y * b1 t x y + ν * lap (u2 t) x y) (Icc 0 T) t
  ind1 : ∀ t ∈ Icc 0 T, ∀ x y, HasDerivWithinAt (fun s => b1 s x y) (pY (emf F η (u1 t) (u2 t) (b1 t) (b2 t)) x y) (Icc 0 T) t
  ind2 : ∀ t ∈ Icc 0 T, ∀ x y, HasDerivWithinAt (fun s => b2 s x y) (-pX (emf F η (u1 t) (u2 t) (b1 t) (b2 t)) x y) (Icc 0 T) t

/-! ### derivatives of the fields of a state -/

variable {k : ℝ} (hk : 0 < k)
include hk

theorem fd_pX (w : H4) (i : Fin 4) : pX (fd k w i) = fx k w i := by funext x y; exact (fd_dx hk w i x y).deriv
theorem fd_pY (w : H4) (i : Fin 4) : pY (fd k w i) = fy k w i := by funext x y; exact (fd_dy hk w i x y).deriv
theorem fd_pXX (w : H4) (i : Fin 4) : pX (pX (fd k w i)) = fun x y => (ev k (ix (ix (uh k w i))) x y).re := by rw [fd_pX hk]; funext x y; exact (fx_dx hk w i x y).deriv
theorem fd_pXY (w : H4) (i : Fin 4) : pX (pY (fd k w i)) = fun x y => (ev k (ix (iy k (uh k w i))) x y).re := by rw [fd_pY hk]; funext x y; exact (fy_dx hk w i x y).deriv
theorem fd_pYY (w : H4) (i : Fin 4) : pY (pY (fd k w i)) = fun x y => (ev k (iy k (iy k (uh k w i))) x y).re := by rw [fd_pY hk]; funext x y; exact (fy_dy hk w i x y).deriv

theorem fd_lap (w : H4) (i : Fin 4) (x y : ℝ) : lap (fd k w i) x y = (ev k (ix (ix (uh k w i))) x y).re + (ev k (iy k (iy k (uh k w i))) x y).re := by
  unfold lap; rw [fd_pXX hk, fd_pYY hk]

/-! ### norms -/

theorem L2sq_ev {f : ℝ × ℤ → ℂ} (h1 : Integrable f μZ) (a : LG) (h : ∀ᵐ p ∂μZ, ‖f p‖ ≤ ‖a p‖) : L2sq k (fun x y => (ev k f x y).re) ≤ ENNReal.ofReal (2 * Real.pi / k * ‖a‖ ^ 2) := by
  have h2 : MemLp f 2 μZ := (Lp.memLp a).of_le h1.aestronglyMeasurable h
  calc _ ≤ ∫⁻ x, ∫⁻ y in Ioc 0 (2 * Real.pi / k), ‖ev k f x y‖ₑ ^ 2 := by
        unfold L2sq
        refine lintegral_mono fun x => lintegral_mono fun y => ?_
        gcongr ?_ ^ 2
        rw [enorm_le_iff_norm_le]; exact Complex.abs_re_le_norm _
    _ = ENNReal.ofReal (2 * Real.pi / k) * ∫⁻ p, ‖f p‖ₑ ^ 2 ∂μZ := plancherel hk h1 h2
    _ ≤ ENNReal.ofReal (2 * Real.pi / k) * ENNReal.ofReal (‖a‖ ^ 2) := by
        rw [nsq]
        refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
        filter_upwards [h] with p hp
        gcongr ?_ ^ 2; rw [enorm_le_iff_norm_le]; exact hp
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]

omit hk in
theorem uh_le (w : H4) (i : Fin 4) {m : ℝ × ℤ → ℂ} (h : ∀ p, ‖m p‖ ≤ La k p) (p : ℝ × ℤ) : ‖m p * uh k w i p‖ ≤ ‖w i p‖ := by
  have hL := La_pos k p
  have h1 : La k p * La k p ^ (-(7/4):ℝ) ≤ 1 := by
    nth_rw 1 [← Real.rpow_one (La k p)]; rw [← Real.rpow_add hL]; exact Real.rpow_le_one_of_one_le_of_nonpos (La_one k p) (by norm_num)
  unfold uh
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  calc _ ≤ La k p * La k p ^ (-(7/4):ℝ) * ‖w i p‖ := by gcongr; exact h p
    _ ≤ 1 * ‖w i p‖ := by gcongr
    _ = _ := one_mul _

theorem H2sq_le (w : H4) (i : Fin 4) : H2sq k (fd k w i) ≤ ENNReal.ofReal (12 * Real.pi / k * ‖w‖ ^ 2) := by
  have h2 := uh2 hk w i
  have hs : ∀ a b : ℝ, |a| * |b| ≤ 1 + a ^ 2 + b ^ 2 := fun a b => by nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
  have nx : ∀ p, ‖(zx p : ℂ) * Complex.I‖ = |zx p| := fun p => by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; rfl
  have ny : ∀ p, ‖(zy k p : ℂ) * Complex.I‖ = |zy k p| := fun p => by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; rfl
  have b0 := L2sq_ev hk (uh0 hk w i) (w i) (Eventually.of_forall fun p => by
    have := uh_le (k := k) w i (m := fun _ => 1) (fun p => by rw [norm_one]; exact La_one k p) p; simpa using this)
  have b1 := L2sq_ev hk (uhx hk w i) (w i) (Eventually.of_forall fun p => uh_le w i (m := fun p => (zx p : ℂ) * Complex.I) (fun p => by rw [nx]; exact zx_le p) p)
  have b2 := L2sq_ev hk (uhy hk w i) (w i) (Eventually.of_forall fun p => uh_le w i (m := fun p => (zy k p : ℂ) * Complex.I) (fun p => by rw [ny]; exact zy_le p) p)
  have b3 := L2sq_ev hk h2.1 (w i) (Eventually.of_forall fun p => by
    have := uh_le (k := k) w i (m := fun p => (zx p : ℂ) * Complex.I * ((zx p : ℂ) * Complex.I)) (fun p => by
      rw [norm_mul, nx, La_zz, abs_mul_abs_self]; nlinarith [sq_nonneg (zy k p)]) p
    rwa [mul_assoc] at this)
  have b4 := L2sq_ev hk h2.2.2.1 (w i) (Eventually.of_forall fun p => by
    have := uh_le (k := k) w i (m := fun p => (zx p : ℂ) * Complex.I * ((zy k p : ℂ) * Complex.I)) (fun p => by
      rw [norm_mul, nx, ny, La_zz]; exact hs _ _) p
    rwa [mul_assoc] at this)
  have b5 := L2sq_ev hk h2.2.2.2 (w i) (Eventually.of_forall fun p => by
    have := uh_le (k := k) w i (m := fun p => (zy k p : ℂ) * Complex.I * ((zy k p : ℂ) * Complex.I)) (fun p => by
      rw [norm_mul, ny, La_zz, abs_mul_abs_self]; nlinarith [sq_nonneg (zx p)]) p
    rwa [mul_assoc] at this)
  unfold H2sq
  rw [fd_pXX hk, fd_pXY hk, fd_pYY hk, fd_pX hk, fd_pY hk]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b0 b1) b2) b3) b4) b5).trans ?_
  have h0 : 0 ≤ 2 * Real.pi / k * ‖w i‖ ^ 2 := by have := Real.pi_pos; positivity
  rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by positivity) h0, ← ENNReal.ofReal_add (by positivity) h0, ← ENNReal.ofReal_add (by positivity) h0, ← ENNReal.ofReal_add (by positivity) h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖w i‖ ^ 2 ≤ ‖w‖ ^ 2 := by gcongr; exact norm_le_pi_norm w i
  have h2 : 0 ≤ 2 * Real.pi / k := by have := Real.pi_pos; positivity
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  calc _ = 6 * (2 * Real.pi / k * ‖w i‖ ^ 2) := by ring
    _ ≤ 6 * (2 * Real.pi / k * ‖w‖ ^ 2) := by gcongr
    _ = _ := by ring

theorem L2sq_eq {w : H4} (hw : cH w = w) (i : Fin 4) : L2sq k (fd k w i) = ENNReal.ofReal (2 * Real.pi / k * ‖JJ k w i‖ ^ 2) := by
  obtain ⟨C, hC, b⟩ := La_Bd (k := k) (s := -(7/4)) (by norm_num)
  have e : (JJ k w i : ℝ × ℤ → ℂ) =ᵐ[μZ] uh k w i := mG_ae hC b (w i)
  have h2 : MemLp (uh k w i) 2 μZ := (Lp.memLp (JJ k w i)).ae_eq e
  have h1 := plancherel hk (uh0 hk w i) h2
  have e1 : L2sq k (fd k w i) = ∫⁻ x, ∫⁻ y in Ioc 0 (2 * Real.pi / k), ‖ev k (uh k w i) x y‖ₑ ^ 2 := by
    unfold L2sq
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    rw [← fd_c hw, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  rw [e1, h1, ENNReal.ofReal_mul (by have := Real.pi_pos; positivity), nsq]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [e] with p hp; rw [hp]

theorem L2sq_ge {w : H4} (hw : cH w = w) {c : ℝ} (hc : 0 ≤ c) (h : c ≤ ‖JJ k w‖) :
    ENNReal.ofReal (2 * Real.pi / k * c ^ 2) ≤ L2sq k (fd k w 0) + L2sq k (fd k w 1) + L2sq k (fd k w 2) + L2sq k (fd k w 3) := by
  have h0 : 0 ≤ 2 * Real.pi / k := by have := Real.pi_pos; positivity
  obtain ⟨i, hi⟩ : ∃ i, ‖JJ k w‖ ≤ ‖JJ k w i‖ := by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖JJ k w i‖
    exact ⟨i, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi⟩
  have h1 : ENNReal.ofReal (2 * Real.pi / k * c ^ 2) ≤ L2sq k (fd k w i) := by
    rw [L2sq_eq hk hw]; refine ENNReal.ofReal_le_ofReal ?_; gcongr; exact h.trans hi
  refine h1.trans ?_
  have : L2sq k (fd k w i) ≤ ∑ j, L2sq k (fd k w j) := Finset.single_le_sum (f := fun j => L2sq k (fd k w j)) (fun j _ => zero_le) (Finset.mem_univ i)
  rwa [Fin.sum_univ_four] at this

theorem fd_sub (w w' : H4) (i : Fin 4) : fd k (w - w') i = fun x y => fd k w i x y - fd k w' i x y := by
  funext x y
  have e : uh k (w - w') i =ᵐ[μZ] fun p => (-1:ℂ) * uh k w' i p + uh k w i p := by
    filter_upwards [Lp.coeFn_sub (w i) (w' i)] with p hp
    unfold uh; rw [Pi.sub_apply, hp, Pi.sub_apply]; ring
  unfold fd
  rw [ev_congr e, ev_lin _ (uh0 hk w' i) (uh0 hk w i), Complex.add_re]; simp; ring

end

end Tearing
