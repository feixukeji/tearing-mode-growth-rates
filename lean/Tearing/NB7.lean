import Tearing.NB6

/-! # The MHD equations on the strip as an abstract semilinear parabolic equation -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace Tearing

noncomputable section

/-- states: Fourier transforms of `(u_x, u_y, h_x, h_y)`, multiplied by `Λ^{7/2}` -/
abbrev H4 := Fin 4 → LG

abbrev pr (i : Fin 4) : H4 →L[ℂ] LG := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => LG) i

variable (k : ℝ)

/-- wavenumbers -/
def zx (p : ℝ × ℤ) : ℝ := 2 * Real.pi * p.1
def zy (p : ℝ × ℤ) : ℝ := k * p.2
theorem zx_meas : Measurable zx := by unfold zx; fun_prop
theorem zy_meas : Measurable (zy k) := by
  unfold zy
  have : Measurable fun p : ℝ × ℤ => (p.2 : ℝ) := (measurable_from_top (f := fun n : ℤ => (n:ℝ))).comp measurable_snd
  fun_prop
theorem La_zz (p : ℝ × ℤ) : La k p = 1 + zx p ^ 2 + zy k p ^ 2 := rfl

/-- symbols of the Leray projector -/
def pxx (p : ℝ × ℤ) : ℝ := 1 - zx p ^ 2 / (zx p ^ 2 + zy k p ^ 2)
def pxy (p : ℝ × ℤ) : ℝ := -(zx p * zy k p / (zx p ^ 2 + zy k p ^ 2))
def pyy (p : ℝ × ℤ) : ℝ := 1 - zy k p ^ 2 / (zx p ^ 2 + zy k p ^ 2)

theorem frac_le (a b : ℝ) : |a ^ 2 / (a ^ 2 + b ^ 2)| ≤ 1 ∧ |b ^ 2 / (a ^ 2 + b ^ 2)| ≤ 1 ∧ |a * b / (a ^ 2 + b ^ 2)| ≤ 1 := by
  have h : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_div, abs_of_nonneg h] <;> refine div_le_one_of_le₀ ?_ h
  · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg b]
  · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg a]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

theorem pxx_Bd : Bd (rc (pxx k)) := ⟨2, by norm_num, rc_BM (by unfold pxx; have := zx_meas; have := zy_meas k; fun_prop) fun p => by
  have := (frac_le (zx p) (zy k p)).1; unfold pxx; rw [abs_le] at *; constructor <;> linarith⟩
theorem pyy_Bd : Bd (rc (pyy k)) := ⟨2, by norm_num, rc_BM (by unfold pyy; have := zx_meas; have := zy_meas k; fun_prop) fun p => by
  have := (frac_le (zx p) (zy k p)).2.1; unfold pyy; rw [abs_le] at *; constructor <;> linarith⟩
theorem pxy_Bd : Bd (rc (pxy k)) := ⟨1, by norm_num, rc_BM (by unfold pxy; have := zx_meas; have := zy_meas k; fun_prop) fun p => by
  have := (frac_le (zx p) (zy k p)).2.2; unfold pxy; rwa [abs_neg]⟩

theorem p_id (p : ℝ × ℤ) : pxx k p * pxx k p + pxy k p * pxy k p = pxx k p ∧ pxx k p * pxy k p + pxy k p * pyy k p = pxy k p ∧
    pxy k p * pxy k p + pyy k p * pyy k p = pyy k p := by
  unfold pxx pxy pyy
  rcases eq_or_ne (zx p ^ 2 + zy k p ^ 2) 0 with h | h
  · rw [h]; simp
  · refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- the Leray projector on both pairs of components -/
def P0 : H4 →L[ℂ] H4 := ContinuousLinearMap.pi ![(mG μZ (rc (pxx k))).comp (pr 0) + (mG μZ (rc (pxy k))).comp (pr 1),
  (mG μZ (rc (pxy k))).comp (pr 0) + (mG μZ (rc (pyy k))).comp (pr 1),
  (mG μZ (rc (pxx k))).comp (pr 2) + (mG μZ (rc (pxy k))).comp (pr 3),
  (mG μZ (rc (pxy k))).comp (pr 2) + (mG μZ (rc (pyy k))).comp (pr 3)]

theorem P0_0 (w : H4) : P0 k w 0 = mG μZ (rc (pxx k)) (w 0) + mG μZ (rc (pxy k)) (w 1) := rfl
theorem P0_1 (w : H4) : P0 k w 1 = mG μZ (rc (pxy k)) (w 0) + mG μZ (rc (pyy k)) (w 1) := rfl
theorem P0_2 (w : H4) : P0 k w 2 = mG μZ (rc (pxx k)) (w 2) + mG μZ (rc (pxy k)) (w 3) := rfl
theorem P0_3 (w : H4) : P0 k w 3 = mG μZ (rc (pxy k)) (w 2) + mG μZ (rc (pyy k)) (w 3) := rfl

theorem mG_two {a b c d e : ℝ × ℤ → ℂ} (ha : Bd a) (hb : Bd b) (hc : Bd c) (hd : Bd d) (h : ∀ p, a p * b p + c p * d p = e p) (f : LG) :
    mG μZ a (mG μZ b f) + mG μZ c (mG μZ d f) = mG μZ e f := by
  rw [mG_comp' ha hb, mG_comp' hc hd]
  obtain ⟨C, hC, h1⟩ := ha.mul hb
  obtain ⟨C', hC', h2⟩ := hc.mul hd
  rw [← mG_add hC h1 hC' h2]; exact mG_cong h f

theorem rc_mul (a b : ℝ × ℤ → ℝ) (p : ℝ × ℤ) : rc a p * rc b p = ((a p * b p : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm

theorem P0_P0 (w : H4) : P0 k (P0 k w) = P0 k w := by
  have hx := pxx_Bd k; have hy := pyy_Bd k; have hxy := pxy_Bd k
  have a1 : ∀ f, mG μZ (rc (pxx k)) (mG μZ (rc (pxx k)) f) + mG μZ (rc (pxy k)) (mG μZ (rc (pxy k)) f) = mG μZ (rc (pxx k)) f :=
    mG_two hx hx hxy hxy fun p => by have := (p_id k p).1; simp only [rc]; exact_mod_cast this
  have a2 : ∀ f, mG μZ (rc (pxx k)) (mG μZ (rc (pxy k)) f) + mG μZ (rc (pxy k)) (mG μZ (rc (pyy k)) f) = mG μZ (rc (pxy k)) f :=
    mG_two hx hxy hxy hy fun p => by have := (p_id k p).2.1; simp only [rc]; exact_mod_cast this
  have a3 : ∀ f, mG μZ (rc (pxy k)) (mG μZ (rc (pxx k)) f) + mG μZ (rc (pyy k)) (mG μZ (rc (pxy k)) f) = mG μZ (rc (pxy k)) f := by
    refine mG_two hxy hx hy hxy fun p => ?_
    have := (p_id k p).2.1
    have e : pxy k p * pxx k p + pyy k p * pxy k p = pxy k p := by linear_combination this
    simp only [rc]; exact_mod_cast e
  have a4 : ∀ f, mG μZ (rc (pxy k)) (mG μZ (rc (pxy k)) f) + mG μZ (rc (pyy k)) (mG μZ (rc (pyy k)) f) = mG μZ (rc (pyy k)) f :=
    mG_two hxy hxy hy hy fun p => by have := (p_id k p).2.2; simp only [rc]; exact_mod_cast this
  funext i
  fin_cases i
  · change P0 k (P0 k w) 0 = P0 k w 0
    rw [P0_0 k (P0 k w), P0_0, P0_1, map_add, map_add, add_add_add_comm, a1, a2]
  · change P0 k (P0 k w) 1 = P0 k w 1
    rw [P0_1 k (P0 k w), P0_0, P0_1, map_add, map_add, add_add_add_comm, a3, a4]
  · change P0 k (P0 k w) 2 = P0 k w 2
    rw [P0_2 k (P0 k w), P0_2, P0_3, map_add, map_add, add_add_add_comm, a1, a2]
  · change P0 k (P0 k w) 3 = P0 k w 3
    rw [P0_3 k (P0 k w), P0_2, P0_3, map_add, map_add, add_add_add_comm, a3, a4]

/-- componentwise multipliers -/
def Dg (m : Fin 4 → ℝ × ℤ → ℂ) : H4 →L[ℂ] H4 := ContinuousLinearMap.pi fun i => (mG μZ (m i)).comp (pr i)
theorem Dg_apply (m : Fin 4 → ℝ × ℤ → ℂ) (w : H4) (i : Fin 4) : Dg m w i = mG μZ (m i) (w i) := rfl

theorem Dg_norm {m : Fin 4 → ℝ × ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, BM (m i) C) : ‖Dg m‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun w => ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Dg_apply]
  exact (mG_norm hC (h i) _).trans (by gcongr; exact norm_le_pi_norm w i)

theorem mG_swap {a b : ℝ × ℤ → ℂ} (ha : Bd a) (hb : Bd b) (f : LG) : mG μZ a (mG μZ b f) = mG μZ b (mG μZ a f) := by
  rw [mG_comp' ha hb, mG_comp' hb ha]; exact mG_cong (fun p => mul_comm _ _) f

theorem Dg_P0 {m : Fin 4 → ℝ × ℤ → ℂ} (h : ∀ i, Bd (m i)) (h01 : m 0 = m 1) (h23 : m 2 = m 3) (w : H4) : Dg m (P0 k w) = P0 k (Dg m w) := by
  have hx := pxx_Bd k; have hy := pyy_Bd k; have hxy := pxy_Bd k
  funext i
  fin_cases i
  · change mG μZ (m 0) (P0 k w 0) = P0 k (Dg m w) 0
    rw [P0_0, P0_0, map_add, Dg_apply, Dg_apply, mG_swap (h 0) hx, mG_swap (h 0) hxy, h01]
  · change mG μZ (m 1) (P0 k w 1) = P0 k (Dg m w) 1
    rw [P0_1, P0_1, map_add, Dg_apply, Dg_apply, mG_swap (h 1) hxy, mG_swap (h 1) hy, h01]
  · change mG μZ (m 2) (P0 k w 2) = P0 k (Dg m w) 2
    rw [P0_2, P0_2, map_add, Dg_apply, Dg_apply, mG_swap (h 2) hx, mG_swap (h 2) hxy, h23]
  · change mG μZ (m 3) (P0 k w 3) = P0 k (Dg m w) 3
    rw [P0_3, P0_3, map_add, Dg_apply, Dg_apply, mG_swap (h 3) hxy, mG_swap (h 3) hy, h23]

/-! ### the nonlinearity -/

/-- `H²` representation of a component and of its first derivatives -/
def sg : ℝ × ℤ → ℂ := rc fun p => La k p ^ (-(3/4):ℝ)
def dx (p : ℝ × ℤ) : ℂ := (zx p : ℂ) * Complex.I * (La k p ^ (-(3/4):ℝ) : ℝ)
def dy (p : ℝ × ℤ) : ℂ := (zy k p : ℂ) * Complex.I * (La k p ^ (-(3/4):ℝ) : ℝ)

theorem sg_Bd : Bd (sg k) := La_Bd (by norm_num)

theorem d_aux (p : ℝ × ℤ) (a : ℝ) (ha : a ^ 2 ≤ La k p) : |a| * La k p ^ (-(3/4):ℝ) ≤ 1 := by
  have hL := La_one k p
  have hL0 := La_pos k p
  have h1 : |a| ≤ La k p ^ (1/2:ℝ) := by rw [← Real.sqrt_eq_rpow]; exact Real.abs_le_sqrt ha
  calc _ ≤ La k p ^ (1/2:ℝ) * La k p ^ (-(3/4):ℝ) := by gcongr
    _ = La k p ^ (-(1/4):ℝ) := by rw [← Real.rpow_add hL0]; norm_num
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)

theorem dx_Bd : Bd (dx k) := ⟨1, zero_le_one, by unfold dx; have := zx_meas; have := La_rpow_meas k (-(3/4)); fun_prop, fun p => by
  have hL0 := La_pos k p
  unfold dx
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact d_aux k p _ (by rw [La_zz]; nlinarith [sq_nonneg (zy k p)])⟩
theorem dy_Bd : Bd (dy k) := ⟨1, zero_le_one, by unfold dy; have := zy_meas k; have := La_rpow_meas k (-(3/4)); fun_prop, fun p => by
  have hL0 := La_pos k p
  unfold dy
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact d_aux k p _ (by rw [La_zz]; nlinarith [sq_nonneg (zx p)])⟩

/-- component `i`, its `x`- and `y`-derivative, as elements of the `H²` algebra -/
def cS0 (i : Fin 4) : H4 →L[ℂ] LG := (mG μZ (sg k)).comp (pr i)
def cX (i : Fin 4) : H4 →L[ℂ] LG := (mG μZ (dx k)).comp (pr i)
def cY (i : Fin 4) : H4 →L[ℂ] LG := (mG μZ (dy k)).comp (pr i)
/-- the current `j = ∂_x h_y - ∂_y h_x` -/
def cJ : H4 →L[ℂ] LG := cX k 3 - cY k 2

variable {k} in
/-- product of two linear expressions -/
def pB (hk : 0 < k) (A B : H4 →L[ℂ] LG) : H4 →L[ℂ] H4 →L[ℂ] LG := (cv hk).bilinearComp A B

variable {k} in
theorem pB_apply (hk : 0 < k) (A B : H4 →L[ℂ] LG) (w w' : H4) : pB hk A B w w' = cv hk (A w) (B w') := rfl

/-- the linear part: `(-F' h_y - F j, F' h_x ; F ∂_y u_x, -F' u_x - F ∂_x u_x)` -/
def LL (F F1 F2 F3 : ℝ → ℝ) : H4 →L[ℂ] H4 :=
  ContinuousLinearMap.pi ![-((TH k F1 F2 F3).comp (cS0 k 3)) - (TH k F F1 F2).comp (cJ k), (TH k F1 F2 F3).comp (cS0 k 2),
    (TH k F F1 F2).comp (cY k 0), -((TH k F1 F2 F3).comp (cS0 k 0)) - (TH k F F1 F2).comp (cX k 0)]

variable {k} in
/-- components of the quadratic part `(j × h - u·∇u ; ∇^⊥(u × h))` -/
def Bi (hk : 0 < k) : Fin 4 → H4 →L[ℂ] H4 →L[ℂ] LG :=
  ![-pB hk (cJ k) (cS0 k 3) - pB hk (cS0 k 0) (cX k 0) - pB hk (cS0 k 1) (cY k 0),
    pB hk (cJ k) (cS0 k 2) - pB hk (cS0 k 0) (cX k 1) - pB hk (cS0 k 1) (cY k 1),
    pB hk (cY k 0) (cS0 k 3) + pB hk (cS0 k 0) (cY k 3) - pB hk (cY k 1) (cS0 k 2) - pB hk (cS0 k 1) (cY k 2),
    -pB hk (cX k 0) (cS0 k 3) - pB hk (cS0 k 0) (cX k 3) + pB hk (cX k 1) (cS0 k 2) + pB hk (cS0 k 1) (cX k 2)]

variable {k} in
/-- the quadratic part -/
def BB (hk : 0 < k) : H4 →L[ℂ] H4 →L[ℂ] H4 :=
  (ContinuousLinearMap.compL ℂ H4 LG H4 (ContinuousLinearMap.single ℂ (fun _ : Fin 4 => LG) 0)).comp (Bi hk 0) +
  (ContinuousLinearMap.compL ℂ H4 LG H4 (ContinuousLinearMap.single ℂ (fun _ : Fin 4 => LG) 1)).comp (Bi hk 1) +
  (ContinuousLinearMap.compL ℂ H4 LG H4 (ContinuousLinearMap.single ℂ (fun _ : Fin 4 => LG) 2)).comp (Bi hk 2) +
  (ContinuousLinearMap.compL ℂ H4 LG H4 (ContinuousLinearMap.single ℂ (fun _ : Fin 4 => LG) 3)).comp (Bi hk 3)

variable {k} in
theorem BB_apply (hk : 0 < k) (w w' : H4) (i : Fin 4) : BB hk w w' i = Bi hk i w w' := by
  have h := Finset.univ_sum_single (fun i => Bi hk i w w' : H4)
  rw [Fin.sum_univ_four] at h
  exact congrFun h i

/-! ### the abstract equation -/

/-- diffusivities of the four components -/
def nu (ν η : ℝ) : Fin 4 → ℝ := ![ν, ν, η, η]
theorem nu_pos {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η) (i : Fin 4) : 0 < nu ν η i := by fin_cases i <;> [exact hν; exact hν; exact hη; exact hη]

def Kc (ν : ℝ) : ℝ := (1 + 1 / ν) * Real.exp ν
theorem Kc_pos {ν : ℝ} (hν : 0 < ν) : 0 < Kc ν := by unfold Kc; positivity

variable {k} in
/-- the MHD system about `F(x) e_y` with viscosity `ν` and resistivity `η`, as an abstract parabolic equation -/
def mhd (hk : 0 < k) (F F1 F2 F3 : ℝ → ℝ) {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η) : Par H4 where
  E t := (Dg fun i => rc (he k (nu ν η i) t)).comp (P0 k)
  K t := (Dg fun i => rc (kh k (nu ν η i) t)).comp (P0 k)
  L := LL k F F1 F2 F3
  B := BB hk
  CK := (Kc ν + Kc η) * (‖P0 k‖ + 1)
  CK_pos := by have := Kc_pos hν; have := Kc_pos hη; positivity
  CE := ‖P0 k‖ + 1
  CE_pos := by positivity
  E_le t ht := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 : ‖Dg fun i => rc (he k (nu ν η i) t)‖ ≤ 1 := Dg_norm zero_le_one fun i => he_BM (nu_pos hν hη i).le ht
    calc _ ≤ 1 * ‖P0 k‖ := by gcongr
      _ ≤ _ := by linarith
  E_cont w := by
    refine continuousOn_pi.2 fun i => ?_
    exact he_scont (nu_pos hν hη i).le (P0 k w i)
  K_le t ht := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have k1 := Kc_pos hν; have k2 := Kc_pos hη
    have h1 : ‖Dg fun i => rc (kh k (nu ν η i) t)‖ ≤ (Kc ν + Kc η) * t ^ (-(3/4) : ℝ) := Dg_norm (by positivity) fun i => by
      refine (kh_BM (nu_pos hν hη i) ht).mono ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      change Kc (nu ν η i) ≤ _
      fin_cases i <;> [exact le_add_of_nonneg_right k2.le; exact le_add_of_nonneg_right k2.le; exact le_add_of_nonneg_left k1.le; exact le_add_of_nonneg_left k1.le]
    calc _ ≤ ((Kc ν + Kc η) * t ^ (-(3/4) : ℝ)) * (‖P0 k‖ + 1) := by gcongr; linarith
      _ = _ := by ring
  K_cont w := by
    refine continuousOn_pi.2 fun i => ?_
    exact kh_scont (nu_pos hν hη i) (P0 k w i)

/-! ### conjugation -/

/-- complex conjugation in physical space, on states -/
def cH : H4 →ₗᵢ⋆[ℂ] H4 where
  toFun w i := cG (w i)
  map_add' w w' := by funext i; exact map_add cG _ _
  map_smul' a w := by funext i; exact cG.map_smulₛₗ a (w i)
  norm_map' w := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
    · change ‖cG (w i)‖ ≤ _; rw [cG.norm_map]; exact norm_le_pi_norm w i
    · rw [← cG.norm_map (w i)]; exact norm_le_pi_norm (fun i => cG (w i) : H4) i

theorem cH_apply (w : H4) (i : Fin 4) : cH w i = cG (w i) := rfl
theorem cH_cH (w : H4) : cH (cH w) = w := by funext i; exact cG_cG (w i)

theorem cG_rc {m : ℝ × ℤ → ℝ} (h : Bd (rc m)) (hm : ∀ p, m (-p) = m p) (f : LG) : cG (mG μZ (rc m) f) = mG μZ (rc m) (cG f) := by
  obtain ⟨C, hC, h1⟩ := h
  exact cG_mG hC h1 (fun p => by simp only [rc]; rw [Complex.conj_ofReal, hm]) f

theorem zx_neg (p : ℝ × ℤ) : zx (-p) = -zx p := by unfold zx; simp
theorem zy_neg (p : ℝ × ℤ) : zy k (-p) = -zy k p := by unfold zy; simp

theorem cH_P0 (w : H4) : cH (P0 k w) = P0 k (cH w) := by
  have hx := cG_rc (pxx_Bd k) (fun p => by unfold pxx; rw [zx_neg, zy_neg]; ring)
  have hy := cG_rc (pyy_Bd k) (fun p => by unfold pyy; rw [zx_neg, zy_neg]; ring)
  have hxy := cG_rc (pxy_Bd k) (fun p => by unfold pxy; rw [zx_neg, zy_neg]; ring)
  funext i
  fin_cases i
  · change cG (P0 k w 0) = P0 k (cH w) 0
    rw [P0_0, P0_0, map_add, hx, hxy]; rfl
  · change cG (P0 k w 1) = P0 k (cH w) 1
    rw [P0_1, P0_1, map_add, hxy, hy]; rfl
  · change cG (P0 k w 2) = P0 k (cH w) 2
    rw [P0_2, P0_2, map_add, hx, hxy]; rfl
  · change cG (P0 k w 3) = P0 k (cH w) 3
    rw [P0_3, P0_3, map_add, hxy, hy]; rfl

theorem cH_Dg {m : Fin 4 → ℝ × ℤ → ℝ} (h : ∀ i, Bd (rc (m i))) (hm : ∀ i p, m i (-p) = m i p) (w : H4) : cH (Dg (fun i => rc (m i)) w) = Dg (fun i => rc (m i)) (cH w) := by
  funext i; exact cG_rc (h i) (hm i) (w i)

theorem cG_dx (f : LG) : cG (mG μZ (dx k) f) = mG μZ (dx k) (cG f) := by
  obtain ⟨C, hC, h1⟩ := dx_Bd k
  refine cG_mG hC h1 (fun p => ?_) f
  unfold dx; rw [zx_neg, La_neg, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
theorem cG_dy (f : LG) : cG (mG μZ (dy k) f) = mG μZ (dy k) (cG f) := by
  obtain ⟨C, hC, h1⟩ := dy_Bd k
  refine cG_mG hC h1 (fun p => ?_) f
  unfold dy; rw [zy_neg, La_neg, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

theorem cG_S (i : Fin 4) (w : H4) : cG (cS0 k i w) = cS0 k i (cH w) := cG_rc (sg_Bd k) (fun p => by rw [La_neg]) (w i)
theorem cG_X (i : Fin 4) (w : H4) : cG (cX k i w) = cX k i (cH w) := cG_dx k (w i)
theorem cG_Y (i : Fin 4) (w : H4) : cG (cY k i w) = cY k i (cH w) := cG_dy k (w i)
theorem cG_J (w : H4) : cG (cJ k w) = cJ k (cH w) := by
  change cG (cX k 3 w - cY k 2 w) = cX k 3 (cH w) - cY k 2 (cH w)
  rw [map_sub, cG_X, cG_Y]

variable {k}

theorem cH_L (hk : 0 < k) {F F1 F2 F3 : ℝ → ℝ} (h1 : C2b F F1 F2) (h2 : C2b F1 F2 F3) (w : H4) : cH (LL k F F1 F2 F3 w) = LL k F F1 F2 F3 (cH w) := by
  funext i
  fin_cases i
  · change cG (-(TH k F1 F2 F3 (cS0 k 3 w)) - TH k F F1 F2 (cJ k w)) = -(TH k F1 F2 F3 (cS0 k 3 (cH w))) - TH k F F1 F2 (cJ k (cH w))
    rw [map_sub, map_neg, cG_TH hk h1, cG_TH hk h2, cG_S, cG_J]
  · change cG (TH k F1 F2 F3 (cS0 k 2 w)) = TH k F1 F2 F3 (cS0 k 2 (cH w))
    rw [cG_TH hk h2, cG_S]
  · change cG (TH k F F1 F2 (cY k 0 w)) = TH k F F1 F2 (cY k 0 (cH w))
    rw [cG_TH hk h1, cG_Y]
  · change cG (-(TH k F1 F2 F3 (cS0 k 0 w)) - TH k F F1 F2 (cX k 0 w)) = -(TH k F1 F2 F3 (cS0 k 0 (cH w))) - TH k F F1 F2 (cX k 0 (cH w))
    rw [map_sub, map_neg, cG_TH hk h1, cG_TH hk h2, cG_S, cG_X]

theorem Bi_0 (hk : 0 < k) (w w' : H4) : Bi hk 0 w w' = -cv hk (cJ k w) (cS0 k 3 w') - cv hk (cS0 k 0 w) (cX k 0 w') - cv hk (cS0 k 1 w) (cY k 0 w') := rfl
theorem Bi_1 (hk : 0 < k) (w w' : H4) : Bi hk 1 w w' = cv hk (cJ k w) (cS0 k 2 w') - cv hk (cS0 k 0 w) (cX k 1 w') - cv hk (cS0 k 1 w) (cY k 1 w') := rfl
theorem Bi_2 (hk : 0 < k) (w w' : H4) : Bi hk 2 w w' = cv hk (cY k 0 w) (cS0 k 3 w') + cv hk (cS0 k 0 w) (cY k 3 w') - cv hk (cY k 1 w) (cS0 k 2 w') - cv hk (cS0 k 1 w) (cY k 2 w') := rfl
theorem Bi_3 (hk : 0 < k) (w w' : H4) : Bi hk 3 w w' = -cv hk (cX k 0 w) (cS0 k 3 w') - cv hk (cS0 k 0 w) (cX k 3 w') + cv hk (cX k 1 w) (cS0 k 2 w') + cv hk (cS0 k 1 w) (cX k 2 w') := rfl

theorem cH_B (hk : 0 < k) (w w' : H4) : cH (BB hk w w') = BB hk (cH w) (cH w') := by
  funext i
  rw [cH_apply, BB_apply, BB_apply]
  fin_cases i
  · change cG (Bi hk 0 w w') = Bi hk 0 (cH w) (cH w')
    simp only [Bi_0, map_sub, map_neg, cG_cv, cG_S, cG_X, cG_Y, cG_J]
  · change cG (Bi hk 1 w w') = Bi hk 1 (cH w) (cH w')
    simp only [Bi_1, map_sub, map_neg, cG_cv, cG_S, cG_X, cG_Y, cG_J]
  · change cG (Bi hk 2 w w') = Bi hk 2 (cH w) (cH w')
    simp only [Bi_2, map_sub, map_add, map_neg, cG_cv, cG_S, cG_X, cG_Y, cG_J]
  · change cG (Bi hk 3 w w') = Bi hk 3 (cH w) (cH w')
    simp only [Bi_3, map_sub, map_add, map_neg, cG_cv, cG_S, cG_X, cG_Y, cG_J]

end

end Tearing
