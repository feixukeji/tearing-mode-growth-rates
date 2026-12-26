import Tearing.E7c

/-! # Proposition 3.7 for a profile with `V = F⁴ χ` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- continuous and bounded on `(0,∞)` -/
structure Cb (m : ℝ → ℝ) : Prop where
  ct : Continuous m
  bd : ∃ K, ∀ x > 0, |m x| ≤ K

namespace Cb
theorem bdd {m : ℝ → ℝ} (h : Cb m) : BddM m := .of_continuous h.ct h.bd
theorem mul {m n : ℝ → ℝ} (h : Cb m) (h' : Cb n) : Cb (fun x => m x * n x) := by
  obtain ⟨K, hK⟩ := h.bd; obtain ⟨L, hL⟩ := h'.bd
  refine ⟨h.ct.mul h'.ct, |K| * |L|, fun x hx => ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hK x hx).trans (le_abs_self _)) ((hL x hx).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
theorem add {m n : ℝ → ℝ} (h : Cb m) (h' : Cb n) : Cb (fun x => m x + n x) := by
  obtain ⟨K, hK⟩ := h.bd; obtain ⟨L, hL⟩ := h'.bd
  exact ⟨h.ct.add h'.ct, K + L, fun x hx => (abs_add_le _ _).trans (add_le_add (hK x hx) (hL x hx))⟩
theorem const (a : ℝ) : Cb (fun _ => a) := ⟨continuous_const, |a|, fun _ _ => le_rfl⟩
theorem pow {m : ℝ → ℝ} (h : Cb m) : ∀ n : ℕ, Cb (fun x => m x ^ n)
  | 0 => by simpa using const 1
  | n + 1 => by simpa [pow_succ] using (pow h n).mul h
theorem congr {m n : ℝ → ℝ} (h : Cb m) (e : ∀ x, n x = m x) : Cb n := by rwa [show n = m from funext e]
end Cb

/-- `V = F⁴ χ` with `χ ∈ C²`, bounded with its derivatives -/
structure Chi (P : Prof c C) (χ χ1 χ2 : ℝ → ℝ) : Prop where
  c0 : Cb χ
  c1 : Cb χ1
  c2 : Cb χ2
  d0 : ∀ x > 0, HasDerivAt χ (χ1 x) x
  d1 : ∀ x > 0, HasDerivAt χ1 (χ2 x) x
  hV : ∀ x, 0 ≤ x → P.V x = P.F x ^ 4 * χ x

theorem cbF (P : Prof c C) : Cb P.F := ⟨P.F_cont, P.bddF.bdd⟩
theorem cbF1 (P : Prof c C) : Cb P.F1 := ⟨P.F1_cont, P.bddF1.bdd⟩
theorem cbV (P : Prof c C) : Cb P.V := ⟨P.V_cont, P.bddV.bdd⟩

section
variable (P : Prof c C) (χ χ1 χ2 : ℝ → ℝ)
def ph0 (x : ℝ) : ℝ := P.F x ^ 3 * χ x
def ps1 (x : ℝ) : ℝ := 3 * P.F x * P.F1 x * χ x + P.F x ^ 2 * χ1 x
def ps2 (x : ℝ) : ℝ := 6 * P.F1 x ^ 2 * χ x - 3 * P.F x ^ 2 * P.V x * χ x + 6 * P.F x * P.F1 x * χ1 x + P.F x ^ 2 * χ2 x
def ph1 (x : ℝ) : ℝ := P.F x * ps1 P χ χ1 x
def ph7 (x : ℝ) : ℝ := P.F x * ps2 P χ χ1 χ2 x
/-- `N_* = ∫ (Ve/F) L(e/F) dx`, `L = k² - ∂²` -/
def Nst (k : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), P.V x * P.er k x / P.F x *
  (k ^ 2 * (P.er k x / P.F x) - deriv (deriv (fun y => P.er k y / P.F y)) x)
end

section
variable {P : Prof c C} {χ χ1 χ2 : ℝ → ℝ} (X : Chi P χ χ1 χ2)
include X

theorem Chi.cph0 : Cb (ph0 P χ) := ((cbF P).pow 3).mul X.c0
theorem Chi.cps1 : Cb (ps1 P χ χ1) :=
  ((((Cb.const 3).mul (cbF P)).mul (cbF1 P)).mul X.c0).add (((cbF P).pow 2).mul X.c1)
theorem Chi.cps2 : Cb (ps2 P χ χ1 χ2) :=
  ((((((Cb.const 6).mul ((cbF1 P).pow 2)).mul X.c0).add ((((Cb.const (-3)).mul ((cbF P).pow 2)).mul (cbV P)).mul X.c0)).add
    ((((Cb.const 6).mul (cbF P)).mul (cbF1 P)).mul X.c1)).add (((cbF P).pow 2).mul X.c2)).congr fun x => by unfold ps2; ring
theorem Chi.cph1 : Cb (ph1 P χ χ1) := (cbF P).mul X.cps1
theorem Chi.cph2 : Cb (ph7 P χ χ1 χ2) := (cbF P).mul X.cps2

theorem Chi.dph0 {x : ℝ} (hx : 0 < x) : HasDerivAt (ph0 P χ) (ph1 P χ χ1 x) x := by
  have h1 := ((P.hF x hx).fun_pow 3).mul (X.d0 x hx)
  refine h1.congr_deriv ?_
  unfold ph1 ps1; push_cast; ring
theorem Chi.dps1 {x : ℝ} (hx : 0 < x) : HasDerivAt (ps1 P χ χ1)
    (3 * (P.F1 x ^ 2 * χ x - P.V x * P.F x ^ 2 * χ x + P.F x * P.F1 x * χ1 x) + (2 * P.F x * P.F1 x * χ1 x + P.F x ^ 2 * χ2 x)) x := by
  have h1 := ((((P.hF x hx).const_mul 3).mul (P.hF1 x hx)).mul (X.d0 x hx)).add (((P.hF x hx).fun_pow 2).mul (X.d1 x hx))
  refine h1.congr_deriv ?_
  push_cast; simp only [Pi.mul_apply]; ring
theorem Chi.dph1 {x : ℝ} (hx : 0 < x) : HasDerivAt (ph1 P χ χ1) (ph7 P χ χ1 χ2 x) x := by
  have h1 := (P.hF x hx).mul (X.dps1 hx)
  refine h1.congr_deriv ?_
  unfold ph7 ps2 ps1; ring

theorem Chi.Ca : C1b (ph0 P χ) (ph1 P χ χ1) := ⟨X.cph0.bdd, X.cph1.bdd, X.cph0.ct, X.cph1.ct, fun _ hx => X.dph0 hx⟩
theorem Chi.Cb1 : C1b (ph1 P χ χ1) (ph7 P χ χ1 χ2) := ⟨X.cph1.bdd, X.cph2.bdd, X.cph1.ct, X.cph2.ct, fun _ hx => X.dph1 hx⟩

/-- `V ∈ C¹` -/
theorem Chi.CV : C1b P.V (fun x => 4 * P.F x ^ 3 * P.F1 x * χ x + P.F x ^ 4 * χ1 x) := by
  have hc : Cb (fun x => 4 * P.F x ^ 3 * P.F1 x * χ x + P.F x ^ 4 * χ1 x) :=
    ((((Cb.const 4).mul ((cbF P).pow 3)).mul (cbF1 P)).mul X.c0).add (((cbF P).pow 4).mul X.c1)
  refine ⟨P.bddV, hc.bdd, P.V_cont, hc.ct, fun x hx => ?_⟩
  have h1 := ((P.hF x hx).fun_pow 4).mul (X.d0 x hx)
  have h2 : HasDerivAt P.V (((4:ℕ) : ℝ) * P.F x ^ (4 - 1) * P.F1 x * χ x + P.F x ^ 4 * χ1 x) x := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy using X.hV y hy.le
  refine h2.congr_deriv ?_; push_cast; ring

/-- weight of `j` on `e` -/
theorem Chi.cj : Cb (fun x => P.F x ^ 6 * χ x ^ 2) := ((cbF P).pow 6).mul (X.c0.pow 2)

theorem Chi.exists_j {k : ℝ} (hk : 0 < k) : ∃ j : L2, Pk P k j = mulL P.V (H1.toL2 (P.e k)) ∧
    ⟪H1.toL2 (P.e k), j⟫ = ((∫ x in Ioi (0:ℝ), P.er k x * (-(ps2 P χ χ1 χ2 x * P.er k x) - 2 * (ps1 P χ χ1 x * P.er1 k x) + P.F x ^ 6 * χ x ^ 2 * P.er k x) : ℝ) : ℂ) := by
  have hO := P.outer hk
  set e := P.e k with he
  set e1 := P.e1 k with he1
  set j : L2 := -(mulL (ps2 P χ χ1 χ2) (H1.toL2 e)) - (2:ℂ) • mulL (ps1 P χ χ1) (H1.toL2 e1) + mulL (fun x => P.F x ^ 6 * χ x ^ 2) (H1.toL2 e) with hj
  have jae : (j : ℝ → ℂ) =ᵐ[μp] fun x => ((-(ps2 P χ χ1 χ2 x * P.er k x) - 2 * (ps1 P χ χ1 x * P.er1 k x) + P.F x ^ 6 * χ x ^ 2 * P.er k x : ℝ) : ℂ) := by
    rw [hj]
    filter_upwards [Lp.coeFn_add (-(mulL (ps2 P χ χ1 χ2) (H1.toL2 e)) - (2:ℂ) • mulL (ps1 P χ χ1) (H1.toL2 e1)) (mulL (fun x => P.F x ^ 6 * χ x ^ 2) (H1.toL2 e)),
      Lp.coeFn_sub (-(mulL (ps2 P χ χ1 χ2) (H1.toL2 e))) ((2:ℂ) • mulL (ps1 P χ χ1) (H1.toL2 e1)),
      Lp.coeFn_neg (mulL (ps2 P χ χ1 χ2) (H1.toL2 e)), Lp.coeFn_smul (2:ℂ) (mulL (ps1 P χ χ1) (H1.toL2 e1)),
      mulL_ae X.cps2.bdd (H1.toL2 e), mulL_ae X.cps1.bdd (H1.toL2 e1), mulL_ae X.cj.bdd (H1.toL2 e), H1.ae_eq e, H1.ae_eq e1, ae_μp_pos] with x a1 a2 a3 a4 a5 a6 a7 a8 a9 hx
    rw [a1, Pi.add_apply, a2, Pi.sub_apply, a3, Pi.neg_apply, a4, Pi.smul_apply, a5, a6, a7, a8, a9, he, he1, P.f_e hk hx.le, P.f_e1 hk hx.le]
    push_cast; rw [smul_eq_mul]
  refine ⟨j, ?_, ?_⟩
  · set u : H10 := ⟨mulH X.Ca e, by rw [mem_H10, mulH_f _ _ le_rfl]; simp [ph0, P.F0]⟩ with hu
    set u1 : H1 := mulH X.Cb1 e + mulH X.Ca e1 with hu1
    have d1 : H1.d (u : H1) = H1.toL2 u1 := by
      rw [hu, hu1]; simp only
      rw [mulH_dL2, map_add, mulH_toL2, mulH_toL2, hO.h1]
    have d2 : H1.d u1 = (k:ℂ) ^ 2 • H1.toL2 (u : H1) - mulL P.F j := by
      apply Lp.ext
      rw [hu, hu1]; simp only
      rw [map_add, mulH_dL2, mulH_dL2, hO.h2, mulH_toL2, ← hO.h1]
      filter_upwards [Lp.coeFn_add (mulL (ph7 P χ χ1 χ2) (H1.toL2 e) + mulL (ph1 P χ χ1) (H1.toL2 e1)) (mulL (ph1 P χ χ1) (H1.toL2 e1) + mulL (ph0 P χ) ((k:ℂ) ^ 2 • H1.toL2 e - mulL P.V (H1.toL2 e))),
        Lp.coeFn_add (mulL (ph7 P χ χ1 χ2) (H1.toL2 e)) (mulL (ph1 P χ χ1) (H1.toL2 e1)),
        Lp.coeFn_add (mulL (ph1 P χ χ1) (H1.toL2 e1)) (mulL (ph0 P χ) ((k:ℂ) ^ 2 • H1.toL2 e - mulL P.V (H1.toL2 e))),
        mulL_ae X.cph2.bdd (H1.toL2 e), mulL_ae X.cph1.bdd (H1.toL2 e1), mulL_ae X.cph0.bdd ((k:ℂ) ^ 2 • H1.toL2 e - mulL P.V (H1.toL2 e)),
        Lp.coeFn_sub ((k:ℂ) ^ 2 • H1.toL2 e) (mulL P.V (H1.toL2 e)), Lp.coeFn_smul ((k:ℂ) ^ 2) (H1.toL2 e), mulL_ae P.bddV (H1.toL2 e),
        Lp.coeFn_sub ((k:ℂ) ^ 2 • mulL (ph0 P χ) (H1.toL2 e)) (mulL P.F j), Lp.coeFn_smul ((k:ℂ) ^ 2) (mulL (ph0 P χ) (H1.toL2 e)), mulL_ae X.cph0.bdd (H1.toL2 e),
        mulL_ae P.bddF j, jae, H1.ae_eq e, H1.ae_eq e1, ae_μp_pos] with x b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 hx
      rw [b1, Pi.add_apply, b2, Pi.add_apply, b3, Pi.add_apply, b4, b5, b6, b7, Pi.sub_apply, b8, Pi.smul_apply, b9, b10, Pi.sub_apply, b11, Pi.smul_apply, b12, b13, b14, b15, b16,
        he, he1, P.f_e hk hx.le, P.f_e1 hk hx.le, X.hV x hx.le]
      simp only [smul_eq_mul]
      unfold ph7 ph1 ph0; push_cast; ring
    have hL : u = LDinv k (mulL P.F j) := by
      refine LDinv_unique hk fun v => ?_
      have h1 := H1.ibp_inner u1 (v : H1)
      rw [show H1.f (v:H1) 0 = 0 from v.2, map_zero, zero_mul, neg_zero, ← d1, d2, inner_sub_right, inner_smul_right] at h1
      unfold ipk; linear_combination h1
    unfold Pk
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hL, FH_apply, hu]
    simp only
    rw [mulH_toL2]
    refine mulL_mulL P.bddF X.cph0.bdd P.bddV (fun x hx => ?_) _
    rw [X.hV x hx.le]; unfold ph0; ring
  · rw [L2.inner_eq, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [jae, H1.ae_eq e, ae_μp_pos] with x a1 a2 hx
    rw [a1, a2, he, P.f_e hk hx.le, Complex.conj_ofReal]; push_cast; ring

theorem Chi.Nst_eq {k : ℝ} (hk : 0 < k) :
    (∀ x > 0, P.V x * P.er k x / P.F x * (k ^ 2 * (P.er k x / P.F x) - deriv (deriv (fun y => P.er k y / P.F y)) x) =
      2 * χ x * P.F1 x * P.er k x * (P.er1 k x * P.F x - P.er k x * P.F1 x)) := by
  intro x hx
  have d1 : ∀ y > 0, HasDerivAt (fun y => P.er k y / P.F y) ((P.er1 k y * P.F y - P.er k y * P.F1 y) / P.F y ^ 2) y := fun y hy =>
    (P.er_deriv hk hy).div (P.hF y hy) (P.F_pos hy).ne'
  have hF := (P.F_pos hx).ne'
  have d2 : HasDerivAt (fun y => (P.er1 k y * P.F y - P.er k y * P.F1 y) / P.F y ^ 2)
      (k ^ 2 * (P.er k x / P.F x) - 2 * P.F1 x * (P.er1 k x * P.F x - P.er k x * P.F1 x) / P.F x ^ 3) x := by
    have h1 := (((P.er1_deriv hk hx).mul (P.hF x hx)).sub ((P.er_deriv hk hx).mul (P.hF1 x hx))).div ((P.hF x hx).fun_pow 2) (pow_ne_zero 2 hF)
    refine h1.congr_deriv ?_
    push_cast; simp only [Pi.sub_apply, Pi.mul_apply]; field_simp; ring
  have e : deriv (fun y => P.er k y / P.F y) =ᶠ[𝓝 x] fun y => (P.er1 k y * P.F y - P.er k y * P.F1 y) / P.F y ^ 2 := by
    filter_upwards [lt_mem_nhds hx] with y hy using (d1 y hy).deriv
  rw [e.deriv_eq, d2.deriv, X.hV x hx.le]; field_simp; ring

theorem er_cb (P : Prof c C) {k : ℝ} (hk : 0 < k) : Cb (P.er k) := by
  obtain ⟨M, -, h⟩ := P.er_bdd hk
  exact ⟨P.er_cont k, M, fun x hx => h x (le_of_lt hx)⟩

end

theorem er1_cb (P : Prof c C) (k : ℝ) : Cb (P.er1 k) :=
  ⟨P.er1_cont k, ‖P.e1 k‖, fun x _ => (Complex.abs_re_le_norm _).trans (H1.f_norm_le _ x)⟩

/-- `e'F - eF' < 0` -/
theorem wr_neg (P : Prof c C) {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) : P.er1 k x * P.F x - P.er k x * P.F1 x < 0 := by
  set g := fun y => P.er1 k y * P.F y - P.er k y * P.F1 y with hg
  have hd : ∀ y > 0, HasDerivAt g (k ^ 2 * P.er k y * P.F y) y := fun y hy => by
    refine (((P.er1_deriv hk hy).mul (P.hF y hy)).sub ((P.er_deriv hk hy).mul (P.hF1 y hy))).congr_deriv ?_
    ring
  have hcont : Continuous g := ((P.er1_cont k).mul P.F_cont).sub ((P.er_cont k).mul P.F1_cont)
  have hmono : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn
    rw [interior_Ici]; intro y hy
    rw [(hd y hy).deriv]
    have := P.er_pos hk (le_of_lt hy); have := P.F_pos hy; positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun y => P.er1 k y * P.F y) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun y => |P.er1 k y| * C) ?_ (by simpa using (P.er1_tendsto k).abs.mul_const C)
      filter_upwards [eventually_ge_atTop 0] with y hy
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (P.F_nonneg hy)]; gcongr; exact P.F_le y hy
    have h2 : Tendsto (fun y => P.er k y * P.F1 y) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun y => |P.er k y| * C) ?_ (by simpa using (P.er_tendsto k).abs.mul_const C)
      filter_upwards [eventually_ge_atTop 0] with y hy
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]; gcongr; exact P.F1_le hy
    simpa using h1.sub h2
  have h1 : g x < g (x + 1) := hmono hx.le (by simp; linarith) (by linarith)
  have h2 : g (x + 1) ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact hmono.monotoneOn (by simp; linarith) (by simp; linarith) hy)
  exact h1.trans_le h2

theorem e_mul_int (P : Prof c C) {k : ℝ} (hk : 0 < k) {m : ℝ → ℝ} (hm : Cb m) {f g : H1} : 
    IntegrableOn (fun x => m x * ((H1.f f x).re * (H1.f g x).re)) (Ioi 0) := by
  have h1 : ∀ u : H1, MemLp (fun x => (H1.f u x).re) 2 μp := fun u => (H1.f_memLp u).re
  have h2 : Integrable (fun x => (H1.f f x).re * (H1.f g x).re) μp := (h1 f).integrable_mul (h1 g)
  obtain ⟨K, hK⟩ := hm.bd
  exact h2.bdd_mul (c := K) hm.ct.aestronglyMeasurable (ae_μp fun x hx => hK x hx)

section
variable {P : Prof c C} {χ χ1 χ2 : ℝ → ℝ} (X : Chi P χ χ1 χ2)
include X

/-- `∫ j e = N_*` -/
theorem Chi.j_eq {k : ℝ} (hk : 0 < k) :
    (∫ x in Ioi (0:ℝ), P.er k x * (-(ps2 P χ χ1 χ2 x * P.er k x) - 2 * (ps1 P χ χ1 x * P.er1 k x) + P.F x ^ 6 * χ x ^ 2 * P.er k x)) = Nst P k ∧
    IntegrableOn (fun x => 2 * χ x * P.F1 x * P.er k x * (P.er1 k x * P.F x - P.er k x * P.F1 x)) (Ioi 0) := by
  have i1 : IntegrableOn (fun x => 2 * χ x * P.F1 x * P.er k x * (P.er1 k x * P.F x - P.er k x * P.F1 x)) (Ioi 0) := by
    have a1 := e_mul_int P hk ((((Cb.const 2).mul X.c0).mul (cbF1 P)).mul (cbF P)) (f := P.e k) (g := P.e1 k)
    have a2 := e_mul_int P hk ((((Cb.const 2).mul X.c0).mul (cbF1 P)).mul (cbF1 P)) (f := P.e k) (g := P.e k)
    refine (a1.sub a2).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; unfold Prof.er Prof.er1; ring
  have i2 : IntegrableOn (fun x => P.er k x * (-(ps2 P χ χ1 χ2 x * P.er k x) - 2 * (ps1 P χ χ1 x * P.er1 k x) + P.F x ^ 6 * χ x ^ 2 * P.er k x)) (Ioi 0) := by
    have a1 := e_mul_int P hk ((Cb.const (-1)).mul X.cps2) (f := P.e k) (g := P.e k)
    have a2 := e_mul_int P hk ((Cb.const (-2)).mul X.cps1) (f := P.e k) (g := P.e1 k)
    have a3 := e_mul_int P hk X.cj (f := P.e k) (g := P.e k)
    refine ((a1.add a2).add a3).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; unfold Prof.er Prof.er1; ring
  refine ⟨?_, i1⟩
  have hN : Nst P k = ∫ x in Ioi (0:ℝ), 2 * χ x * P.F1 x * P.er k x * (P.er1 k x * P.F x - P.er k x * P.F1 x) :=
    setIntegral_congr_fun measurableSet_Ioi (X.Nst_eq hk)
  rw [hN, ← sub_eq_zero, ← integral_sub i2 i1]
  have cW : Cb (fun x => ps1 P χ χ1 x + P.F x * P.F1 x * χ x) := X.cps1.add (((cbF P).mul (cbF1 P)).mul X.c0)
  set W := fun x => -(P.er k x ^ 2 * (ps1 P χ χ1 x + P.F x * P.F1 x * χ x)) with hW
  have hWc : Continuous W := (((P.er_cont k).pow 2).mul cW.ct).neg
  have hW0 : W 0 = 0 := by simp [hW, ps1, P.F0]
  have hWl : Tendsto W atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := cW.bd
    have h1 : Tendsto (fun y => P.er k y ^ 2 * |K|) atTop (𝓝 0) := by simpa using ((P.er_tendsto k).pow 2).mul_const |K|
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [hW, norm_neg, norm_mul, norm_pow, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hK y hy).trans (le_abs_self _)) (sq_nonneg _)
  have e0 := integral_Ioi_of_hasDerivAt_of_tendsto (f := W) (m := 0) hWc.continuousWithinAt (fun x hx => ?_) (i2.sub i1) hWl
  · rw [hW0, sub_zero] at e0; exact e0
  have h1 := ((((P.er_deriv hk hx).fun_pow 2)).mul ((X.dps1 hx).add (((P.hF x hx).mul (P.hF1 x hx)).mul (X.d0 x hx)))).neg
  refine h1.congr_deriv ?_
  push_cast; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; unfold ps2 ps1; simp only [X.hV x (le_of_lt hx)]; ring

/-- `N_* < 0` -/
theorem Chi.Nst_neg (hP : P.Mono) {k : ℝ} (hk : 0 < k) (hD : 0 ≤ P.D k) : Nst P k < 0 := by
  have hN : Nst P k = ∫ x in Ioi (0:ℝ), 2 * χ x * P.F1 x * P.er k x * (P.er1 k x * P.F x - P.er k x * P.F1 x) :=
    setIntegral_congr_fun measurableSet_Ioi (X.Nst_eq hk)
  have i1 := (X.j_eq hk).2
  set f := fun x => 2 * χ x * P.F1 x * P.er k x * (P.er1 k x * P.F x - P.er k x * P.F1 x) with hf
  have hχ : ∀ x > 0, 0 ≤ χ x := fun x hx => by
    have h1 := hP.V_nonneg x hx.le
    rw [X.hV x hx.le] at h1
    exact nonneg_of_mul_nonneg_right h1 (pow_pos (P.F_pos hx) 4)
  have hle : ∀ x > 0, f x ≤ 0 := fun x hx => by
    have := wr_neg P hk hx
    exact mul_nonpos_of_nonneg_of_nonpos (by have := hχ x hx; have := (hP.F1_pos x hx.le).le; have := (P.er_pos hk hx.le).le; positivity) this.le
  have hex : ∃ x > 0, 0 < χ x := by
    by_contra hcon
    push Not at hcon
    have hV0 : ∀ x > 0, P.V x = 0 := fun x hx => by rw [X.hV x hx.le, le_antisymm (hcon x hx) (hχ x hx), mul_zero]
    have hV00 : P.V 0 = 0 := by rw [X.hV 0 le_rfl, P.F0]; simp
    have := P.D_neg hk (M := 0) (fun x hx => by rcases hx.eq_or_lt with h | h; · rw [← h, hV00]
                                                · rw [hV0 x h]) (by positivity)
    linarith
  obtain ⟨x0, hx0, hχ0⟩ := hex
  have hfc : Continuous f := ((((continuous_const.mul X.c0.ct).mul P.F1_cont).mul (P.er_cont k))).mul (((P.er1_cont k).mul P.F_cont).sub ((P.er_cont k).mul P.F1_cont))
  have hf0 : f x0 < 0 := by
    have := wr_neg P hk hx0
    exact mul_neg_of_pos_of_neg (by have := hP.F1_pos x0 hx0.le; have := P.er_pos hk hx0.le; positivity) this
  rw [hN]
  have h2 : 0 < ∫ x in Ioi (0:ℝ), -f x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (f := fun x => -f x) (ae_μp fun x hx => by simpa using hle x hx) i1.neg).2 ?_
    have hopen : IsOpen ({x | f x < 0} ∩ Ioi 0) := (isOpen_lt hfc continuous_const).inter isOpen_Ioi
    refine (hopen.measure_pos volume ⟨x0, hf0, hx0⟩).trans_le (measure_mono ?_)
    rintro x ⟨a, b⟩
    exact ⟨by rw [Function.mem_support]; exact neg_ne_zero.2 (ne_of_lt a), b⟩
  rw [integral_neg] at h2; linarith

/-- **Proposition 3.7** for `V = F⁴χ` -/
theorem Chi.prop37 (hP : P.Mono) {k : ℝ} (hk : 0 < k) (hD : P.D k = 0) : Nst P k < 0 ∧ ∀ ε > 0,
    ∃ η0 > 0, ∀ η : ℝ, 0 < η → η ≤ η0 → (∃ γ : ℝ, 0 < γ ∧ |γ - (-Nst P k * √(k * P.b) / (k ^ 2 * C0)) ^ 4 * η ^ 7| ≤ ε * η ^ 7 ∧
      (γ:ℂ) ∉ (Gc P.F P.V k η).resolventSet ∧ IsSimpleEig (GcG P.F P.V k η) γ) ∧
      ∀ᶠ k' in 𝓝 k, ∃ γ : ℝ, 0 < γ ∧ (γ:ℂ) ∉ (Gc P.F P.V k' η).resolventSet := by
  have hneg := X.Nst_neg hP hk hD.ge
  refine ⟨hneg, fun ε hε => ?_⟩
  obtain ⟨j, hj, hj2⟩ := X.exists_j hk
  rw [(X.j_eq hk).1] at hj2
  exact eta7 P X.CV hk hD hj (N := -Nst P k) (by linarith) (by rw [hj2]; push_cast; ring) hε

end

end

end Tearing
