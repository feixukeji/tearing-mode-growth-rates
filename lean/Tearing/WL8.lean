import Tearing.WL7
import Tearing.VA7

/-! # Whole line: the trial pair near the fastest wavenumber -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} {P : Prof c C} {Ko Ki l0 l1 k δ l σ κ α : ℝ} {m : ℝ → ℝ}

/-- `x/F(x)` with cut-off: the displacement with flux `x E(x)` -/
def rR (P : Prof c C) (x : ℝ) : ℝ := P.rho x * Ec x / P.b
def rR1 (P : Prof c C) (x : ℝ) : ℝ := (P.rho' x * Ec x + P.rho x * Ec1 x) / P.b
def Rk (c C : ℝ) : ℝ := 48 * (1 + Kr c C) / c

theorem rR_bd (P : Prof c C) {x : ℝ} (hx : 0 < x) : |rR P x| ≤ Rk c C * Real.exp (-(1 / 2 * x)) ∧ |rR1 P x| ≤ Rk c C * Real.exp (-(1 / 2 * x)) := by
  have hc := P.c_pos; have hC := P.C_pos
  have hKr0 : 0 < Kr c C := by unfold Kr; positivity
  set R := 1 + Kr c C with hR
  have hR1 : 1 ≤ R := by linarith
  have hb := P.b_pos; have hcb := P.b_ge
  obtain ⟨e1, e2, -⟩ := Ec_bds hx.le
  have r1 := rho_le P hx.le
  obtain ⟨r2, r2'⟩ := P.rho'_le x hx.le
  have ep := Real.exp_pos (-(1 / 2 * x))
  have n1 := abs_nonneg (Ec x); have n2 := abs_nonneg (Ec1 x)
  have m1 : |P.rho x * Ec x| ≤ 16 * R * Real.exp (-(1 / 2 * x)) := by
    rw [abs_mul]
    calc _ ≤ (R * (1 + x)) * |Ec x| := by gcongr
      _ = R * ((1 + x) * |Ec x|) := by ring
      _ ≤ R * (16 * Real.exp (-(1 / 2 * x))) := by gcongr
      _ = _ := by ring
  have m2 : |P.rho' x * Ec x + P.rho x * Ec1 x| ≤ 32 * R * Real.exp (-(1 / 2 * x)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have q1 : |P.rho' x| * |Ec x| ≤ R * ((1 + x) * |Ec x|) := by
      calc _ ≤ R * |Ec x| := by gcongr; linarith
        _ ≤ _ := by gcongr; nlinarith
    have q2 : |P.rho x| * |Ec1 x| ≤ R * ((1 + x) * |Ec1 x|) := by
      calc _ ≤ (R * (1 + x)) * |Ec1 x| := by gcongr
        _ = _ := by ring
    have q3 := mul_le_mul_of_nonneg_left e1 (zero_le_one.trans hR1)
    have q4 := mul_le_mul_of_nonneg_left e2 (zero_le_one.trans hR1)
    linarith
  have key : ∀ v : ℝ, |v| ≤ 48 * R * Real.exp (-(1 / 2 * x)) → |v / P.b| ≤ Rk c C * Real.exp (-(1 / 2 * x)) := fun v hv => by
    rw [abs_div, abs_of_pos hb]
    calc _ ≤ (48 * R * Real.exp (-(1 / 2 * x))) / c := by gcongr
      _ = _ := by unfold Rk; ring
  have hp : 0 < R * Real.exp (-(1 / 2 * x)) := by positivity
  exact ⟨key _ (m1.trans (by nlinarith)), key _ (m2.trans (by nlinarith))⟩

theorem Rk_pos (P : Prof c C) : 0 < Rk c C := by
  have hc := P.c_pos; have hC := P.C_pos; unfold Rk Kr; positivity

theorem rR_cont (P : Prof c C) : Continuous (rR P) := (P.rho_cont.mul Ec_cont).div_const _
theorem rR1_cont (P : Prof c C) : Continuous (rR1 P) := ((P.rho'_cont.mul Ec_cont).add (P.rho_cont.mul Ec1_cont)).div_const _
theorem rR_deriv (P : Prof c C) {x : ℝ} (hx : 0 < x) : HasDerivAt (rR P) (rR1 P x) x :=
  ((P.rho_deriv hx).fun_mul (Ec_deriv x)).div_const _
theorem rR_zero (P : Prof c C) : rR P 0 = 1 / P.b := by unfold rR Prof.rho; simp [Ec_zero]

def RB (P : Prof c C) : H1 := H1.ofR (rR P) (rR1 P) (rR_cont P).continuousOn (fun _ hx => rR_deriv P hx)
  (memLp_exp1 (rR_cont P) (Rk_pos P).le fun _ hx => (rR_bd P hx).1).1 (memLp_exp1 (rR1_cont P) (Rk_pos P).le fun _ hx => (rR_bd P hx).2).1

theorem RB_norm (P : Prof c C) : ‖H1.toL2 (RB P)‖ ≤ 2 * Rk c C ∧ ‖H1.d (RB P)‖ ≤ 2 * Rk c C := by
  refine ⟨(memLp_exp1 (rR_cont P) (Rk_pos P).le fun _ hx => (rR_bd P hx).1).2 _ ?_, (memLp_exp1 (rR1_cont P) (Rk_pos P).le fun _ hx => (rR_bd P hx).2).2 _ H1.ofR_d⟩
  filter_upwards [H1.ae_eq (RB P), ae_μp_pos] with x a hx; rw [a, RB, H1.ofR_f (le_of_lt hx)]

/-- trial flux of one side: `α e/D + δ g(x/δ) E` -/
def psS (h : TQ P Ko Ki l0 l1 k δ l) (α : ℝ) : H1 := ((α / P.D k : ℝ) : ℂ) • P.e k + GA h
/-- trial displacement of one side -/
def xsS (h : TQ P Ko Ki l0 l1 k δ l) (α : ℝ) : H1 := ZA h + (α:ℂ) • YA h + ((α - 1 : ℝ) : ℂ) • RB P
def US (h : TQ P Ko Ki l0 l1 k δ l) (α : ℝ) : HS := HS.mk (psS h α) (xsS h α)

theorem psS_f (h : TQ P Ko Ki l0 l1 k δ l) {x : ℝ} (hx : 0 ≤ x) : H1.f (psS h α) x = ((α / P.D k * P.er k x + gA δ l x : ℝ) : ℂ) := by
  rw [psS, H1.f_add, H1.f_smul, GA, H1.ofR_f hx, P.f_e h.hk hx]; push_cast; rfl
theorem xsS_f (h : TQ P Ko Ki l0 l1 k δ l) {x : ℝ} (hx : 0 ≤ x) : H1.f (xsS h α) x = ((zA P δ l x + α * y1 P k x + (α - 1) * rR P x : ℝ) : ℂ) := by
  rw [xsS, H1.f_add, H1.f_add, H1.f_smul, H1.f_smul, ZA, YA, RB, H1.ofR_f hx, H1.ofR_f hx, H1.ofR_f hx]; push_cast; rfl

theorem psS_zero (h : TQ P Ko Ki l0 l1 k δ l) : H1.f (psS h α) 0 = ((α / P.D k + δ * gi l 0 : ℝ) : ℂ) := by
  rw [psS_f h le_rfl, P.er_zero h.hk]; unfold gA; rw [zero_div, Ec_zero]; simp
theorem xsS_zero (h : TQ P Ko Ki l0 l1 k δ l) : H1.f (xsS h α) 0 = (((α - 1) / P.b : ℝ) : ℂ) := by
  rw [xsS_f h le_rfl, rR_zero]
  have e1 : zA P δ l 0 = 0 := by unfold zA; rw [zero_div, Vi_zero]; simp
  have e2 : y1 P k 0 = 0 := by unfold y1; rw [P.F0, div_zero]
  rw [e1, e2]; congr 1; ring

/-- `w = δ E(x) w_λ(x/δ)` exactly -/
theorem wUS (h : TQ P Ko Ki l0 l1 k δ l) (hH : Hd l = α / (P.D k * δ)) : ∀ᵐ x ∂μp, wS P (US h α) x = ((δ * Ec x * wi l (x / δ) : ℝ) : ℂ) := by
  have a0 : ∀ᵐ x ∂μp, wS P (US h α) x = H1.f (psS h α) x - P.F x * H1.f (xsS h α) x := by
    filter_upwards [Lp.coeFn_sub (H1.toL2 (psS h α)) (mulL P.F (H1.toL2 (xsS h α))), H1.ae_eq (psS h α), H1.ae_eq (xsS h α), mulL_ae P.bddF (H1.toL2 (xsS h α))] with x a1 a2 a3 a4
    have : wS P (US h α) x = (H1.toL2 (psS h α) - mulL P.F (H1.toL2 (xsS h α)) : L2) x := rfl
    rw [this, a1, Pi.sub_apply, a2, a4, a3]
  filter_upwards [a0, ae_μp_pos] with x a hx
  have hx0 : 0 ≤ x := le_of_lt hx
  have hδ := h.hδ.ne'; have hD := h.hO.D_pos.ne'
  have hF := (P.F_pos hx).ne'
  have hb := P.b_pos.ne'
  rw [a, psS_f h hx0, xsS_f h hx0, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  have r1 := P.F_rho hx0
  have e1 : P.F x * (zA P δ l x + α * y1 P k x + (α - 1) * rR P x) = x * Ec x * Vi l (x / δ) + α * nO P k x + (α - 1) * (x * Ec x) := by
    have t1 : P.F x * y1 P k x = nO P k x := by unfold y1; field_simp
    have t2 : P.F x * rR P x = x * Ec x := by
      unfold rR
      calc _ = (P.F x * P.rho x) * Ec x / P.b := by ring
        _ = _ := by rw [r1]; field_simp
    have t3 : P.F x * zA P δ l x = x * Ec x * Vi l (x / δ) := by
      unfold zA
      calc _ = (P.F x * P.rho x) * Ec x * Vi l (x / δ) / P.b := by ring
        _ = _ := by rw [r1]; field_simp
    linear_combination t3 + α * t1 + (α - 1) * t2
  rw [e1]
  have e2 : gi l (x / δ) = wi l (x / δ) + x / δ * Vi l (x / δ) - x / δ - α / (P.D k * δ) := by rw [← hH]; rfl
  unfold gA nO
  rw [e2]; field_simp; ring

/-- the remainder form in the displacement -/
def Tz (h : TQ P Ko Ki l0 l1 k δ l) (α : ℝ) (ζ : H1) : ℂ :=
  ⟪H1.d ζ, H1.d (ZA h) - H1.toL2 (QB h) + (α:ℂ) • H1.d (YA h) + ((α - 1 : ℝ) : ℂ) • H1.d (RB P)⟫ + (k:ℂ) ^ 2 * ⟪H1.toL2 ζ, H1.toL2 (xsS h α)⟫

/-- one side of the residual identity; the boundary terms cancel between the sides -/
theorem res_side (h : TQ P Ko Ki l0 l1 k δ l) (hH : Hd l = α / (P.D k * δ)) (hσ : σ = l / δ ^ 2) (hκ : κ = (l * P.b * δ) ^ 2) (hm : BddM m) (W : HS) :
    ⟪W, EmS P k m κ (US h α)⟫ = (1 - α : ℝ) * conj (H1.f (HS.p W) 0) - (κ * (V1 l 0 / (δ * P.b)) : ℝ) * conj (H1.f (HS.x W) 0) +
      (∫ x in Ioi (0:ℝ), conj (H1.f (HS.p W) x) * rs1 P k δ l σ m x) +
      (∫ x in Ioi (0:ℝ), conj (H1.f (HS.x W) x) * rs2 P δ l σ κ m x) + κ * Tz h α (HS.x W) := by
  have hl := h.l_pos; have hδ := h.hδ; have hb := P.b_pos; have hD := h.hO.D_pos
  have r1 := H1.ae_eq (HS.p W)
  have r2 := H1.ae_eq (HS.x W)
  have r3 : (H1.toL2 (GA h) : ℝ → ℂ) =ᵐ[μp] fun x => (gA δ l x : ℂ) := by
    filter_upwards [H1.ae_eq (GA h), ae_μp_pos] with x a hx; rw [a, GA, H1.ofR_f (le_of_lt hx)]
  have r4 : (H1.d (GA h) : ℝ → ℂ) =ᵐ[μp] fun x => (gA1 δ l x : ℂ) := H1.ofR_d
  have r5 : (H1.toL2 (GB h) : ℝ → ℂ) =ᵐ[μp] fun x => (gA1 δ l x : ℂ) := by
    filter_upwards [H1.ae_eq (GB h), ae_μp_pos] with x a hx; rw [a, GB, H1.ofR_f (le_of_lt hx)]
  have r6 : (H1.d (GB h) : ℝ → ℂ) =ᵐ[μp] fun x => (gA2 δ l x : ℂ) := H1.ofR_d
  have r7 : (H1.d (QB h) : ℝ → ℂ) =ᵐ[μp] fun x => (qA' P δ l x : ℂ) := H1.ofR_d
  have r8 : (mulL P.V (H1.toL2 (GA h)) : ℝ → ℂ) =ᵐ[μp] fun x => (P.V x : ℂ) * (gA δ l x : ℂ) := by
    filter_upwards [mulL_ae P.bddV (H1.toL2 (GA h)), r3] with x a b; rw [a, b]
  have r9 : (mulL m (wS P (US h α)) : ℝ → ℂ) =ᵐ[μp] fun x => (m x : ℂ) * ((δ * Ec x * wi l (x / δ) : ℝ) : ℂ) := by
    filter_upwards [mulL_ae hm (wS P (US h α)), wUS h hH] with x a b; rw [a, b]
  have eGB : H1.d (GA h) = H1.toL2 (GB h) := Lp.ext (r4.trans r5.symm)
  have p1 := H1.ibp_inner (GB h) (HS.p W)
  have p2 := H1.ibp_inner (QB h) (HS.x W)
  have hGB0 : H1.f (GB h) 0 = -1 := by
    rw [GB, H1.ofR_f le_rfl]; unfold gA1; rw [zero_div, hi'_zero, Ec_zero, Ec1_zero]; simp
  have hQB0 : H1.f (QB h) 0 = ((V1 l 0 / (δ * P.b) : ℝ) : ℂ) := by
    rw [QB, H1.ofR_f le_rfl]; unfold qA; rw [zero_div, Ec_zero, one_mul]
  rw [hGB0] at p1
  rw [hQB0] at p2
  have q1 : Qs P k (psS h α) (HS.p W) = (1 - α : ℝ) * conj (H1.f (HS.p W) 0) - ⟪H1.toL2 (HS.p W), H1.d (GB h)⟫ + k ^ 2 * ⟪H1.toL2 (HS.p W), H1.toL2 (GA h)⟫ -
      ⟪H1.toL2 (HS.p W), mulL P.V (H1.toL2 (GA h))⟫ := by
    rw [psS, Qs_add_left, Qs_smul_left, Qs_e P h.hk]
    have hDc : (P.D k : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have e1 : ((α / P.D k : ℝ) : ℂ) * (-(P.D k : ℂ) * conj (H1.f (HS.p W) 0)) = -α * conj (H1.f (HS.p W) 0) := by
      push_cast; field_simp
    rw [e1]
    unfold Qs ipk
    rw [eGB]
    push_cast
    linear_combination p1
  have q2 : ipk k (xsS h α) (HS.x W) = -((V1 l 0 / (δ * P.b) : ℝ) : ℂ) * conj (H1.f (HS.x W) 0) - ⟪H1.toL2 (HS.x W), H1.d (QB h)⟫ + Tz h α (HS.x W) := by
    unfold ipk Tz
    have ed : H1.d (xsS h α) = H1.d (ZA h) + (α:ℂ) • H1.d (YA h) + ((α - 1 : ℝ) : ℂ) • H1.d (RB P) := by
      rw [xsS, map_add, map_add, map_smul, map_smul]
    rw [ed]
    simp only [inner_add_right, inner_sub_right]
    linear_combination p2
  have eU1 : HS.p (US h α) = psS h α := rfl
  have eU2 : HS.x (US h α) = xsS h α := rfl
  rw [inner_EmS, eU1, eU2, q1, q2]
  have r10 : (mulL P.F (mulL m (wS P (US h α))) : ℝ → ℂ) =ᵐ[μp] fun x => (P.F x : ℂ) * ((m x : ℂ) * ((δ * Ec x * wi l (x / δ) : ℝ) : ℂ)) := by
    filter_upwards [mulL_ae P.bddF (mulL m (wS P (US h α))), r9] with x a b; rw [a, b]
  have w2 : ⟪wS P W, mulL m (wS P (US h α))⟫ = ⟪H1.toL2 (HS.p W), mulL m (wS P (US h α))⟫ -
      ⟪H1.toL2 (HS.x W), mulL P.F (mulL m (wS P (US h α)))⟫ := by
    rw [wS_apply P W, wv, inner_sub_left, ← mulL_symm P.bddF]
  rw [w2, inner_fn r1 r6, inner_fn r1 r3, inner_fn r1 r8, inner_fn r1 r9, inner_fn r2 r10, inner_fn r2 r7]
  have i6 := int_fn r1 r6; have i3 := int_fn r1 r3; have i8 := int_fn r1 r8; have i9 := int_fn r1 r9
  have i10 := int_fn r2 r10; have i7 := int_fn r2 r7
  have hlc : l ≠ 0 := hl.ne'
  have E1 : (∫ x in Ioi (0:ℝ), conj (H1.f (HS.p W) x) * rs1 P k δ l σ m x) =
      -(∫ x in Ioi (0:ℝ), conj (H1.f (HS.p W) x) * (gA2 δ l x : ℂ)) + k ^ 2 * (∫ x in Ioi (0:ℝ), conj (H1.f (HS.p W) x) * (gA δ l x : ℂ)) -
      (∫ x in Ioi (0:ℝ), conj (H1.f (HS.p W) x) * ((P.V x : ℂ) * (gA δ l x : ℂ))) +
      ∫ x in Ioi (0:ℝ), conj (H1.f (HS.p W) x) * ((m x : ℂ) * ((δ * Ec x * wi l (x / δ) : ℝ) : ℂ)) := by
    refine Eq.trans ?_ (int_four (((k:ℂ)) ^ 2) i6 i3 i8 i9)
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only
    have : rs1 P k δ l σ m x = -gA2 δ l x + k ^ 2 * gA δ l x - P.V x * gA δ l x + m x * (δ * Ec x * wi l (x / δ)) := by
      unfold rs1 gA2 gA; rw [hσ]; field_simp; ring
    rw [this]; push_cast; ring
  have E2 : (∫ x in Ioi (0:ℝ), conj (H1.f (HS.x W) x) * rs2 P δ l σ κ m x) =
      -(∫ x in Ioi (0:ℝ), conj (H1.f (HS.x W) x) * ((P.F x : ℂ) * ((m x : ℂ) * ((δ * Ec x * wi l (x / δ) : ℝ) : ℂ)))) -
      κ * ∫ x in Ioi (0:ℝ), conj (H1.f (HS.x W) x) * (qA' P δ l x : ℂ) := by
    rw [← integral_const_mul, ← integral_neg]
    refine Eq.trans ?_ (integral_sub i10.neg (i7.const_mul _))
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [Pi.neg_apply]
    have : rs2 P δ l σ κ m x = -(P.F x * (m x * (δ * Ec x * wi l (x / δ)))) - κ * qA' P δ l x := by
      unfold rs2 qA'; rw [hσ, hκ]; field_simp; ring
    rw [this]; push_cast; ring
  rw [E1, E2]; push_cast; ring

/-- the interior part of the residual on one side -/
def Rz (h : TQ P Ko Ki l0 l1 k δ l) (α σ κ : ℝ) (m : ℝ → ℝ) (W : HS) : ℂ :=
  (∫ x in Ioi (0:ℝ), conj (H1.f (HS.p W) x) * rs1 P k δ l σ m x) +
      (∫ x in Ioi (0:ℝ), conj (H1.f (HS.x W) x) * rs2 P δ l σ κ m x) + κ * Tz h α (HS.x W)

variable {P1 P2 : Prof c C} {α1 α2 : ℝ} {m1 m2 : ℝ → ℝ}

/-- the trial pair on the line -/
theorem exUL (h1 : TQ P1 Ko Ki l0 l1 k δ l) (h2 : TQ P2 Ko Ki l0 l1 k δ l) (hb : P1.b = P2.b) (hα : α1 + α2 = 2)
    (hD : α1 / P1.D k = α2 / P2.D k) : ∃ U : HR, HR.P U = US h1 α1 ∧ HR.M U = US h2 α2 := by
  refine HR.glue _ _ ?_ ?_
  · change H1.f (psS h1 α1) 0 = H1.f (psS h2 α2) 0
    rw [psS_zero, psS_zero, hD]
  · change H1.f (xsS h1 α1) 0 = -H1.f (xsS h2 α2) 0
    rw [xsS_zero, xsS_zero, hb, ← Complex.ofReal_neg]; congr 1
    rw [← neg_div]; congr 1; linarith

theorem res_line (h1 : TQ P1 Ko Ki l0 l1 k δ l) (h2 : TQ P2 Ko Ki l0 l1 k δ l) (hb : P1.b = P2.b) (hα : α1 + α2 = 2)
    (hH1 : Hd l = α1 / (P1.D k * δ)) (hH2 : Hd l = α2 / (P2.D k * δ)) (hσ : σ = l / δ ^ 2) (hκ : κ = (l * P1.b * δ) ^ 2)
    (hm1 : BddM m1) (hm2 : BddM m2) {U : HR} (e1 : HR.P U = US h1 α1) (e2 : HR.M U = US h2 α2) (W : HR) :
    ⟪W, EmL P1 P2 k m1 m2 κ U⟫ = Rz h1 α1 σ κ m1 (HR.P W) + Rz h2 α2 σ κ m2 (HR.M W) := by
  rw [inner_EmL, e1, e2, res_side h1 hH1 hσ hκ hm1, res_side h2 hH2 hσ (by rw [← hb]; exact hκ) hm2, HR.tr_p W, HR.tr_x W, map_neg, hb]
  unfold Rz
  have : α2 = 2 - α1 := by linarith
  rw [this]; push_cast; ring

end

end Tearing
