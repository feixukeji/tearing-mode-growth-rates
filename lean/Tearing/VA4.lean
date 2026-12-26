import Tearing.VA3

/-! # The residual of the varying-flux trial pair -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} {P : Prof c C} {Ko Ki l0 l1 k δ l σ κ : ℝ} {m : ℝ → ℝ}

/-- coefficient of `ψ_W` in the residual -/
def rs1 (P : Prof c C) (k δ l σ : ℝ) (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  (m x - σ) * (δ * Ec x * wi l (x / δ)) - 2 * hi' l (x / δ) * Ec1 x - δ * gi l (x / δ) * Ec2 x +
    (k ^ 2 - P.V x) * (δ * gi l (x / δ) * Ec x)
/-- coefficient of `ζ` in the residual -/
def rs2 (P : Prof c C) (δ l σ κ : ℝ) (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(P.F x * (m x - σ) * (δ * Ec x * wi l (x / δ))) + l / δ * (P.b * x - P.F x) * Ec x * wi l (x / δ) -
    κ * (Ec1 x * V1 l (x / δ) / (δ * P.b))

theorem inner_fn {u v : L2} {f g : ℝ → ℂ} (hu : u =ᵐ[μp] f) (hv : v =ᵐ[μp] g) :
    ⟪u, v⟫ = ∫ x in Ioi (0:ℝ), conj (f x) * g x := by
  rw [L2.inner_eq]; apply integral_congr_ae
  filter_upwards [hu, hv] with x a b; rw [a, b]; ring

theorem int_fn {u v : L2} {f g : ℝ → ℂ} (hu : u =ᵐ[μp] f) (hv : v =ᵐ[μp] g) :
    IntegrableOn (fun x => conj (f x) * g x) (Ioi 0) := by
  have h := L2.integrable_inner (𝕜 := ℂ) u v
  refine h.congr ?_
  filter_upwards [hu, hv] with x a b; rw [a, b, RCLike.inner_apply, mul_comm]

theorem int_four {a b d e : ℝ → ℂ} (K : ℂ) (ha : IntegrableOn a (Ioi 0)) (hb : IntegrableOn b (Ioi 0))
    (hd : IntegrableOn d (Ioi 0)) (he : IntegrableOn e (Ioi 0)) :
    ∫ x in Ioi (0:ℝ), (-a x + K * b x - d x + e x) = -(∫ x in Ioi (0:ℝ), a x) + K * (∫ x in Ioi (0:ℝ), b x) -
      (∫ x in Ioi (0:ℝ), d x) + ∫ x in Ioi (0:ℝ), e x := by
  have h1 : IntegrableOn (fun x => -a x + K * b x) (Ioi 0) := ha.neg.add (hb.const_mul K)
  have h2 : IntegrableOn (fun x => -a x + K * b x - d x) (Ioi 0) := h1.sub hd
  have h3 : ∫ x in Ioi (0:ℝ), (-a x + K * b x) = -(∫ x in Ioi (0:ℝ), a x) + K * (∫ x in Ioi (0:ℝ), b x) :=
    (integral_add (f := fun x => -a x) ha.neg (hb.const_mul K)).trans (by rw [integral_const_mul, integral_neg])
  rw [integral_add h2 he, integral_sub h1 hd, h3]

theorem res_identity (h : TP P Ko Ki l0 l1 k δ l) (hσ : σ = l / δ ^ 2) (hκ : κ = (l * P.b * δ) ^ 2) (hm : BddM m) (W : HH) :
    ⟪W, Em P k m κ (UA h)⟫ = (∫ x in Ioi (0:ℝ), conj (H1.f (HH.p1 W) x) * rs1 P k δ l σ m x) +
      (∫ x in Ioi (0:ℝ), conj (H1.f (HH.x W) x) * rs2 P δ l σ κ m x) +
      κ * (⟪H1.d (HH.x W), H1.d (ZA h.toTQ) - H1.toL2 (QB h.toTQ) + H1.d (YA h.toTQ)⟫ + k ^ 2 * ⟪H1.toL2 (HH.x W), H1.toL2 (ZA h.toTQ + YA h.toTQ)⟫) := by
  have hl := h.l_pos; have hδ := h.hδ; have hb := P.b_pos; have hD := h.hO.D_pos
  -- representatives
  have r1 := H1.ae_eq (HH.p1 W)
  have r2 := H1.ae_eq (HH.x W)
  have r3 : (H1.toL2 (GA h.toTQ) : ℝ → ℂ) =ᵐ[μp] fun x => (gA δ l x : ℂ) := by
    filter_upwards [H1.ae_eq (GA h.toTQ), ae_μp_pos] with x a hx; rw [a, GA, H1.ofR_f (le_of_lt hx)]
  have r4 : (H1.d (GA h.toTQ) : ℝ → ℂ) =ᵐ[μp] fun x => (gA1 δ l x : ℂ) := H1.ofR_d
  have r5 : (H1.toL2 (GB h.toTQ) : ℝ → ℂ) =ᵐ[μp] fun x => (gA1 δ l x : ℂ) := by
    filter_upwards [H1.ae_eq (GB h.toTQ), ae_μp_pos] with x a hx; rw [a, GB, H1.ofR_f (le_of_lt hx)]
  have r6 : (H1.d (GB h.toTQ) : ℝ → ℂ) =ᵐ[μp] fun x => (gA2 δ l x : ℂ) := H1.ofR_d
  have r7 : (H1.d (QB h.toTQ) : ℝ → ℂ) =ᵐ[μp] fun x => (qA' P δ l x : ℂ) := H1.ofR_d
  have r8 : (mulL P.V (H1.toL2 (GA h.toTQ)) : ℝ → ℂ) =ᵐ[μp] fun x => (P.V x : ℂ) * (gA δ l x : ℂ) := by
    filter_upwards [mulL_ae P.bddV (H1.toL2 (GA h.toTQ)), r3] with x a b; rw [a, b]
  have r9 : (mulL m (wL P (UA h)) : ℝ → ℂ) =ᵐ[μp] fun x => (m x : ℂ) * ((δ * Ec x * wi l (x / δ) : ℝ) : ℂ) := by
    filter_upwards [mulL_ae hm (wL P (UA h)), wUA h] with x a b; rw [a, b]
  have eGB : H1.d (GA h.toTQ) = H1.toL2 (GB h.toTQ) := Lp.ext (r4.trans r5.symm)
  -- the flux part
  have p1 := H1.ibp_inner (GB h.toTQ) (HH.p1 W)
  have p2 := H1.ibp_inner (QB h.toTQ) (HH.x W)
  have hζ0 : H1.f (HH.x W) 0 = 0 := HH.x_mem W
  have hGB0 : H1.f (GB h.toTQ) 0 = -1 := by
    rw [GB, H1.ofR_f le_rfl]; unfold gA1; rw [zero_div, hi'_zero, Ec_zero, Ec1_zero]; simp
  rw [hGB0] at p1
  rw [hζ0, map_zero, zero_mul, neg_zero] at p2
  have q1 : Qs P k (psA h) (HH.p1 W) = -⟪H1.toL2 (HH.p1 W), H1.d (GB h.toTQ)⟫ + k ^ 2 * ⟪H1.toL2 (HH.p1 W), H1.toL2 (GA h.toTQ)⟫ -
      ⟪H1.toL2 (HH.p1 W), mulL P.V (H1.toL2 (GA h.toTQ))⟫ := by
    rw [psA, Qs_add_left, Qs_smul_left, Qs_e P h.hk]
    have hDc : (P.D k : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have e1 : ((1 / P.D k : ℝ) : ℂ) * (-(P.D k : ℂ) * conj (H1.f (HH.p1 W) 0)) = -conj (H1.f (HH.p1 W) 0) := by
      push_cast; field_simp
    rw [e1]
    unfold Qs ipk
    rw [eGB]
    linear_combination p1
  -- the displacement part
  have q2 : ipk k (xsA h : H1) (HH.x W) = -⟪H1.toL2 (HH.x W), H1.d (QB h.toTQ)⟫ +
      (⟪H1.d (HH.x W), H1.d (ZA h.toTQ) - H1.toL2 (QB h.toTQ) + H1.d (YA h.toTQ)⟫ + k ^ 2 * ⟪H1.toL2 (HH.x W), H1.toL2 (ZA h.toTQ + YA h.toTQ)⟫) := by
    change ipk k (ZA h.toTQ + YA h.toTQ) (HH.x W) = _
    unfold ipk
    rw [map_add H1.d, inner_add_right, inner_add_right, inner_sub_right]
    linear_combination p2
  rw [inner_Em, UA, HH.p1_mk, HH.x_mk, q1, q2]
  have w1 : ⟪wL P W, mulL m (wL P (HH.mk (psA h) (xsA h)))⟫ = ∫ x in Ioi (0:ℝ), conj (H1.f (HH.p1 W) x - P.F x * H1.f (HH.x W) x) *
      ((m x : ℂ) * ((δ * Ec x * wi l (x / δ) : ℝ) : ℂ)) := inner_fn (wL_ae P W) r9
  have hFm : BddM fun x => P.F x := P.bddF
  -- split `w_W`
  have r10 : (mulL P.F (mulL m (wL P (UA h))) : ℝ → ℂ) =ᵐ[μp] fun x => (P.F x : ℂ) * ((m x : ℂ) * ((δ * Ec x * wi l (x / δ) : ℝ) : ℂ)) := by
    filter_upwards [mulL_ae P.bddF (mulL m (wL P (UA h))), r9] with x a b; rw [a, b]
  have w2 : ⟪wL P W, mulL m (wL P (HH.mk (psA h) (xsA h)))⟫ = ⟪H1.toL2 (HH.p1 W), mulL m (wL P (UA h))⟫ -
      ⟪H1.toL2 (HH.x W), mulL P.F (mulL m (wL P (UA h)))⟫ := by
    rw [wL_apply P W, wv, inner_sub_left, ← mulL_symm P.bddF]; rfl
  rw [w2, inner_fn r1 r6, inner_fn r1 r3, inner_fn r1 r8, inner_fn r1 r9, inner_fn r2 r10, inner_fn r2 r7]
  have i6 := int_fn r1 r6; have i3 := int_fn r1 r3; have i8 := int_fn r1 r8; have i9 := int_fn r1 r9
  have i10 := int_fn r2 r10; have i7 := int_fn r2 r7
  have hlc : l ≠ 0 := hl.ne'
  have E1 : (∫ x in Ioi (0:ℝ), conj (H1.f (HH.p1 W) x) * rs1 P k δ l σ m x) =
      -(∫ x in Ioi (0:ℝ), conj (H1.f (HH.p1 W) x) * (gA2 δ l x : ℂ)) + k ^ 2 * (∫ x in Ioi (0:ℝ), conj (H1.f (HH.p1 W) x) * (gA δ l x : ℂ)) -
      (∫ x in Ioi (0:ℝ), conj (H1.f (HH.p1 W) x) * ((P.V x : ℂ) * (gA δ l x : ℂ))) +
      ∫ x in Ioi (0:ℝ), conj (H1.f (HH.p1 W) x) * ((m x : ℂ) * ((δ * Ec x * wi l (x / δ) : ℝ) : ℂ)) := by
    refine Eq.trans ?_ (int_four (((k:ℂ)) ^ 2) i6 i3 i8 i9)
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only
    have : rs1 P k δ l σ m x = -gA2 δ l x + k ^ 2 * gA δ l x - P.V x * gA δ l x + m x * (δ * Ec x * wi l (x / δ)) := by
      unfold rs1 gA2 gA; rw [hσ]; field_simp; ring
    rw [this]; push_cast; ring
  have E2 : (∫ x in Ioi (0:ℝ), conj (H1.f (HH.x W) x) * rs2 P δ l σ κ m x) =
      -(∫ x in Ioi (0:ℝ), conj (H1.f (HH.x W) x) * ((P.F x : ℂ) * ((m x : ℂ) * ((δ * Ec x * wi l (x / δ) : ℝ) : ℂ)))) -
      κ * ∫ x in Ioi (0:ℝ), conj (H1.f (HH.x W) x) * (qA' P δ l x : ℂ) := by
    rw [← integral_const_mul, ← integral_neg]
    refine Eq.trans ?_ (integral_sub i10.neg (i7.const_mul _))
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [Pi.neg_apply]
    have : rs2 P δ l σ κ m x = -(P.F x * (m x * (δ * Ec x * wi l (x / δ)))) - κ * qA' P δ l x := by
      unfold rs2 qA'; rw [hσ, hκ]; field_simp; ring
    rw [this]; push_cast; ring
  rw [E1, E2]; ring

end

end Tearing
