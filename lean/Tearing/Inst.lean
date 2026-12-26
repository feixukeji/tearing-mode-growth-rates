import Tearing.Main

/-! # Tearing modes satisfy the hypothesis of Theorem F

An eigenvector of the viscous operator `G^c_ν` (Theorem E) with `Re z > 0`, extended by its parity to the whole line, is a mode of the MHD system
linearized about `(0, F e_y)`. So Theorem F applies for every fixed `k` with `Δ'(k) > 0` and `ν = η` small (the remark after Theorem F). -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- even extension -/
def Ev (u : H1) (x : ℝ) : ℂ := H1.f u |x|
/-- odd extension -/
def Od (u : H1) (x : ℝ) : ℂ := if 0 < x then H1.f u x else if x < 0 then -H1.f u (-x) else 0

theorem Ev_pos (u : H1) {x : ℝ} (hx : 0 ≤ x) : Ev u x = H1.f u x := by unfold Ev; rw [abs_of_nonneg hx]
theorem Ev_neg (u : H1) (x : ℝ) : Ev u (-x) = Ev u x := by unfold Ev; rw [abs_neg]
theorem Od_pos (u : H1) {x : ℝ} (hx : 0 < x) : Od u x = H1.f u x := by unfold Od; rw [if_pos hx]
theorem Od_zero (u : H1) : Od u 0 = 0 := by unfold Od; simp
theorem Od_neg (u : H1) (x : ℝ) : Od u (-x) = -Od u x := by
  unfold Od
  rcases lt_trichotomy x 0 with h | h | h
  · rw [if_pos (by linarith), if_neg (by linarith), if_pos h, neg_neg]
  · subst h; simp
  · rw [if_neg (by linarith), if_pos (by linarith), if_pos h, neg_neg]
theorem Od_nn (u : H1) (h : H1.f u 0 = 0) {x : ℝ} (hx : 0 ≤ x) : Od u x = H1.f u x := by
  rcases hx.eq_or_lt with h1 | h1
  · rw [← h1, Od_zero, h]
  · exact Od_pos u h1

theorem f_dRight {u u1 : H1} (h : H1.toL2 u1 = H1.d u) : HasDerivWithinAt (H1.f u) (H1.f u1 0) (Ici 0) 0 := by
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0) (fun s hs => (H1.hasDerivAt h hs).differentiableAt.differentiableWithinAt)
    (H1.f_continuous u).continuousWithinAt self_mem_nhdsWithin ?_
  refine ((H1.f_continuous u1).tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using (H1.hasDerivAt h hs).deriv.symm

theorem refl_deriv {g : ℝ → ℂ} {a : ℂ} {x : ℝ} (h : HasDerivAt g a (-x)) : HasDerivAt (fun y => g (-y)) (-a) x := by
  have := HasDerivAt.scomp x h (hasDerivAt_neg x)
  rw [neg_one_smul] at this; exact this
theorem refl_derivW {g : ℝ → ℂ} {a : ℂ} (h : HasDerivWithinAt g a (Ici 0) 0) : HasDerivWithinAt (fun y => g (-y)) (-a) (Iic 0) 0 := by
  have h' : HasDerivWithinAt g a (Ici 0) (-(0:ℝ)) := by rwa [neg_zero]
  have := h'.scomp (0:ℝ) (hasDerivAt_neg (0:ℝ)).hasDerivWithinAt (s := Iic 0) (fun y hy => by simpa using hy)
  rw [neg_one_smul] at this; exact this

theorem Ev_d {u u1 : H1} (h : H1.toL2 u1 = H1.d u) (h0 : H1.f u1 0 = 0) (x : ℝ) : HasDerivAt (Ev u) (Od u1 x) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h1 := refl_deriv (H1.hasDerivAt h (show 0 < -x by linarith))
    have e : Od u1 x = -H1.f u1 (-x) := by rw [← Od_pos u1 (show 0 < -x by linarith), Od_neg, neg_neg]
    rw [e]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    unfold Ev; rw [abs_of_neg hy]
  · subst hx
    rw [Od_zero]
    have h1 := f_dRight h
    rw [h0] at h1
    have h2 := refl_derivW h1
    rw [neg_zero] at h2
    have a1 : HasDerivWithinAt (Ev u) 0 (Ici 0) 0 := h1.congr (fun y hy => Ev_pos u hy) (Ev_pos u le_rfl)
    have a2 : HasDerivWithinAt (Ev u) 0 (Iic 0) 0 := h2.congr (fun y hy => by rw [← Ev_neg]; exact Ev_pos u (by simpa using hy)) (by rw [neg_zero]; exact Ev_pos u le_rfl)
    have := a2.union a1
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [Od_pos u1 hx]
    refine (H1.hasDerivAt h hx).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy using Ev_pos u hy.le

theorem Od_d {u u1 : H1} (h : H1.toL2 u1 = H1.d u) (h0 : H1.f u 0 = 0) (x : ℝ) : HasDerivAt (Od u) (Ev u1 x) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h1 := (refl_deriv (H1.hasDerivAt h (show 0 < -x by linarith))).neg
    rw [neg_neg] at h1
    have e : Ev u1 x = H1.f u1 (-x) := by rw [← Ev_neg]; exact Ev_pos u1 (by linarith)
    rw [e]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    have hy' : 0 < -y := by linarith
    change Od u y = -H1.f u (-y)
    rw [← Od_pos u hy', Od_neg, neg_neg]
  · subst hx
    have h1 := f_dRight h
    have h2 := (refl_derivW h1).neg
    rw [neg_neg] at h2
    have e : Ev u1 0 = H1.f u1 0 := Ev_pos u1 le_rfl
    rw [e]
    have a1 : HasDerivWithinAt (Od u) (H1.f u1 0) (Ici 0) 0 := h1.congr (fun y hy => by
      rcases (show (0:ℝ) ≤ y from hy).eq_or_lt with h3 | h3
      · rw [← h3, Od_zero, h0]
      · exact Od_pos u h3) (by rw [Od_zero, h0])
    have a2 : HasDerivWithinAt (Od u) (H1.f u1 0) (Iic 0) 0 := h2.congr (fun y hy => by
      change Od u y = -H1.f u (-y)
      rcases (show y ≤ (0:ℝ) from hy).eq_or_lt with h3 | h3
      · rw [h3, Od_zero, neg_zero, h0, neg_zero]
      · rw [← Od_pos u (show 0 < -y by linarith), Od_neg, neg_neg]) (by change Od u 0 = -H1.f u (-0); rw [Od_zero, neg_zero, h0, neg_zero])
    have := a2.union a1
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [Ev_pos u1 hx.le]
    refine (H1.hasDerivAt h hx).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy using Od_pos u hy

theorem Ev_memLp (u : H1) : MemLp (Ev u) 2 volume := by
  obtain ⟨g, h1, h2⟩ := glueL (H1.toL2 u) (H1.toL2 u)
  refine (memLp_congr_ae ?_).1 (LLn.memLp g)
  refine ae_line ?_ ?_
  · filter_upwards [resP_ae g, H1.ae_eq u, ae_μp_pos] with x a b hx
    rw [← a, h1, b, Ev_pos u hx.le]
  · filter_upwards [resM_ae g, H1.ae_eq u, ae_μp_pos] with x a b hx
    rw [← a, h2, b, Ev_neg, Ev_pos u hx.le]
theorem Od_memLp (u : H1) : MemLp (Od u) 2 volume := by
  obtain ⟨g, h1, h2⟩ := glueL (H1.toL2 u) (-H1.toL2 u)
  refine (memLp_congr_ae ?_).1 (LLn.memLp g)
  refine ae_line ?_ ?_
  · filter_upwards [resP_ae g, H1.ae_eq u, ae_μp_pos] with x a b hx
    rw [← a, h1, b, Od_pos u hx]
  · filter_upwards [resM_ae g, H1.ae_eq u, ae_μp_pos, Lp.coeFn_neg (H1.toL2 u)] with x a b hx c
    rw [← a, h2, c, Pi.neg_apply, b, Od_neg, Od_pos u hx]

theorem C2b.c1 {F F1 F2 : ℝ → ℝ} (h : C2b F F1 F2) : C1b F F1 :=
  ⟨.of_continuous h.h0.1 ⟨_, fun x _ => h.h0.2.choose_spec x⟩, .of_continuous h.h1.1 ⟨_, fun x _ => h.h1.2.choose_spec x⟩, h.h0.1, h.h1.1, fun x _ => h.d1 x⟩
theorem C2b.c2 {F F1 F2 : ℝ → ℝ} (h : C2b F F1 F2) : C1b F1 F2 :=
  ⟨.of_continuous h.h1.1 ⟨_, fun x _ => h.h1.2.choose_spec x⟩, .of_continuous h.h2.1 ⟨_, fun x _ => h.h2.2.choose_spec x⟩, h.h1.1, h.h2.1, fun x _ => h.d2 x⟩

set_option maxHeartbeats 1000000 in
/-- an eigenvector of the viscous operator gives a mode of the linearized MHD system -/
theorem HypN.mode_of_eig {F : ℝ → ℝ} {B : ℝ} (h : HypN F B) {k η ν : ℝ} (hk : 0 < k) (hη : 0 < η) (hν : 0 < ν) {z : ℂ} {ψ : H1} {φ : H10}
    (hG : ((ψ, φ), z • ((ψ, φ) : Xc)) ∈ GcVG F (Vof F) k η ν) : ∃ (f' f'' : Fin 4 → ℝ → ℂ) (ψ1 φ1 : H1) (q q' : ℝ → ℂ), H1.toL2 φ1 = H1.d (φ:H1) ∧
      ModeSys F (deriv F) ν η ((k:ℂ) * Complex.I) z ![fun x => (k:ℂ) * Od φ x, fun x => Complex.I * Ev φ1 x, fun x => (k:ℂ) * Complex.I * Ev ψ x, fun x => -Od ψ1 x] f' f'' q q' := by
  obtain ⟨φ1, g, a1, a2, ψ1, ψ2, b1, b2, b3, b4, b5⟩ := hG
  simp only at a1 a2 b1 b4 b5
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hνc : (ν:ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  obtain ⟨c2a, c2b⟩ := h.c2b
  set F1 := deriv F with hF1
  set F2 := deriv F1 with hF2
  set F3 := deriv F2 with hF3
  have m0 := c2a.c1; have m1 := c2a.c2; have m2 := c2b.c2
  -- the magnetic flux
  have eψ2 : ψ2 = (k:ℂ) ^ 2 • ψ + (η:ℂ)⁻¹ • (z • ψ - (k:ℂ) • mulH m0 φ) := by
    apply H1.toL2_injective
    simp only [map_add, map_sub, map_smul, mulH_toL2]
    have b4' : z • H1.toL2 ψ = -(η:ℂ) • ((k:ℂ) ^ 2 • H1.toL2 ψ - H1.toL2 ψ2) + (k:ℂ) • mulL F (H1.toL2 (φ:H1)) := by rw [← map_smul]; exact b4
    rw [b4', add_sub_cancel_right, smul_smul, mul_neg, inv_mul_cancel₀ hηc]; module
  set ψ3 : H1 := (k:ℂ) ^ 2 • ψ1 + (η:ℂ)⁻¹ • (z • ψ1 - (k:ℂ) • (mulH m1 φ + mulH m0 φ1)) with hψ3
  have dψ3 : H1.toL2 ψ3 = H1.d ψ2 := by
    rw [eψ2, hψ3]; simp only [map_add, map_sub, map_smul, mulH_toL2, mulH_dL2, b1, a1]
  -- the stream function
  set hh : L2 := mulL F ((k:ℂ) ^ 2 • H1.toL2 ψ - H1.toL2 ψ2 - mulL (Vof F) (H1.toL2 ψ)) with hhd
  set HM : H1 := (k:ℂ) ^ 2 • mulH m0 ψ - mulH m0 ψ2 + mulH m2 ψ with hHM
  have eHM : H1.toL2 HM = hh := by
    rw [hHM, hhd]; simp only [map_add, map_sub, map_smul, mulH_toL2]
    have : mulL F (mulL (Vof F) (H1.toL2 ψ)) = -mulL F2 (H1.toL2 ψ) := by
      apply Lp.ext
      obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
      filter_upwards [mulL_ae m0.bm (mulL (Vof F) (H1.toL2 ψ)), mulL_ae (p3 ▸ P.bddV : BddM (Vof F)) (H1.toL2 ψ), mulL_ae m2.bm (H1.toL2 ψ),
        Lp.coeFn_neg (mulL F2 (H1.toL2 ψ)), ae_μp_pos] with x a b c d hx
      rw [a, b, d, Pi.neg_apply, c]
      have : F2 x = -(Vof F x * F x) := by
        have hFx := (h.F_pos x hx).ne'
        rw [hF2, hF1]; unfold Vof; rw [if_neg hx.ne', HypN.it2]; field_simp
      rw [this]; push_cast; ring
    rw [this]; abel
  set θ : H10 := LDinv k hh with hθ
  obtain ⟨θ1, t1, t2⟩ : ∃ θ1 : H1, H1.toL2 θ1 = H1.d (θ:H1) ∧ H1.d θ1 = -(hh - (k:ℂ) ^ 2 • H1.toL2 (θ:H1)) := by
    refine regularity fun v => ?_
    have := ipk_LDinv hk hh v
    unfold ipk at this
    rw [inner_sub_right, inner_smul_right, ← this]; ring
  have eg : (g:H1) = -((ν:ℂ)⁻¹ • ((k:ℂ) • (θ:H1) + z • (φ:H1))) := by
    have b5' : z • φ + (ν:ℂ) • g = -(k:ℂ) • θ := b5
    have : (ν:ℂ) • g = -((k:ℂ) • θ + z • φ) := by rw [neg_smul] at b5'; rw [neg_add, ← b5']; abel
    have e2 : g = -((ν:ℂ)⁻¹ • ((k:ℂ) • θ + z • φ)) := by rw [← smul_neg, ← this, smul_smul, inv_mul_cancel₀ hνc, one_smul]
    rw [e2]; simp only [Submodule.coe_neg, Submodule.coe_smul, Submodule.coe_add]
  set φ2 : H1 := (k:ℂ) ^ 2 • (φ:H1) - g with hφ2
  have dφ2 : H1.toL2 φ2 = H1.d φ1 := by rw [hφ2, map_sub, map_smul, a2]; abel
  set φ3 : H1 := (k:ℂ) ^ 2 • φ1 + (ν:ℂ)⁻¹ • ((k:ℂ) • θ1 + z • φ1) with hφ3
  have dφ3 : H1.toL2 φ3 = H1.d φ2 := by
    rw [hφ3, hφ2, eg]; simp only [map_add, map_sub, map_neg, map_smul, a1, t1]; abel
  set φ4 : H1 := (k:ℂ) ^ 2 • φ2 + (ν:ℂ)⁻¹ • ((k:ℂ) • ((k:ℂ) ^ 2 • (θ:H1) - HM) + z • φ2) with hφ4
  have dφ4 : H1.toL2 φ4 = H1.d φ3 := by
    rw [hφ4, hφ3]; simp only [map_add, map_sub, map_smul, dφ2, t2, eHM]; module
  -- values at the neutral line
  have F0 : F 0 = 0 := h.F_zero
  have F20 : F2 0 = 0 := h.F2_zero
  have z1 : H1.f (φ:H1) 0 = 0 := φ.2
  have z2 : H1.f φ2 0 = 0 := by rw [hφ2, H1.f_sub, H1.f_smul, z1, show H1.f (g:H1) 0 = 0 from g.2]; ring
  have zM : H1.f HM 0 = 0 := by rw [hHM, H1.f_add, H1.f_sub, H1.f_smul, mulH_f _ _ le_rfl, mulH_f _ _ le_rfl, mulH_f _ _ le_rfl, F0, F20]; simp
  have z4 : H1.f φ4 0 = 0 := by
    rw [hφ4]; simp only [H1.f_add, H1.f_smul, H1.f_sub, z2, zM, show H1.f (θ:H1) 0 = 0 from θ.2]; ring
  -- pointwise relations for `x ≥ 0`
  have pψ2 : ∀ x, 0 ≤ x → H1.f ψ2 x = (k:ℂ) ^ 2 * H1.f ψ x + (η:ℂ)⁻¹ * (z * H1.f ψ x - k * (F x * H1.f (φ:H1) x)) := fun x hx => by
    conv_lhs => rw [eψ2]
    simp only [H1.f_add, H1.f_smul, H1.f_sub, mulH_f _ _ hx]
  have pψ3 : ∀ x, 0 ≤ x → H1.f ψ3 x = (k:ℂ) ^ 2 * H1.f ψ1 x + (η:ℂ)⁻¹ * (z * H1.f ψ1 x - k * (F1 x * H1.f (φ:H1) x + F x * H1.f φ1 x)) := fun x hx => by
    rw [hψ3]; simp only [H1.f_add, H1.f_smul, H1.f_sub, mulH_f _ _ hx]
  have pφ2 : ∀ x, H1.f φ2 x = (k:ℂ) ^ 2 * H1.f (φ:H1) x + (ν:ℂ)⁻¹ * (k * H1.f (θ:H1) x + z * H1.f (φ:H1) x) := fun x => by
    rw [hφ2, eg]; simp only [sub_neg_eq_add, H1.f_add, H1.f_smul]
  have pφ4 : ∀ x, 0 ≤ x → H1.f φ4 x = (k:ℂ) ^ 2 * H1.f φ2 x + (ν:ℂ)⁻¹ * (k * ((k:ℂ) ^ 2 * H1.f (θ:H1) x -
      ((k:ℂ) ^ 2 * (F x * H1.f ψ x) - F x * H1.f ψ2 x + F2 x * H1.f ψ x)) + z * H1.f φ2 x) := fun x hx => by
    rw [hφ4]; simp only [H1.f_add, H1.f_smul, H1.f_sub, hHM, mulH_f _ _ hx]
  have Fodd : ∀ x, F (-x) = -F x := h.odd
  have F1ev : ∀ x, F1 (-x) = F1 x := h.even1
  have F2odd : ∀ x, F2 (-x) = -F2 x := h.oddF2
  have z3 : H1.f ψ3 0 = 0 := by rw [pψ3 0 le_rfl, b3, z1, F0]; simp
  have zθ : H1.f (θ:H1) 0 = 0 := θ.2
  -- the same relations on the line
  have sym : ∀ S : ℝ → Prop, (∀ x, 0 ≤ x → S x) → (∀ x, 0 ≤ x → S (-x)) → ∀ x, S x := fun S h1 h2 x => by
    rcases le_total 0 x with hx | hx
    · exact h1 x hx
    · have := h2 (-x) (by linarith); rwa [neg_neg] at this
  have r1 : ∀ x, Ev ψ2 x = (k:ℂ) ^ 2 * Ev ψ x + (η:ℂ)⁻¹ * (z * Ev ψ x - k * (F x * Od φ x)) := by
    refine sym _ (fun x hx => ?_) fun x hx => ?_
    · rw [Ev_pos _ hx, Ev_pos _ hx, Od_nn _ z1 hx]; exact pψ2 x hx
    · rw [Ev_neg, Ev_neg, Od_neg, Fodd, Ev_pos _ hx, Ev_pos _ hx, Od_nn _ z1 hx, pψ2 x hx]; push_cast; ring
  have r2 : ∀ x, Od ψ3 x = (k:ℂ) ^ 2 * Od ψ1 x + (η:ℂ)⁻¹ * (z * Od ψ1 x - k * (F1 x * Od φ x + F x * Ev φ1 x)) := by
    refine sym _ (fun x hx => ?_) fun x hx => ?_
    · rw [Ev_pos _ hx, Od_nn _ b3 hx, Od_nn _ z1 hx, Od_nn _ z3 hx]; exact pψ3 x hx
    · rw [Ev_neg, Od_neg, Od_neg, Od_neg, Fodd, F1ev, Ev_pos _ hx, Od_nn _ b3 hx, Od_nn _ z1 hx, Od_nn _ z3 hx, pψ3 x hx]; push_cast; ring
  have r3 : ∀ x, Od φ2 x = (k:ℂ) ^ 2 * Od φ x + (ν:ℂ)⁻¹ * (k * Od θ x + z * Od φ x) := by
    refine sym _ (fun x hx => ?_) fun x hx => ?_
    · rw [Od_nn _ z2 hx, Od_nn _ z1 hx, Od_nn _ zθ hx]; exact pφ2 x
    · rw [Od_neg, Od_neg, Od_neg, Od_nn _ z2 hx, Od_nn _ z1 hx, Od_nn _ zθ hx, pφ2 x]; ring
  have r4 : ∀ x, Od φ4 x = (k:ℂ) ^ 2 * Od φ2 x + (ν:ℂ)⁻¹ * (k * ((k:ℂ) ^ 2 * Od θ x - ((k:ℂ) ^ 2 * (F x * Ev ψ x) - F x * Ev ψ2 x + F2 x * Ev ψ x)) + z * Od φ2 x) := by
    refine sym _ (fun x hx => ?_) fun x hx => ?_
    · rw [Od_nn _ z4 hx, Od_nn _ z2 hx, Od_nn _ zθ hx, Ev_pos _ hx, Ev_pos _ hx]; exact pφ4 x hx
    · rw [Od_neg, Od_neg, Od_neg, Ev_neg, Ev_neg, Fodd, F2odd, Od_nn _ z4 hx, Od_nn _ z2 hx, Od_nn _ zθ hx, Ev_pos _ hx, Ev_pos _ hx, pφ4 x hx]; push_cast; ring
  have D1 := Ev_d b1 b3
  have D2 := Od_d b2 b3
  have D3 := Ev_d dψ3 z3
  have D4 := Od_d a1 z1
  have D5 := Ev_d dφ2 z2
  have D6 := Od_d dφ3 z2
  have D7 := Ev_d dφ4 z4
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI := Complex.I_ne_zero
  have hc : (k:ℂ) * Complex.I ≠ 0 := mul_ne_zero hkc hI
  set cc : ℂ := (k:ℂ) * Complex.I with hcc
  have hcc2 : cc ^ 2 = -(k:ℂ) ^ 2 := by rw [hcc, mul_pow, I2]; ring
  have dF1 : ∀ x, HasDerivAt (fun x => (F1 x : ℂ)) (F2 x : ℂ) x := fun x => (c2a.d2 x).ofReal_comp
  refine ⟨![fun x => (k:ℂ) * Ev φ1 x, fun x => Complex.I * Od φ2 x, fun x => cc * Od ψ1 x, fun x => -Ev ψ2 x],
    ![fun x => (k:ℂ) * Od φ2 x, fun x => Complex.I * Ev φ3 x, fun x => cc * Ev ψ2 x, fun x => -Od ψ3 x], ψ1, φ1,
    fun x => cc⁻¹ * (-(z * (Complex.I * Ev φ1 x)) + F1 x * (cc * Ev ψ x) + ν * (Complex.I * Ev φ3 x + cc ^ 2 * (Complex.I * Ev φ1 x))),
    fun x => cc⁻¹ * (-(z * (Complex.I * Od φ2 x)) + (F2 x * (cc * Ev ψ x) + F1 x * (cc * Od ψ1 x)) + ν * (Complex.I * Od φ4 x + cc ^ 2 * (Complex.I * Od φ2 x))), a1, ?_⟩
  constructor
  · intro i x; fin_cases i
    · exact (D4 x).const_mul _
    · exact (D5 x).const_mul _
    · exact (D1 x).const_mul _
    · exact (D2 x).neg
  · intro i x; fin_cases i
    · exact (D5 x).const_mul _
    · exact (D6 x).const_mul _
    · exact (D2 x).const_mul _
    · exact (D3 x).neg
  · intro i; fin_cases i
    · exact (Od_memLp _).const_mul _
    · exact (Ev_memLp _).const_mul _
    · exact (Ev_memLp _).const_mul _
    · exact (Od_memLp _).neg
  · intro i; fin_cases i
    · exact (Ev_memLp _).const_mul _
    · exact (Od_memLp _).const_mul _
    · exact (Od_memLp _).const_mul _
    · exact (Ev_memLp _).neg
  · intro i; fin_cases i
    · exact (Od_memLp _).const_mul _
    · exact (Ev_memLp _).const_mul _
    · exact (Ev_memLp _).const_mul _
    · exact (Od_memLp _).neg
  · intro x
    have e1 := ((D5 x).const_mul Complex.I)
    have e2 := (D7 x).const_mul Complex.I
    have e3 := (dF1 x).fun_mul ((D1 x).const_mul cc)
    exact (((e1.const_mul z).fun_neg.fun_add e3).fun_add ((e2.fun_add (e1.const_mul (cc ^ 2))).const_mul (ν:ℂ))).const_mul _
  · intro x
    change (k:ℂ) * Ev φ1 x + cc * (Complex.I * Ev φ1 x) = 0
    rw [hcc]; linear_combination (k * Ev φ1 x) * I2
  · intro x
    change cc * Od ψ1 x + cc * (-Od ψ1 x) = 0
    ring
  · intro x
    change z * ((k:ℂ) * Od φ x) = -(cc⁻¹ * (-(z * (Complex.I * Od φ2 x)) + (F2 x * (cc * Ev ψ x) + F1 x * (cc * Od ψ1 x)) + ν * (Complex.I * Od φ4 x + cc ^ 2 * (Complex.I * Od φ2 x))))
      - (F x * (-Ev ψ2 x - cc * (cc * Ev ψ x)) + F1 x * (-Od ψ1 x)) + ν * ((k:ℂ) * Od φ2 x + cc ^ 2 * ((k:ℂ) * Od φ x))
    have e1 : cc⁻¹ * (-(z * (Complex.I * Od φ2 x)) + (F2 x * (cc * Ev ψ x) + F1 x * (cc * Od ψ1 x)) + ν * (Complex.I * Od φ4 x + cc ^ 2 * (Complex.I * Od φ2 x))) =
        (k:ℂ)⁻¹ * (-(z * Od φ2 x) + ν * (Od φ4 x + cc ^ 2 * Od φ2 x)) + (F2 x * Ev ψ x + F1 x * Od ψ1 x) := by
      rw [hcc]; field_simp; ring
    rw [e1, show cc * (cc * Ev ψ x) = cc ^ 2 * Ev ψ x by ring, hcc2, r4 x, r3 x]
    field_simp; ring
  · intro x
    change z * (Complex.I * Ev φ1 x) = -(cc * (cc⁻¹ * (-(z * (Complex.I * Ev φ1 x)) + F1 x * (cc * Ev ψ x) + ν * (Complex.I * Ev φ3 x + cc ^ 2 * (Complex.I * Ev φ1 x)))))
      + F1 x * (cc * Ev ψ x) + ν * (Complex.I * Ev φ3 x + cc ^ 2 * (Complex.I * Ev φ1 x))
    rw [mul_inv_cancel_left₀ hc]; ring
  · intro x
    change z * (cc * Ev ψ x) = cc * (F x * ((k:ℂ) * Od φ x)) + η * (cc * Ev ψ2 x + cc ^ 2 * (cc * Ev ψ x))
    rw [hcc2, r1 x]; field_simp; ring
  · intro x
    change z * (-Od ψ1 x) = -(F1 x * ((k:ℂ) * Od φ x) + F x * ((k:ℂ) * Ev φ1 x)) + η * (-Od ψ3 x + cc ^ 2 * (-Od ψ1 x))
    rw [hcc2, r2 x]; field_simp; ring

/-- **an unstable tearing eigenvalue of the viscous problem gives nonlinear instability** -/
theorem HypN.instab_of_spec {F : ℝ → ℝ} {B : ℝ} (h : HypN F B) {k η ν : ℝ} (hk : 0 < k) (hη : 0 < η) (hν : 0 < ν)
    (hz : ∃ z : ℂ, 0 < z.re ∧ z ∉ (GcV F (Vof F) k η ν).resolventSet) : NonlinearInstability F k ν η := by
  obtain ⟨z, hz, hz2⟩ := hz
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← p3, ← p1, GcV_resolvent_iff P hk hη hν hz] at hz2
  push Not at hz2
  obtain ⟨U, hU, hU0⟩ := hz2
  set ψ := HH.p1 (HV.j U) with hψ
  set φ : H10 := (z / k : ℂ) • HH.p2 (HV.j U) with hφ
  have ekz : (k / z * (z / k) : ℂ) = 1 := by field_simp
  have ej : HV.j U = HH.mk ψ ((k / z : ℂ) • φ) := by rw [hφ, smul_smul, ekz, one_smul]; rfl
  have hG := (GcV_weak P hk hη hν hz0 ψ φ 0 0).2 ⟨U, ej, fun W => by rw [hU, inner_Rc]; simp [ipk]⟩
  rw [show z • ((ψ, φ) : Xc) - (0, 0) = z • ((ψ, φ) : Xc) from sub_zero _, p1, p3] at hG
  obtain ⟨f', f'', ψ1, φ1, q, q', -, M⟩ := h.mode_of_eig hk hη hν hG
  obtain ⟨c2a, c2b⟩ := h.c2b
  rw [show (k:ℂ) * Complex.I = (((k * (1:ℤ) : ℝ) : ℂ) * Complex.I) by push_cast; ring] at M
  refine M.instab hk c2a c2b hν hη hz ?_
  by_contra hcon
  push Not at hcon
  have h1 : ∀ x > 0, H1.f (φ:H1) x = 0 := fun x hx => by
    have := congrFun (hcon 0) x
    have e : (k:ℂ) * Od φ x = 0 := this
    rw [Od_pos _ hx] at e
    exact (mul_eq_zero.1 e).resolve_left hkc
  have h2 : ∀ x > 0, H1.f ψ x = 0 := fun x hx => by
    have := congrFun (hcon 2) x
    have e : (k:ℂ) * Complex.I * Ev ψ x = 0 := by
      have e' : (((k * (1:ℤ) : ℝ) : ℂ) * Complex.I) * Ev ψ x = 0 := this
      push_cast at e'; rwa [mul_one] at e'
    rw [Ev_pos _ hx.le] at e
    exact (mul_eq_zero.1 e).resolve_left (mul_ne_zero hkc Complex.I_ne_zero)
  have e1 : ψ = 0 := H1.eq_of_f fun x hx => by rw [h2 x hx, H1.f_zero_apply]
  have e2 : φ = 0 := Subtype.ext (H1.eq_of_f fun x hx => by rw [h1 x hx]; exact (H1.f_zero_apply x).symm)
  exact hU0 (HV.ext_j (by rw [ej, e1, e2, smul_zero, map_zero]; rfl))

/-- the remark after Theorem F: for every fixed `k` with `Δ'(k) > 0` (i.e. `k ∈ (0,k_c)`) and all small `ν = η` the sheet is nonlinearly unstable -/
theorem HypN.instab_small {F : ℝ → ℝ} {B : ℝ} (h : HypN F B) {k : ℝ} (hk : 0 < k) (hD : 0 < DeltaP F k) :
    ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 → NonlinearInstability F k η η := by
  have hb := h.b_pos
  have e1 : ∀ η : ℝ, 0 < η → dVF F k η η = (1 / (k * deriv F 0) ^ 2) ^ (1/6:ℝ) * η ^ (1/3:ℝ) := fun η hη => by
    unfold dVF
    rw [show η * η / (k * deriv F 0) ^ 2 = 1 / (k * deriv F 0) ^ 2 * η ^ (2:ℝ) by rw [Real.rpow_two]; ring, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hη.le]
    norm_num
  have t1 : Tendsto (fun η : ℝ => dVF F k η η) (𝓝[>] 0) (𝓝 0) := by
    have a : Tendsto (fun η : ℝ => (1 / (k * deriv F 0) ^ 2) ^ (1/6:ℝ) * η ^ (1/3:ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (1/3:ℝ) (Or.inr (by norm_num))).tendsto).const_mul ((1 / (k * deriv F 0) ^ 2) ^ (1/6:ℝ))
      rw [Real.zero_rpow (by norm_num), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine a.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη using (e1 η hη).symm
  have t2 : Tendsto (fun η : ℝ => η * dVF F k η η / η) (𝓝[>] 0) (𝓝 0) := by
    refine t1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have : η ≠ 0 := ne_of_gt hη
    field_simp
  have key := h.ThmE_const hk hD (l := 𝓝[>] (0:ℝ)) (η := fun η => η) (ν := fun η => η) self_mem_nhdsWithin self_mem_nhdsWithin t1 t2
  have ev := key.eventually (lt_mem_nhds (show (0:ℝ) < 1 from one_pos))
  obtain ⟨η0, hη0, hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ev
  refine ⟨η0, hη0, fun η hη hη1 => h.instab_of_spec hk hη hη ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : 0 < growth (GcV F (Vof F) k η η) / gVF F k η η := hh ⟨hη, hη1⟩
  rw [growth_empty _ (fun z hz => hcon z hz), zero_div] at h1
  exact lt_irrefl _ h1

end

end Tearing
