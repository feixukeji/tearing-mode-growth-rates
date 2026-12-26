import Tearing.NA1
import Mathlib.Topology.MetricSpace.Contracting

/-! # Abstract semilinear parabolic equations: solutions on a short interval and the time-`τ` maps -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

/-- a quadratic equation in a Banach space -/
theorem quad_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Q : X →L[ℂ] X →L[ℂ] X) {M : ℝ} (hM : 0 < M)
    (hQ : ‖Q‖ ≤ M) (a : X) (ha : 8 * M * ‖a‖ ≤ 1) : ∃ w, w = a + Q w w ∧ ‖w‖ ≤ 2 * ‖a‖ ∧ ‖w - a‖ ≤ 4 * M * ‖a‖ ^ 2 ∧
      ∀ w', w' = a + Q w' w' → ‖w'‖ ≤ 2 * ‖a‖ → w' = w := by
  have hb : ∀ x y, ‖Q x y‖ ≤ M * ‖x‖ * ‖y‖ := fun x y => (Q.le_opNorm₂ x y).trans (by gcongr)
  have hd : ∀ x y, ‖x‖ ≤ 2 * ‖a‖ → ‖y‖ ≤ 2 * ‖a‖ → ‖Q x x - Q y y‖ ≤ 1 / 2 * ‖x - y‖ := fun x y hx hy => by
    have e : Q x x - Q y y = Q (x - y) x + Q y (x - y) := by simp
    rw [e]
    calc _ ≤ M * ‖x - y‖ * ‖x‖ + M * ‖y‖ * ‖x - y‖ := norm_add_le_of_le (hb _ _) (hb _ _)
      _ ≤ M * ‖x - y‖ * (2 * ‖a‖) + M * (2 * ‖a‖) * ‖x - y‖ := by gcongr
      _ = (8 * M * ‖a‖) * (1 / 2 * ‖x - y‖) := by ring
      _ ≤ 1 * (1 / 2 * ‖x - y‖) := by gcongr
      _ = _ := one_mul _
  set f : X → X := fun w => a + Q w w with hf
  set s := Metric.closedBall (0:X) (2 * ‖a‖) with hs
  have hm : MapsTo f s s := fun w hw => by
    rw [hs, mem_closedBall_zero_iff] at hw ⊢
    calc ‖a + Q w w‖ ≤ ‖a‖ + M * ‖w‖ * ‖w‖ := norm_add_le_of_le le_rfl (hb _ _)
      _ ≤ ‖a‖ + M * (2 * ‖a‖) * (2 * ‖a‖) := by gcongr
      _ = ‖a‖ + (8 * M * ‖a‖) * ‖a‖ / 2 := by ring
      _ ≤ ‖a‖ + 1 * ‖a‖ / 2 := by gcongr
      _ ≤ _ := by linarith [norm_nonneg a]
  have hc : ContractingWith (1/2 : NNReal) (hm.restrict f s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have h1 : ‖(x:X)‖ ≤ 2 * ‖a‖ := mem_closedBall_zero_iff.1 x.2
    have h2 : ‖(y:X)‖ ≤ 2 * ‖a‖ := mem_closedBall_zero_iff.1 y.2
    have := hd x y h1 h2
    simp only [MapsTo.val_restrict_apply, hf, add_sub_add_left_eq_sub]
    refine this.trans (le_of_eq ?_); norm_num
  obtain ⟨w, hw, hw1, -⟩ := hc.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hm (x := 0) (by rw [hs, mem_closedBall_zero_iff, norm_zero]; positivity) (edist_ne_top _ _)
  rw [hs, mem_closedBall_zero_iff] at hw
  have hw2 : w = a + Q w w := hw1.symm
  refine ⟨w, hw2, hw, ?_, fun w' h1 h2 => ?_⟩
  · have e : w - a = Q w w := by rw [sub_eq_iff_eq_add']; exact hw2
    rw [e]
    calc _ ≤ M * ‖w‖ * ‖w‖ := hb _ _
      _ ≤ M * (2 * ‖a‖) * (2 * ‖a‖) := by gcongr
      _ = _ := by ring
  · have e : w' - w = Q w' w' - Q w w := by nth_rw 1 [h1, hw2]; abel
    have := hd w' w h2 hw
    rw [← e] at this
    have h3 : ‖w' - w‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

namespace Par

variable (Q : Par H) {τ : ℝ} (hτ : 0 < τ)

/-- pointwise application of a bounded operator -/
def Lc (L : H →L[ℂ] H) : Cc τ H →L[ℂ] Cc τ H := LinearMap.mkContinuous
  { toFun := fun g => ⟨fun t => L (g t), L.continuous.comp g.continuous⟩
    map_add' := fun f g => by ext t; exact map_add L _ _
    map_smul' := fun a g => by ext t; exact map_smul L _ _ } ‖L‖ fun g => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      exact fun t => (L.le_opNorm _).trans (by gcongr; exact g.norm_coe_le_norm t)

theorem Lc_apply (L : H →L[ℂ] H) (g : Cc τ H) (t : Icc (0:ℝ) τ) : Lc L g t = L (g t) := rfl
theorem Lc_norm (L : H →L[ℂ] H) : ‖(Lc L : Cc τ H →L[ℂ] Cc τ H)‖ ≤ ‖L‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- pointwise application of a bounded bilinear map -/
def Bc (B : H →L[ℂ] H →L[ℂ] H) : Cc τ H →L[ℂ] Cc τ H →L[ℂ] Cc τ H := LinearMap.mkContinuous₂
  (LinearMap.mk₂ ℂ (fun f g => (⟨fun t => B (f t) (g t), (B.continuous.comp f.continuous).clm_apply g.continuous⟩ : Cc τ H))
    (fun f f' g => by ext t; simp) (fun a f g => by ext t; simp) (fun f g g' => by ext t; simp) (fun a f g => by ext t; simp)) ‖B‖ fun f g => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      exact fun t => (B.le_opNorm₂ _ _).trans (by gcongr <;> exact ContinuousMap.norm_coe_le_norm _ t)

theorem Bc_apply (B : H →L[ℂ] H →L[ℂ] H) (f g : Cc τ H) (t : Icc (0:ℝ) τ) : Bc B f g t = B (f t) (g t) := rfl
theorem Bc_norm (B : H →L[ℂ] H →L[ℂ] H) : ‖(Bc B : Cc τ H →L[ℂ] Cc τ H →L[ℂ] Cc τ H)‖ ≤ ‖B‖ := LinearMap.mkContinuous₂_norm_le _ (norm_nonneg _) _

/-- `w` is a mild solution on `[0,τ]` with initial value `v` -/
def Sol (v : H) (w : Cc τ H) : Prop := w = Q.EE v + Q.VV hτ (Lc Q.L w + Bc Q.B w w)
/-- mild solution of the linear equation -/
def SolL (v : H) (w : Cc τ H) : Prop := w = Q.EE v + Q.VV hτ (Lc Q.L w)

variable [CompleteSpace H] (hs : 11 * Q.CK * ‖Q.L‖ * τ ^ (1/4 : ℝ) ≤ 1 / 2)
include hs

theorem kl_norm : ‖(Q.VV hτ).comp (Lc Q.L)‖ ≤ 1 / 2 := by
  have := Q.CK_pos
  calc _ ≤ ‖Q.VV hτ‖ * ‖(Lc Q.L : Cc τ H →L[ℂ] Cc τ H)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (4 * Q.CK * τ ^ (1/4 : ℝ)) * ‖Q.L‖ := by gcongr; exacts [Q.VV_norm hτ, Lc_norm _]
    _ ≤ 11 * Q.CK * ‖Q.L‖ * τ ^ (1/4 : ℝ) := by
        have : 0 ≤ Q.CK * ‖Q.L‖ * τ ^ (1/4 : ℝ) := by positivity
        linarith
    _ ≤ _ := hs

/-- the resolvent of the linear Volterra equation -/
theorem exists_R : ∃ R : Cc τ H →L[ℂ] Cc τ H, ‖R‖ ≤ 2 ∧ (∀ g, R g = g + Q.VV hτ (Lc Q.L (R g))) ∧
    ∀ g w, w = g + Q.VV hτ (Lc Q.L w) → w = R g := by
  set x := (Q.VV hτ).comp (Lc Q.L : Cc τ H →L[ℂ] Cc τ H) with hx
  have h1 := Q.kl_norm hτ hs
  have h2 : ‖x‖ < 1 := lt_of_le_of_lt h1 (by norm_num)
  set u := Units.oneSub x h2 with hu
  have e1 : (1 - x) * (↑u⁻¹ : Cc τ H →L[ℂ] Cc τ H) = 1 := by have := u.mul_inv; rwa [hu, Units.val_oneSub, ← hu] at this
  have e2 : (↑u⁻¹ : Cc τ H →L[ℂ] Cc τ H) * (1 - x) = 1 := by have := u.inv_mul; rwa [hu, Units.val_oneSub, ← hu] at this
  set R := (↑u⁻¹ : Cc τ H →L[ℂ] Cc τ H) with hR
  have e3 : R = 1 + x * R := by rw [sub_mul, one_mul] at e1; rw [← e1]; abel
  refine ⟨R, ?_, fun g => ?_, fun g w hw => ?_⟩
  · have h3 : ‖R‖ ≤ 1 + 1 / 2 * ‖R‖ := by
      calc ‖R‖ = ‖1 + x * R‖ := by rw [← e3]
        _ ≤ 1 + 1 / 2 * ‖R‖ := norm_add_le_of_le ContinuousLinearMap.norm_id_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr))
    linarith
  · have := congrArg (fun T : Cc τ H →L[ℂ] Cc τ H => T g) e3
    exact this
  · have h3 : (1 - x) w = g := by
      have : (1 - x) w = w - Q.VV hτ (Lc Q.L w) := rfl
      rw [this]; nth_rw 1 [hw]; abel
    have h4 := congrArg (fun T : Cc τ H →L[ℂ] Cc τ H => T w) e2
    have h5 : R ((1 - x) w) = w := h4
    rw [h3] at h5; exact h5.symm

/-- resolvent -/
def RR : Cc τ H →L[ℂ] Cc τ H := (Q.exists_R hτ hs).choose
theorem RR_norm : ‖Q.RR hτ hs‖ ≤ 2 := (Q.exists_R hτ hs).choose_spec.1
theorem RR_eq (g : Cc τ H) : Q.RR hτ hs g = g + Q.VV hτ (Lc Q.L (Q.RR hτ hs g)) := (Q.exists_R hτ hs).choose_spec.2.1 g
theorem RR_unique {g w : Cc τ H} (h : w = g + Q.VV hτ (Lc Q.L w)) : w = Q.RR hτ hs g := (Q.exists_R hτ hs).choose_spec.2.2 g w h

/-- evaluation at the end point -/
def evE : Cc τ H →L[ℂ] H := ContinuousMap.evalCLM ℂ (⟨τ, ⟨hτ.le, le_rfl⟩⟩ : Icc (0:ℝ) τ)

omit hs [CompleteSpace H] in
theorem evE_norm (g : Cc τ H) : ‖evE hτ g‖ ≤ ‖g‖ := g.norm_coe_le_norm _

/-- the linear time-`τ` map -/
def TT : H →L[ℂ] H := (evE hτ).comp ((Q.RR hτ hs).comp Q.EE)

theorem TT_eq (v : H) : Q.TT hτ hs v = evE hτ (Q.RR hτ hs (Q.EE v)) := rfl

/-- existence of the nonlinear solution for small data, with the quadratic error at time `τ` -/
theorem exists_sol : ∃ r > 0, ∃ C1 > 0, ∃ C2 > 0, ∀ v : H, ‖v‖ ≤ r → ∃ w : Cc τ H, Q.Sol hτ v w ∧ ‖w‖ ≤ C1 * ‖v‖ ∧
    ‖evE hτ w - Q.TT hτ hs v‖ ≤ C2 * ‖v‖ ^ 2 ∧ ∀ w', Q.Sol hτ v w' → ‖w'‖ ≤ ‖w‖ → w' = w := by
  set R := Q.RR hτ hs with hR
  have hRn : ‖R‖ ≤ 2 := Q.RR_norm hτ hs
  set S : Cc τ H →L[ℂ] Cc τ H →L[ℂ] Cc τ H := (ContinuousLinearMap.compL ℂ (Cc τ H) (Cc τ H) (Cc τ H) (R.comp (Q.VV hτ))).comp (Bc Q.B) with hS
  have hSa : ∀ f g, S f g = R (Q.VV hτ (Bc Q.B f g)) := fun f g => rfl
  set M := ‖S‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  have key : ∀ (v : H) (w : Cc τ H), Q.Sol hτ v w ↔ w = R (Q.EE v) + S w w := by
    intro v w
    unfold Sol
    rw [hSa, ← map_add, map_add (Q.VV hτ), ← add_assoc, add_right_comm]
    constructor
    · intro h; exact Q.RR_unique hτ hs h
    · intro h
      have := Q.RR_eq hτ hs (Q.EE v + Q.VV hτ (Bc Q.B w w))
      rw [← hR, ← h] at this; exact this
  have hCE := Q.CE_pos
  have ha : ∀ v : H, ‖R (Q.EE v)‖ ≤ 2 * Q.CE * ‖v‖ := fun v => by
    calc _ ≤ ‖R‖ * ‖Q.EE (τ := τ) v‖ := R.le_opNorm _
      _ ≤ 2 * (Q.CE * ‖v‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact LinearMap.mkContinuous_norm_le _ hCE.le _)
      _ = _ := by ring
  refine ⟨1 / (16 * M * Q.CE), by positivity, 4 * Q.CE, by positivity, 16 * M * Q.CE ^ 2, by positivity, fun v hv => ?_⟩
  obtain ⟨w, h1, h2, h3, h4⟩ := quad_eq S hM0 (by linarith : ‖S‖ ≤ M) (R (Q.EE v)) (by
    calc 8 * M * ‖R (Q.EE v)‖ ≤ 8 * M * (2 * Q.CE * (1 / (16 * M * Q.CE))) := by gcongr; exact (ha v).trans (by gcongr)
      _ = 1 := by field_simp; norm_num)
  refine ⟨w, (key v w).2 h1, by linarith [ha v], ?_, fun w' h5 h6 => h4 w' ((key v w').1 h5) (h6.trans h2)⟩
  rw [TT_eq, ← map_sub]
  refine (evE_norm hτ _).trans (h3.trans ?_)
  calc 4 * M * ‖R (Q.EE v)‖ ^ 2 ≤ 4 * M * (2 * Q.CE * ‖v‖) ^ 2 := by gcongr; exact ha v
    _ = _ := by ring

/-! ### conjugation -/

omit hs in
omit [CompleteSpace H] in
theorem V0_conj (c : H →ₗᵢ⋆[ℂ] H) (hK : ∀ t, 0 < t → ∀ v, c (Q.K t v) = Q.K t (c v)) [CompleteSpace H] (g g' : Cc τ H) (hg : ∀ t, g' t = c (g t)) (t : ℝ) :
    c (Q.V0 hτ g t) = Q.V0 hτ g' t := by
  set cR : H →L[ℝ] H := ⟨⟨⟨c, map_add c⟩, fun r x => by
    have := c.map_smulₛₗ (r:ℂ) x
    rw [Complex.conj_ofReal, Complex.coe_smul, Complex.coe_smul] at this; exact this⟩, c.continuous⟩ with hcR
  unfold V0
  have := cR.integral_comp_comm (Q.ig_int hτ g t)
  change cR _ = _
  rw [← this]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  change c (Q.ig hτ g t s) = _
  unfold ig
  split_ifs
  · rw [hK s hs.1]; congr 1; exact (hg _).symm
  · exact map_zero c

omit hs in
/-- real data give real solutions -/
theorem Sol_conj (c : H →ₗᵢ⋆[ℂ] H) (hE : ∀ t, 0 ≤ t → ∀ v, c (Q.E t v) = Q.E t (c v)) (hK : ∀ t, 0 < t → ∀ v, c (Q.K t v) = Q.K t (c v))
    (hL : ∀ v, c (Q.L v) = Q.L (c v)) (hB : ∀ u v, c (Q.B u v) = Q.B (c u) (c v)) {v : H} {w : Cc τ H} (hw : Q.Sol hτ v w) :
    ∃ w' : Cc τ H, (∀ t, w' t = c (w t)) ∧ ‖w'‖ ≤ ‖w‖ ∧ Q.Sol hτ (c v) w' := by
  refine ⟨⟨fun t => c (w t), c.continuous.comp w.continuous⟩, fun _ => rfl, ?_, ?_⟩
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    exact fun t => by change ‖c (w t)‖ ≤ _; rw [c.norm_map]; exact w.norm_coe_le_norm t
  · unfold Sol
    ext t
    change c (w t) = Q.E t (c v) + Q.V0 hτ _ t
    have h1 : w t = Q.E t v + Q.V0 hτ (Lc Q.L w + Bc Q.B w w) t := congrArg (fun f : Cc τ H => f t) hw
    rw [h1, map_add, hE t t.2.1]
    congr 1
    refine Q.V0_conj hτ c hK _ _ (fun s => ?_) t
    change Q.L (c (w s)) + Q.B (c (w s)) (c (w s)) = c (Q.L (w s) + Q.B (w s) (w s))
    rw [map_add, hL, hB]

/-- the linear time-`τ` map commutes with the conjugation -/
theorem TT_conj (c : H →ₗᵢ⋆[ℂ] H) (hE : ∀ t, 0 ≤ t → ∀ v, c (Q.E t v) = Q.E t (c v)) (hK : ∀ t, 0 < t → ∀ v, c (Q.K t v) = Q.K t (c v))
    (hL : ∀ v, c (Q.L v) = Q.L (c v)) (v : H) : c (Q.TT hτ hs v) = Q.TT hτ hs (c v) := by
  set a := Q.RR hτ hs (Q.EE v) with ha
  have h0 := Q.RR_eq hτ hs (Q.EE v)
  rw [← ha] at h0
  set a' : Cc τ H := ⟨fun t => c (a t), c.continuous.comp a.continuous⟩ with ha'
  have : a' = Q.EE (c v) + Q.VV hτ (Lc Q.L a') := by
    ext t
    change c (a t) = Q.E t (c v) + Q.V0 hτ _ t
    have h1 : a t = Q.E t v + Q.V0 hτ (Lc Q.L a) t := congrArg (fun f : Cc τ H => f t) h0
    rw [h1, map_add, hE t t.2.1]
    congr 1
    refine Q.V0_conj hτ c hK _ _ (fun s => ?_) t
    exact (hL _).symm
  have h2 := Q.RR_unique hτ hs this
  rw [TT_eq, TT_eq, ← h2]; rfl

/-- a mild solution of the linear equation determines the value of the time-`τ` map -/
theorem TT_of_sol {v : H} {w : Cc τ H} (h : Q.SolL hτ v w) : Q.TT hτ hs v = evE hτ w := by
  rw [TT_eq, ← Q.RR_unique hτ hs h]

end Par

end

end Tearing
