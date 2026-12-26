import Tearing.Att
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# The whole line: `L²(ℝ)`, `H¹(ℝ)` and the restrictions to the two half-lines

`H1R` is the space of the pairs `(u,u')` in `L²(ℝ) × L²(ℝ)` for which `u` is the function `x ↦ c + ∫₀ˣ u'`.
`resP u (x) = u(x)`, `resM u (x) = u(-x)` for `x > 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Complex `L²(ℝ)`. -/
abbrev LLn := Lp ℂ 2 (volume : Measure ℝ)

theorem LLn.memLp (f : LLn) : MemLp f 2 (volume : Measure ℝ) := Lp.memLp f

theorem mp_neg : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg volume

/-- `f(-x)` -/
def refl : LLn →L[ℂ] LLn := (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => -x) mp_neg).toContinuousLinearMap

theorem refl_ae (f : LLn) : (refl f : ℝ → ℂ) =ᵐ[volume] fun x => f (-x) :=
  Lp.coeFn_compMeasurePreserving f mp_neg

/-- restriction to `x > 0` -/
def resP : LLn →L[ℂ] L2 := LpToLpRestrictCLM ℝ ℂ ℂ volume 2 (Ioi 0)
/-- `x ↦ f(-x)`, `x > 0` -/
def resM : LLn →L[ℂ] L2 := resP.comp refl

theorem resP_ae (f : LLn) : (resP f : ℝ → ℂ) =ᵐ[μp] f := LpToLpRestrictCLM_coeFn ℂ _ f
theorem resM_ae (f : LLn) : (resM f : ℝ → ℂ) =ᵐ[μp] fun x => f (-x) :=
  (resP_ae (refl f)).trans (ae_restrict_of_ae (refl_ae f))

theorem ae_neg {p : ℝ → Prop} (h : ∀ᵐ x ∂(volume : Measure ℝ), p x) : ∀ᵐ x ∂(volume : Measure ℝ), p (-x) :=
  mp_neg.quasiMeasurePreserving.ae h

/-- a.e. on the line from a.e. on the two sides -/
theorem ae_line {p : ℝ → Prop} (h1 : ∀ᵐ x ∂μp, p x) (h2 : ∀ᵐ x ∂μp, p (-x)) : ∀ᵐ x ∂(volume : Measure ℝ), p x := by
  have h1' := (ae_restrict_iff' measurableSet_Ioi).1 h1
  have h2' := ae_neg ((ae_restrict_iff' measurableSet_Ioi).1 h2)
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [h1', h2', h0] with x a b d
  rcases lt_or_gt_of_ne d with h | h
  · have := b (neg_pos.2 h); rwa [neg_neg] at this
  · exact a h

theorem LLn.ext2 {f g : LLn} (h1 : resP f = resP g) (h2 : resM f = resM g) : f = g := by
  apply Lp.ext
  refine ae_line ?_ ?_
  · filter_upwards [resP_ae f, resP_ae g] with x a b; rw [← a, ← b, h1]
  · filter_upwards [resM_ae f, resM_ae g] with x a b; rw [← a, ← b, h2]

theorem int_line {f : ℝ → ℂ} (hf : Integrable f volume) :
    ∫ x, f x = (∫ x in Ioi (0:ℝ), f x) + ∫ x in Ioi (0:ℝ), f (-x) := by
  rw [integral_comp_neg_Ioi, neg_zero, ← integral_add_compl measurableSet_Ioi hf, compl_Ioi]

theorem LLn.inner_eq (f g : LLn) : ⟪f, g⟫ = ⟪resP f, resP g⟫ + ⟪resM f, resM g⟫ := by
  rw [L2.inner_def, int_line (L2.integrable_inner f g), L2.inner_eq, L2.inner_eq]
  congr 1
  · apply integral_congr_ae
    filter_upwards [resP_ae f, resP_ae g] with x a b; rw [a, b]; rfl
  · apply integral_congr_ae
    filter_upwards [resM_ae f, resM_ae g] with x a b; rw [a, b]; rfl

theorem LLn.norm_sq (f : LLn) : ‖f‖ ^ 2 = ‖resP f‖ ^ 2 + ‖resM f‖ ^ 2 := by
  have h := LLn.inner_eq f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem extP_mem (g : L2) : MemLp ((Ioi (0:ℝ)).indicator (g : ℝ → ℂ)) 2 (volume : Measure ℝ) :=
  (memLp_indicator_iff_restrict (μ := (volume : Measure ℝ)) (s := Ioi (0:ℝ)) (f := (g : ℝ → ℂ)) measurableSet_Ioi.nullMeasurableSet).2 (L2.memLp g)
/-- extension by zero -/
def extP (g : L2) : LLn := (extP_mem g).toLp _
theorem extP_ae (g : L2) : (extP g : ℝ → ℂ) =ᵐ[volume] (Ioi (0:ℝ)).indicator g := MemLp.coeFn_toLp _

theorem glueL (a b : L2) : ∃ g : LLn, resP g = a ∧ resM g = b := by
  have hP : ∀ a : L2, resP (extP a) = a := fun a => by
    apply Lp.ext
    filter_upwards [resP_ae (extP a), ae_restrict_of_ae (extP_ae a), ae_μp_pos] with x h1 h2 h3
    rw [h1, h2, indicator_of_mem h3]
  have hM : ∀ a : L2, resM (extP a) = 0 := fun a => by
    apply Lp.ext
    filter_upwards [resM_ae (extP a), ae_restrict_of_ae (ae_neg (extP_ae a)), ae_μp_pos, Lp.coeFn_zero ℂ 2 μp] with x h1 h2 h3 h4
    rw [h1, h2, h4, indicator_of_notMem]; · rfl
    simp only [mem_Ioi, not_lt]; linarith
  have hr : ∀ f : LLn, refl (refl f) = f := fun f => by
    apply Lp.ext
    filter_upwards [refl_ae (refl f), ae_neg (refl_ae f)] with x h1 h2; rw [h1, h2, neg_neg]
  refine ⟨extP a + refl (extP b), ?_, ?_⟩
  · rw [map_add, hP]
    have : resP (refl (extP b)) = resM (extP b) := rfl
    rw [this, hM, add_zero]
  · rw [map_add, hM, zero_add]
    have : resM (refl (extP b)) = resP (refl (refl (extP b))) := rfl
    rw [this, hr, hP]

/-! ### The Sobolev space -/

theorem LLn.intInt (g : LLn) (a b : ℝ) : IntervalIntegrable g volume a b := by
  constructor <;> exact ((LLn.memLp g).restrict _).integrable (by norm_num)

/-- `H¹(ℝ)` as a submodule of `L²(ℝ) × L²(ℝ)`: the pairs `(u,u')` with `u(x) = c + ∫₀ˣ u'` almost everywhere. -/
def H1Rsub : Submodule ℂ (WithLp 2 (LLn × LLn)) where
  carrier := {p | ∃ c : ℂ, (p.fst : ℝ → ℂ) =ᵐ[volume] fun x => c + ∫ t in (0:ℝ)..x, p.snd t}
  zero_mem' := by
    refine ⟨0, ?_⟩
    have h0 : ((0 : LLn) : ℝ → ℂ) =ᵐ[volume] fun _ => 0 := Lp.coeFn_zero _ _ _
    have e : ∀ x : ℝ, ∫ t in (0:ℝ)..x, (0 : LLn) t = 0 := fun x => by
      rw [intervalIntegral.integral_congr_ae (h0.mono fun t ht _ => ht)]; simp
    filter_upwards [h0] with x hx
    exact hx.trans (by rw [zero_add]; exact (e x).symm)
  add_mem' := by
    rintro p q ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    have h1 : ((p + q).fst : ℝ → ℂ) =ᵐ[volume] fun x => p.fst x + q.fst x := Lp.coeFn_add p.fst q.fst
    have h2 : ((p + q).snd : ℝ → ℂ) =ᵐ[volume] fun x => p.snd x + q.snd x := Lp.coeFn_add p.snd q.snd
    filter_upwards [h1, hc, hd] with x e1 e2 e3
    rw [e1, e2, e3, intervalIntegral.integral_congr_ae (h2.mono fun t ht _ => ht),
      intervalIntegral.integral_add (LLn.intInt _ _ _) (LLn.intInt _ _ _)]
    ring
  smul_mem' := by
    rintro a p ⟨c, hc⟩
    refine ⟨a * c, ?_⟩
    have h1 : ((a • p).fst : ℝ → ℂ) =ᵐ[volume] fun x => a * p.fst x := Lp.coeFn_smul a p.fst
    have h2 : ((a • p).snd : ℝ → ℂ) =ᵐ[volume] fun x => a * p.snd x := Lp.coeFn_smul a p.snd
    filter_upwards [h1, hc] with x e1 e2
    rw [e1, e2, intervalIntegral.integral_congr_ae (h2.mono fun t ht _ => ht), intervalIntegral.integral_const_mul]
    ring

/-- The Sobolev space `H¹(ℝ)`, with norm `(‖u‖² + ‖u'‖²)^{1/2}`. -/
abbrev H1R := H1Rsub

namespace H1R

/-- The function as an element of `L²(ℝ)`. -/
def toL : H1R →L[ℂ] LLn := (WithLp.fstL 2 ℂ LLn LLn).comp H1Rsub.subtypeL
/-- The derivative, as an element of `L²(ℝ)`. -/
def d : H1R →L[ℂ] LLn := (WithLp.sndL 2 ℂ LLn LLn).comp H1Rsub.subtypeL

theorem norm_sq (u : H1R) : ‖u‖ ^ 2 = ‖toL u‖ ^ 2 + ‖d u‖ ^ 2 := by
  have : ‖u‖ = ‖(u : WithLp 2 (LLn × LLn))‖ := rfl
  rw [this, WithLp.prod_norm_sq_eq_of_L2]; rfl

theorem ext2 {u v : H1R} (h1 : toL u = toL v) (h2 : d u = d v) : u = v := by
  apply Subtype.ext
  apply (WithLp.equiv 2 (LLn × LLn)).injective
  exact Prod.ext h1 h2

end H1R

/-- the pair of `L²` functions on the right side -/
def r2P : WithLp 2 (LLn × LLn) →L[ℂ] WithLp 2 (L2 × L2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ L2 L2).symm.toContinuousLinearMap.comp
    ((resP.comp (WithLp.fstL 2 ℂ LLn LLn)).prod (resP.comp (WithLp.sndL 2 ℂ LLn LLn)))
/-- the pair of `L²` functions on the left side -/
def r2M : WithLp 2 (LLn × LLn) →L[ℂ] WithLp 2 (L2 × L2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ L2 L2).symm.toContinuousLinearMap.comp
    ((resM.comp (WithLp.fstL 2 ℂ LLn LLn)).prod (-(resM.comp (WithLp.sndL 2 ℂ LLn LLn))))

theorem prim_resP (g : LLn) {x : ℝ} (hx : 0 ≤ x) : prim (resP g) x = ∫ t in (0:ℝ)..x, g t := by
  rw [prim_congr (resP_ae g), prim_of_nonneg _ hx]

theorem prim_resM (g : LLn) {x : ℝ} (hx : 0 ≤ x) : prim (-resM g : L2) x = ∫ t in (0:ℝ)..(-x), g t := by
  have h : ((-resM g : L2) : ℝ → ℂ) =ᵐ[μp] fun t => -g (-t) := by
    filter_upwards [Lp.coeFn_neg (resM g), resM_ae g] with t a b; rw [a, Pi.neg_apply, b]
  rw [prim_congr h, prim_of_nonneg _ hx, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg (fun t => g t), neg_zero, intervalIntegral.integral_symm, neg_neg]

/-- characterization of `H¹(ℝ)` by the two sides -/
theorem mem_H1R {p : WithLp 2 (LLn × LLn)} : p ∈ H1Rsub ↔
    ∃ (h1 : r2P p ∈ H1sub) (h2 : r2M p ∈ H1sub), H1.f ⟨_, h1⟩ 0 = H1.f ⟨_, h2⟩ 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 : (resP p.fst : ℝ → ℂ) =ᵐ[μp] fun x => c + prim (resP p.snd) x := by
      filter_upwards [resP_ae p.fst, ae_restrict_of_ae hc, ae_μp_pos] with x a b hx
      rw [a, b, prim_resP _ (le_of_lt hx)]
    have h2 : (resM p.fst : ℝ → ℂ) =ᵐ[μp] fun x => c + prim (-resM p.snd : L2) x := by
      filter_upwards [resM_ae p.fst, ae_restrict_of_ae (ae_neg hc), ae_μp_pos] with x a b hx
      rw [a, b, prim_resM _ (le_of_lt hx)]
    have m1 : r2P p ∈ H1sub := ⟨c, h1⟩
    have m2 : r2M p ∈ H1sub := ⟨c, h2⟩
    refine ⟨m1, m2, ?_⟩
    have e1 : H1.f ⟨_, m1⟩ 0 = c := by
      rw [H1.f_unique (u := ⟨_, m1⟩) (g := fun x => c + prim (resP p.snd) x)
        (continuous_const.add (prim_continuous (L2.memLp _))).continuousOn h1 0 le_rfl, prim_zero_right, add_zero]
    have e2 : H1.f ⟨_, m2⟩ 0 = c := by
      rw [H1.f_unique (u := ⟨_, m2⟩) (g := fun x => c + prim (-resM p.snd : L2) x)
        (continuous_const.add (prim_continuous (L2.memLp _))).continuousOn h2 0 le_rfl, prim_zero_right, add_zero]
    rw [e1, e2]
  · rintro ⟨m1, m2, h⟩
    refine ⟨H1.f ⟨_, m1⟩ 0, ?_⟩
    have h1 := H1.ae_eq ⟨_, m1⟩
    have h2 := H1.ae_eq ⟨_, m2⟩
    refine ae_line ?_ ?_
    · filter_upwards [resP_ae p.fst, h1, ae_μp_pos] with x a b hx
      rw [← a, ← prim_resP _ (le_of_lt hx)]
      refine Eq.trans b ?_
      rw [H1.f_zero]; rfl
    · filter_upwards [resM_ae p.fst, h2, ae_μp_pos] with x a b hx
      rw [← a, ← prim_resM _ (le_of_lt hx), h]
      refine Eq.trans b ?_
      rw [H1.f_zero]; rfl

theorem isClosed_H1R : IsClosed (H1Rsub : Set (WithLp 2 (LLn × LLn))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro p q hp hq
  have a1 := fun n => (mem_H1R.1 (hp n)).choose
  have a2 := fun n => (mem_H1R.1 (hp n)).choose_spec.choose
  have a3 := fun n => (mem_H1R.1 (hp n)).choose_spec.choose_spec
  have t1 : Tendsto (fun n => r2P (p n)) atTop (𝓝 (r2P q)) := (r2P.continuous.tendsto q).comp hq
  have t2 : Tendsto (fun n => r2M (p n)) atTop (𝓝 (r2M q)) := (r2M.continuous.tendsto q).comp hq
  have m1 : r2P q ∈ H1sub := H1.isClosed_H1.mem_of_tendsto t1 (Eventually.of_forall a1)
  have m2 : r2M q ∈ H1sub := H1.isClosed_H1.mem_of_tendsto t2 (Eventually.of_forall a2)
  have s1 : Tendsto (fun n => (⟨_, a1 n⟩ : H1)) atTop (𝓝 ⟨_, m1⟩) := tendsto_subtype_rng.2 t1
  have s2 : Tendsto (fun n => (⟨_, a2 n⟩ : H1)) atTop (𝓝 ⟨_, m2⟩) := tendsto_subtype_rng.2 t2
  have u1 := ((H1.ev 0).continuous.tendsto _).comp s1
  have u2 := ((H1.ev 0).continuous.tendsto _).comp s2
  refine mem_H1R.2 ⟨m1, m2, tendsto_nhds_unique u1 (u2.congr fun n => ?_)⟩
  exact (a3 n).symm

instance : CompleteSpace H1R := isClosed_H1R.completeSpace_coe

namespace H1R

/-- the right half of `u ∈ H¹(ℝ)` -/
def RP : H1R →L[ℂ] H1 := (r2P.comp H1Rsub.subtypeL).codRestrict H1sub fun u => (mem_H1R.1 u.2).choose
/-- the left half `x ↦ u(-x)` -/
def RM : H1R →L[ℂ] H1 := (r2M.comp H1Rsub.subtypeL).codRestrict H1sub fun u => (mem_H1R.1 u.2).choose_spec.choose

@[simp] theorem toL2_RP (u : H1R) : H1.toL2 (RP u) = resP (toL u) := rfl
@[simp] theorem d_RP (u : H1R) : H1.d (RP u) = resP (d u) := rfl
@[simp] theorem toL2_RM (u : H1R) : H1.toL2 (RM u) = resM (toL u) := rfl
@[simp] theorem d_RM (u : H1R) : H1.d (RM u) = -resM (d u) := rfl
theorem trace (u : H1R) : H1.f (RP u) 0 = H1.f (RM u) 0 := (mem_H1R.1 u.2).choose_spec.choose_spec

theorem glue (a b : H1) (h : H1.f a 0 = H1.f b 0) : ∃ u : H1R, RP u = a ∧ RM u = b := by
  obtain ⟨g, g1, g2⟩ := glueL (H1.toL2 a) (H1.toL2 b)
  obtain ⟨g', g1', g2'⟩ := glueL (H1.d a) (-H1.d b)
  have e1 : r2P (WithLp.toLp 2 (g, g')) = (a : WithLp 2 (L2 × L2)) := by
    apply (WithLp.equiv 2 (L2 × L2)).injective
    exact Prod.ext g1 g1'
  have e2 : r2M (WithLp.toLp 2 (g, g')) = (b : WithLp 2 (L2 × L2)) := by
    apply (WithLp.equiv 2 (L2 × L2)).injective
    refine Prod.ext g2 ?_
    change -resM g' = _
    rw [g2', neg_neg]; rfl
  have hm : WithLp.toLp 2 (g, g') ∈ H1Rsub := by
    refine mem_H1R.2 ⟨by rw [e1]; exact a.2, by rw [e2]; exact b.2, ?_⟩
    have q1 : (⟨r2P (WithLp.toLp 2 (g, g')), by rw [e1]; exact a.2⟩ : H1) = a := Subtype.ext e1
    have q2 : (⟨r2M (WithLp.toLp 2 (g, g')), by rw [e2]; exact b.2⟩ : H1) = b := Subtype.ext e2
    rw [q1, q2, h]
  exact ⟨⟨_, hm⟩, Subtype.ext e1, Subtype.ext e2⟩

theorem ext_sides {u v : H1R} (h1 : RP u = RP v) (h2 : RM u = RM v) : u = v := by
  apply H1R.ext2
  · exact LLn.ext2 (by rw [← toL2_RP, h1, toL2_RP]) (by rw [← toL2_RM, h2, toL2_RM])
  · refine LLn.ext2 (by rw [← d_RP, h1, d_RP]) ?_
    have : -resM (d u) = -resM (d v) := by rw [← d_RM, h2, d_RM]
    exact neg_injective this

theorem toL_injective : Function.Injective toL := fun u v h => ext_sides
  (H1.toL2_injective (by rw [toL2_RP, h, toL2_RP])) (H1.toL2_injective (by rw [toL2_RM, h, toL2_RM]))

/-- integration by parts on the line -/
theorem ibp_inner (u v : H1R) : ⟪d v, toL u⟫ + ⟪toL v, d u⟫ = 0 := by
  have h1 := H1.ibp_inner (RP u) (RP v)
  have h2 := H1.ibp_inner (RM u) (RM v)
  rw [LLn.inner_eq, LLn.inner_eq]
  simp only [toL2_RP, d_RP, toL2_RM, d_RM, inner_neg_left, inner_neg_right] at h1 h2
  rw [← trace, ← trace] at h2
  linear_combination h1 - h2

theorem norm_sides (u : H1R) : ‖u‖ ^ 2 = ‖RP u‖ ^ 2 + ‖RM u‖ ^ 2 := by
  rw [norm_sq, H1.norm_sq, H1.norm_sq, LLn.norm_sq, LLn.norm_sq]
  simp only [toL2_RP, d_RP, toL2_RM, d_RM, norm_neg]; ring

/-- If `∫ u' v̄' = ∫ g v̄` for all `v ∈ H¹(ℝ)` then `u' ∈ H¹(ℝ)` and `(u')' = -g`. -/
theorem regularity {u : H1R} {g : LLn} (h : ∀ v : H1R, ⟪d v, d u⟫ = ⟪toL v, g⟫) :
    ∃ u1 : H1R, toL u1 = d u ∧ d u1 = -g := by
  obtain ⟨a, a1, a2⟩ := Tearing.regularity (u := RP u) (g := resP g) (fun v => by
    obtain ⟨w, w1, w2⟩ := glue (v:H1) 0 (by rw [show H1.f (v:H1) 0 = 0 from v.2, H1.f_zero_apply])
    have := h w
    rw [LLn.inner_eq, LLn.inner_eq, ← d_RP, ← toL2_RP, w1, ← toL2_RM, w2] at this
    have h3 : resM (d w) = 0 := by rw [← neg_neg (resM (d w)), ← d_RM, w2, map_zero, neg_zero]
    rw [h3, map_zero, inner_zero_left, inner_zero_left, add_zero, add_zero] at this
    exact this)
  obtain ⟨b, b1, b2⟩ := Tearing.regularity (u := RM u) (g := resM g) (fun v => by
    obtain ⟨w, w1, w2⟩ := glue 0 (v:H1) (by rw [show H1.f (v:H1) 0 = 0 from v.2, H1.f_zero_apply])
    have := h w
    rw [LLn.inner_eq, LLn.inner_eq, ← d_RP, ← toL2_RP, w1, ← toL2_RM, w2, map_zero, map_zero, inner_zero_left, inner_zero_left,
      zero_add, zero_add] at this
    rw [← this, d_RM, inner_neg_right, ← w2, d_RM, inner_neg_left, neg_neg])
  -- the traces of `u'` match
  have htr : H1.f a 0 = H1.f (-b) 0 := by
    obtain ⟨w, w1, w2⟩ := glue (H1.expE one_pos) (H1.expE one_pos) rfl
    have h0 := h w
    have e1 := H1.ibp_inner a (H1.expE one_pos)
    have e2 := H1.ibp_inner b (H1.expE one_pos)
    rw [H1.expE_f one_pos le_rfl] at e1 e2
    rw [a1, a2, d_RP] at e1
    rw [b1, b2, d_RM] at e2
    have q : resM (d w) = -H1.d (H1.expE one_pos) := by rw [← w2, d_RM, neg_neg]
    rw [LLn.inner_eq, LLn.inner_eq, ← d_RP, w1, ← toL2_RP, w1, ← toL2_RM, w2, q, inner_neg_left] at h0
    simp only [mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, map_one, one_mul, inner_neg_right] at e1 e2 h0
    rw [H1.f_neg_apply]
    linear_combination e1 + e2 - h0
  obtain ⟨w, w1, w2⟩ := glue a (-b) htr
  refine ⟨w, LLn.ext2 ?_ ?_, LLn.ext2 ?_ ?_⟩
  · rw [← toL2_RP, w1, a1, d_RP]
  · rw [← toL2_RM, w2, map_neg, b1, d_RM, neg_neg]
  · rw [← d_RP, w1, a2, map_neg]
  · have : resM (d w) = -H1.d (RM w) := by rw [d_RM, neg_neg]
    rw [this, w2, map_neg, b2, neg_neg, map_neg]

end H1R

end

end Tearing
