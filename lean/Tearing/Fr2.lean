import Tearing.Fr1
import Tearing.OpsC

/-! # The spectrum of an operator given by its graph, from a Fredholm pencil -/

open Filter Topology Set Function
open scoped InnerProductSpace

namespace Tearing

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `ker (G - z)` for the operator with graph `g` -/
def kerG (g : Submodule ℂ (E × E)) (z : ℂ) : Submodule ℂ E where
  carrier := {x | (x, z • x) ∈ g}
  zero_mem' := by change ((0:E), z • (0:E)) ∈ g; rw [smul_zero]; exact g.zero_mem
  add_mem' := fun {x y} hx hy => by have := g.add_mem hx hy; simpa [smul_add] using this
  smul_mem' := fun a x hx => by have := g.smul_mem a hx; simpa [smul_smul, mul_comm] using this

/-- `ran (G - z)` for the operator with graph `g` -/
def ranG (g : Submodule ℂ (E × E)) (z : ℂ) : Submodule ℂ E where
  carrier := {y | ∃ x, (x, z • x + y) ∈ g}
  zero_mem' := ⟨0, by rw [smul_zero, add_zero]; exact g.zero_mem⟩
  add_mem' := by
    rintro y y' ⟨x, hx⟩ ⟨x', hx'⟩
    refine ⟨x + x', ?_⟩
    have := g.add_mem hx hx'
    rwa [show ((x, z • x + y) + (x', z • x' + y') : E × E) = (x + x', z • (x + x') + (y + y')) from Prod.ext rfl (by simp only [Prod.snd_add, smul_add]; abel)] at this
  smul_mem' := by
    rintro a y ⟨x, hx⟩
    refine ⟨a • x, ?_⟩
    have := g.smul_mem a hx
    rwa [show (a • (x, z • x + y) : E × E) = (a • x, z • a • x + a • y) from Prod.ext rfl (by simp only [Prod.smul_snd, smul_add, smul_comm a z])] at this

/-- `G - z` is Fredholm of index zero: `ker (G - z)` has finite dimension, `ran (G - z)` is closed, of finite codimension, and the two dimensions agree. -/
structure FredZero (g : Submodule ℂ (E × E)) (z : ℂ) : Prop where
  ker_fin : FiniteDimensional ℂ (kerG g z)
  ran_closed : IsClosed (ranG g z : Set E)
  coker_fin : FiniteDimensional ℂ (E ⧸ ranG g z)
  index_zero : Module.finrank ℂ (kerG g z) = Module.finrank ℂ (E ⧸ ranG g z)

/-- `z` has finite algebraic multiplicity: all generalised eigenvectors lie in one finite dimensional space -/
def FinAlgMult (g : Submodule ℂ (E × E)) (z : ℂ) : Prop := ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ ∀ n, genKer g z n ⊆ V

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem ranG_iff {g : Submodule ℂ (E × E)} {z : ℂ} {T : H →L[ℂ] H} {J : E ≃L[ℂ] H} {L : E →L[ℂ] H}
    (hb : ∀ x y, (x, z • x - y) ∈ g ↔ T (J x) = L y) (y : E) : y ∈ ranG g z ↔ L y ∈ T.range := by
  constructor
  · rintro ⟨x, hx⟩
    have := (hb x (-y)).1 (by rwa [sub_neg_eq_add])
    exact ⟨-(J x), by change T (-(J x)) = L y; rw [map_neg, this, map_neg, neg_neg]⟩
  · rintro ⟨U, hU⟩
    refine ⟨-J.symm U, ?_⟩
    have := (hb (-J.symm U) (-y)).2 (by
      rw [map_neg, J.apply_symm_apply, map_neg, map_neg]; exact congrArg _ hU)
    rwa [sub_neg_eq_add] at this

theorem kerG_iff {g : Submodule ℂ (E × E)} {z : ℂ} {T : H →L[ℂ] H} {J : E ≃L[ℂ] H} {L : E →L[ℂ] H}
    (hb : ∀ x y, (x, z • x - y) ∈ g ↔ T (J x) = L y) (x : E) : x ∈ kerG g z ↔ T (J x) = 0 := by
  have := hb x 0
  rwa [sub_zero, map_zero] at this

/-- `G - z` is Fredholm of index zero as soon as the pencil is -/
theorem fredZero_of {g : Submodule ℂ (E × E)} {z : ℂ} {T : H →L[ℂ] H} {J : E ≃L[ℂ] H} {L : E →L[ℂ] H}
    (hb : ∀ x y, (x, z • x - y) ∈ g ↔ T (J x) = L y) (hL : DenseRange L) (hT : T.IsFredholm) (hi : T.index = 0) : FredZero g z := by
  have f1 := hT.finite_ker
  have f2 : FiniteDimensional ℂ (H ⧸ T.range) := hT.finite_coker
  have ek : (kerG g z) = T.ker.comap (J : E →ₗ[ℂ] H) := by ext x; exact kerG_iff hb x
  have er : (ranG g z) = T.range.comap (L : E →ₗ[ℂ] H) := by ext y; exact ranG_iff hb y
  let e1 : kerG g z ≃ₗ[ℂ] T.ker := LinearEquiv.ofBijective
    ((J : E →ₗ[ℂ] H).restrict (p := kerG g z) (q := T.ker) fun x hx => (kerG_iff hb x).1 hx)
    ⟨fun x y h => Subtype.ext (J.injective (congrArg Subtype.val h)), fun U => ⟨⟨J.symm U, (kerG_iff hb _).2 (by rw [J.apply_symm_apply]; exact U.2)⟩, Subtype.ext (J.apply_symm_apply _)⟩⟩
  have hsup : (L : E →ₗ[ℂ] H).range ⊔ T.range = ⊤ := by
    have hcl : IsClosed (((L : E →ₗ[ℂ] H).range ⊔ T.range : Submodule ℂ H) : Set H) :=
      Submodule.isClosed_mono_of_finiteDimensional_quotient hT.isClosed_range le_sup_right
    have hd : Dense (((L : E →ₗ[ℂ] H).range ⊔ T.range : Submodule ℂ H) : Set H) :=
      Dense.mono (by rintro _ ⟨x, rfl⟩; exact Submodule.mem_sup_left ⟨x, rfl⟩) hL
    exact SetLike.ext' (by rw [← hcl.closure_eq, hd.closure_eq]; rfl)
  let q : E →ₗ[ℂ] (H ⧸ T.range) := T.range.mkQ.comp (L : E →ₗ[ℂ] H)
  have hq : Surjective q := fun v => by
    obtain ⟨h, rfl⟩ := Submodule.mkQ_surjective _ v
    have : h ∈ (L : E →ₗ[ℂ] H).range ⊔ T.range := by rw [hsup]; trivial
    obtain ⟨_, ⟨x, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 this
    refine ⟨x, ?_⟩
    rw [map_add, (Submodule.Quotient.mk_eq_zero _).2 hr |> (show T.range.mkQ r = 0 from ·), add_zero]; rfl
  have hqk : LinearMap.ker q = ranG g z := by rw [er, LinearMap.ker_comp, Submodule.ker_mkQ]
  let e2 : (E ⧸ ranG g z) ≃ₗ[ℂ] (H ⧸ T.range) := (Submodule.quotEquivOfEq _ _ hqk.symm).trans (q.quotKerEquivOfSurjective hq)
  refine ⟨e1.symm.finiteDimensional, ?_, e2.symm.finiteDimensional, ?_⟩
  · rw [er]; exact hT.isClosed_range.preimage L.continuous
  · rw [e1.finrank_eq, e2.finrank_eq]
    rw [LinearMap.index_eq_finrank_sub, sub_eq_zero] at hi
    exact_mod_cast hi

variable [CompleteSpace E]

theorem spec_struct {g : Submodule ℂ (E × E)} {S : Set ℂ} (hSo : IsOpen S) (hSc : IsPreconnected S) {T : ℂ → H →L[ℂ] H} {J : ℂ → E ≃L[ℂ] H} {L : E →L[ℂ] H}
    (hb : ∀ z ∈ S, ∀ x y, (x, z • x - y) ∈ g ↔ T z (J z x) = L y) (hL : DenseRange L) (hT : ∀ z ∈ S, (T z).IsFredholm ∧ (T z).index = 0)
    {z0 : ℂ} (hz0 : z0 ∈ S) (h0 : ∀ᶠ w in 𝓝 z0, Injective (T w)) (h0' : Bijective (T z0)) :
    ∀ z ∈ S, (∀ᶠ w in 𝓝[≠] z, Injective (T w)) ∧ FinAlgMult g z := by
  -- the resolvent at `z0`
  let Te : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective (T z0) (LinearMap.ker_eq_bot.2 h0'.1) (LinearMap.range_eq_top.2 h0'.2)
  have hTe : ∀ x, Te x = T z0 x := fun x => rfl
  let R : E →L[ℂ] E := ((J z0).symm : H →L[ℂ] E).comp ((Te.symm : H →L[ℂ] H).comp L)
  have hR : ∀ x u, (x, z0 • x - u) ∈ g ↔ x = R u := fun x u => by
    rw [hb z0 hz0, ← hTe]
    constructor
    · intro h
      change x = (J z0).symm (Te.symm (L u))
      rw [← h, Te.symm_apply_apply, (J z0).symm_apply_apply]
    · rintro rfl
      change Te (J z0 ((J z0).symm (Te.symm (L u)))) = L u
      rw [(J z0).apply_symm_apply, Te.apply_symm_apply]
  have hinj : ∀ w ∈ S, (Injective (T w) ↔ ∀ x, (x, w • x) ∈ g → x = 0) := fun w hw => by
    rw [injective_iff_map_eq_zero]
    constructor
    · intro h x hx
      exact (J w).injective ((h _ ((kerG_iff (hb w hw) x).1 hx)).trans (map_zero _).symm)
    · intro h U hU
      have := h ((J w).symm U) ((kerG_iff (hb w hw) _).2 (by rw [(J w).apply_symm_apply]; exact hU))
      rw [← (J w).apply_symm_apply U, this, map_zero]
  let μ : ℂ → ℂ := fun w => (z0 - w)⁻¹
  -- everything at `z ≠ z0` in terms of `B = R - μ z`
  have hB : ∀ z, z ≠ z0 → ∀ x y, (x, z • x - y) ∈ g ↔ (R - μ z • 1) x = -(μ z) • R y := fun z hz x y => by
    have hd : z0 - z ≠ 0 := sub_ne_zero.2 hz.symm
    have e : z • x - y = z0 • x - (y + (z0 - z) • x) := by rw [sub_smul]; abel
    rw [e, hR]
    have e2 : (R - μ z • 1) x = R x - μ z • x := rfl
    rw [e2, map_add, map_smul]
    constructor
    · intro h
      have h' : μ z • x = μ z • R y + R x := by
        nth_rewrite 1 [h]; rw [smul_add, smul_smul, inv_mul_cancel₀ hd, one_smul]
      rw [h', neg_smul]; abel
    · intro h
      have h' : μ z • x = μ z • R y + R x := by
        rw [neg_smul, sub_eq_iff_eq_add] at h; rw [h]; abel
      have := congrArg (fun v => (z0 - z) • v) h'
      simp only [smul_add, smul_smul, μ, mul_inv_cancel₀ hd, one_smul] at this
      exact this
  have hBr : ∀ z, z ≠ z0 → ranG g z = (R - μ z • 1).range := fun z hz => by
    have hd : z0 - z ≠ 0 := sub_ne_zero.2 hz.symm
    ext y
    have key : ∀ x y, (x, z • x + y) ∈ g ↔ x = R (-y + (z0 - z) • x) := fun x y => by
      rw [← hR, show z0 • x - (-y + (z0 - z) • x) = z • x + y by rw [sub_smul]; abel]
    have hBa : ∀ v, (R - μ z • 1) ((z0 - z) • v) = (z0 - z) • R v - v := fun v => by
      change R ((z0 - z) • v) - μ z • ((z0 - z) • v) = _
      rw [map_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]
    constructor
    · rintro ⟨x, hx⟩
      rw [key] at hx
      refine ⟨(z0 - z) • (-y + (z0 - z) • x), ?_⟩
      refine (hBa _).trans ?_
      rw [← hx]; abel
    · rintro ⟨u, hu⟩
      have hu' : (z0 - z) • R (μ z • u) - μ z • u = y := by
        rw [← hBa, smul_smul, mul_inv_cancel₀ hd, one_smul]; exact hu
      refine ⟨R (μ z • u), (key _ _).2 ?_⟩
      rw [← hu']; congr 1; abel
  have hkB : ∀ z, z ≠ z0 → ∀ x, (x, z • x) ∈ g ↔ (R - μ z • 1) x = 0 := fun z hz x => by
    have := hB z hz x 0
    rwa [sub_zero, map_zero, smul_zero] at this
  have hBF : ∀ z ∈ S, z ≠ z0 → (R - μ z • 1).IsFredholm := fun z hz hne => by
    have h := fredZero_of (hb z hz) hL (hT z hz).1 (hT z hz).2
    have ek : (R - μ z • 1).ker = kerG g z := by ext x; exact (hkB z hne x).symm
    refine fred_of (by rw [ek]; exact h.ker_fin) (by rw [← hBr z hne]; exact h.ran_closed) (by rw [← hBr z hne]; exact h.coker_fin)
  have hμ : ∀ z, z ≠ z0 → Tendsto (fun w => μ w - μ z) (𝓝[≠] z) (𝓝[≠] 0) := fun z hz => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : ContinuousAt (fun w => μ w - μ z) z := ((continuousAt_const.sub continuousAt_id).inv₀ (sub_ne_zero.2 hz.symm)).sub continuousAt_const
      have := h1.tendsto; rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      intro h
      apply hw
      have h2 : μ w = μ z := sub_eq_zero.1 h
      have h3 := inv_injective h2
      exact sub_right_injective h3
  have hne : ∀ z, z ≠ z0 → ∀ᶠ w in 𝓝[≠] z, w ≠ z0 := fun z hz => nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)
  have hSn : ∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z, w ∈ S := fun z hz => nhdsWithin_le_nhds (hSo.mem_nhds hz)
  have eB : ∀ z w x, (R - μ w • 1) x = 0 ↔ (R - μ z • 1) x = (μ w - μ z) • x := fun z w x => by
    change R x - μ w • x = 0 ↔ R x - μ z • x = _
    rw [sub_smul, sub_eq_zero]
    constructor
    · intro h; rw [h]
    · intro h; exact sub_left_injective h
  -- the dichotomy
  have dich : ∀ z ∈ S, (∀ᶠ w in 𝓝[≠] z, Injective (T w)) ∨ (∀ᶠ w in 𝓝[≠] z, ¬Injective (T w)) := fun z hz => by
    rcases eq_or_ne z z0 with rfl | hzn
    · exact Or.inl (nhdsWithin_le_nhds h0)
    by_cases h : ∀ x ∈ Mr (R - μ z • 1), (R - μ z • 1) x = 0 → x = 0
    · left
      have h1 := (hμ z hzn).eventually (punct_inj (hBF z hz hzn) h).1
      filter_upwards [h1, hne z hzn, hSn z hz] with w a b d
      rw [hinj w d]
      exact fun x hx => a x ((eB z w x).1 ((hkB w b x).1 hx))
    · right
      push Not at h
      obtain ⟨x0, a1, a2, a3⟩ := h
      have h1 := ((hμ z hzn).mono_right nhdsWithin_le_nhds).eventually (punct_not_inj (hBF z hz hzn) a3 a2 a1)
      filter_upwards [h1, hne z hzn, hSn z hz] with w a b d
      rw [hinj w d]
      obtain ⟨x, hx, hx'⟩ := a
      exact fun hh => hx (hh x ((hkB w b x).2 ((eB z w x).2 hx')))
  -- connectedness
  have hop : ∀ p : ℂ → Prop, IsOpen {z | ∀ᶠ w in 𝓝[≠] z, p w} := fun p => by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hz)
    refine mem_of_superset (hVo.mem_nhds hzV) fun y hy => ?_
    rcases eq_or_ne y z with rfl | hyz
    · exact hz
    · have : V ∩ {z}ᶜ ∈ 𝓝 y := (hVo.inter isOpen_compl_singleton).mem_nhds ⟨hy, hyz⟩
      exact nhdsWithin_le_nhds (mem_of_superset this fun w hw => hV w hw.1 hw.2)
  have hall : ∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z, Injective (T w) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z1, hz1, hz1'⟩ := hcon
    obtain ⟨z, hz, h1, h2⟩ := hSc _ _ (hop fun w => Injective (T w)) (hop fun w => ¬Injective (T w)) (fun z hz => dich z hz)
      ⟨z0, hz0, nhdsWithin_le_nhds h0⟩ ⟨z1, hz1, (dich z1 hz1).resolve_left (not_eventually.2 hz1')⟩
    obtain ⟨w, hw1, hw2⟩ := (Filter.Eventually.and (show ∀ᶠ w in 𝓝[≠] z, Injective (T w) from h1) (show ∀ᶠ w in 𝓝[≠] z, ¬Injective (T w) from h2)).exists
    exact hw2 hw1
  refine fun z hz => ⟨hall z hz, ?_⟩
  rcases eq_or_ne z z0 with rfl | hzn
  · refine ⟨⊥, inferInstance, fun n => ?_⟩
    induction n with
    | zero => intro x hx; exact hx
    | succ n ih =>
      rintro x ⟨y, hy, hx⟩
      have hy0 : y = 0 := ih hy
      rw [hy0, add_zero] at hx
      exact (hinj z hz).1 h0'.1 x hx
  · have hBf := hBF z hz hzn
    have hM : ∀ x ∈ Mr (R - μ z • 1), (R - μ z • 1) x = 0 → x = 0 := by
      by_contra h
      push Not at h
      obtain ⟨x0, a1, a2, a3⟩ := h
      have h1 := ((hμ z hzn).mono_right nhdsWithin_le_nhds).eventually (punct_not_inj hBf a3 a2 a1)
      obtain ⟨w, ⟨⟨x, hx, hx'⟩, b, d⟩, e⟩ := ((h1.and ((hne z hzn).and (hSn z hz))).and (hall z hz)).exists
      exact hx ((hinj w d).1 e x ((hkB w b x).2 ((eB z w x).2 hx')))
    obtain ⟨N, hN⟩ := (punct_inj hBf hM).2
    refine ⟨((R - μ z • 1) ^ N).ker, (fred_pow hBf N).finite_ker, fun n x hx => hN n x ?_⟩
    have hcom : Commute (R - μ z • 1) R := (Commute.refl R).sub_left ((Commute.one_left R).smul_left _)
    clear hN
    induction n generalizing x with
    | zero => have : x = 0 := hx; rw [this, map_zero]
    | succ n ih =>
      obtain ⟨y, hy, hxy⟩ := hx
      have h1 := (hB z hzn x (-y)).1 (by rwa [sub_neg_eq_add])
      rw [map_neg, smul_neg, neg_smul, neg_neg] at h1
      rw [pow_succ]
      change ((R - μ z • 1) ^ n) ((R - μ z • 1) x) = 0
      rw [h1, map_smul]
      have h2 := congrArg (fun T : E →L[ℂ] E => T y) (hcom.pow_left n).eq
      have h3 : ((R - μ z • 1) ^ n) (R y) = R (((R - μ z • 1) ^ n) y) := h2
      rw [h3, ih y hy, map_zero, smul_zero]

end

end Tearing
