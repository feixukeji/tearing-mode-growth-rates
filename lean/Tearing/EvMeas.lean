import Tearing.HeatO
import Tearing.ThmB

/-! # The growth rate of the frozen operators is a measurable function of time -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- `P^c_z` as a continuous function of the multiplications by `F`, `V` and of `z` -/
def PcF (k η : ℝ) (q : (L2 →L[ℂ] L2) × (L2 →L[ℂ] L2) × ℂ) : HH →L[ℂ] HH :=
  (HH.p1).adjoint.comp ((LapOp k - (H1.toL2).adjoint.comp (q.2.1.comp H1.toL2)).comp HH.p1) +
    (H1.toL2.comp HH.p1 - q.1.comp (H1.toL2.comp HH.x)).adjoint.comp (((q.2.2 / η) • (1 : L2 →L[ℂ] L2)).comp (H1.toL2.comp HH.p1 - q.1.comp (H1.toL2.comp HH.x)) + q.2.1.comp (H1.toL2.comp HH.p1)) +
    (q.2.2 ^ 2 / k ^ 2 : ℂ) • (HH.x).adjoint.comp ((LapOp k).comp HH.x)

theorem PcF_eq (P : Prof c C) (k η : ℝ) (z : ℂ) : PcOp P k η z = PcF k η (mulL P.F, mulL P.V, z) := rfl

theorem cl_comp {X Y1 Y2 Y3 : Type*} [TopologicalSpace X] [NormedAddCommGroup Y1] [NormedSpace ℂ Y1] [NormedAddCommGroup Y2] [NormedSpace ℂ Y2] [NormedAddCommGroup Y3] [NormedSpace ℂ Y3]
    {f : X → Y2 →L[ℂ] Y3} {g : X → Y1 →L[ℂ] Y2} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => (f x).comp (g x) := hf.clm_comp hg
theorem cl_smul {X Y1 Y2 : Type*} [TopologicalSpace X] [NormedAddCommGroup Y1] [NormedSpace ℂ Y1] [NormedAddCommGroup Y2] [NormedSpace ℂ Y2]
    {f : X → Y1 →L[ℂ] Y2} {g : X → ℂ} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => g x • f x := hg.smul hf
theorem cl_adj {X Y1 Y2 : Type*} [TopologicalSpace X] [NormedAddCommGroup Y1] [InnerProductSpace ℂ Y1] [CompleteSpace Y1] [NormedAddCommGroup Y2] [InnerProductSpace ℂ Y2] [CompleteSpace Y2]
    {f : X → Y1 →L[ℂ] Y2} (hf : Continuous f) : Continuous fun x => ContinuousLinearMap.adjoint (f x) := (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Y1) (F := Y2)).continuous.comp hf
theorem cl_add {X Y1 Y2 : Type*} [TopologicalSpace X] [NormedAddCommGroup Y1] [NormedSpace ℂ Y1] [NormedAddCommGroup Y2] [NormedSpace ℂ Y2]
    {f g : X → Y1 →L[ℂ] Y2} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x + g x := hf.add hg
theorem cl_sub {X Y1 Y2 : Type*} [TopologicalSpace X] [NormedAddCommGroup Y1] [NormedSpace ℂ Y1] [NormedAddCommGroup Y2] [NormedSpace ℂ Y2]
    {f g : X → Y1 →L[ℂ] Y2} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x - g x := hf.sub hg

theorem PcF_cont (k η : ℝ) : Continuous (PcF k η) := by
  have c1 : Continuous fun q : (L2 →L[ℂ] L2) × (L2 →L[ℂ] L2) × ℂ => q.1 := continuous_fst
  have c2 : Continuous fun q : (L2 →L[ℂ] L2) × (L2 →L[ℂ] L2) × ℂ => q.2.1 := continuous_snd.fst
  have c3 : Continuous fun q : (L2 →L[ℂ] L2) × (L2 →L[ℂ] L2) × ℂ => q.2.2 := continuous_snd.snd
  have w : Continuous fun q : (L2 →L[ℂ] L2) × (L2 →L[ℂ] L2) × ℂ => H1.toL2.comp HH.p1 - q.1.comp (H1.toL2.comp HH.x) := cl_sub continuous_const (cl_comp c1 continuous_const)
  exact cl_add (cl_add (cl_comp continuous_const (cl_comp (cl_sub continuous_const (cl_comp continuous_const (cl_comp c2 continuous_const))) continuous_const))
    (cl_comp (cl_adj w) (cl_add (cl_comp (cl_smul continuous_const (c3.div_const _)) w) (cl_comp c2 continuous_const))))
    (cl_smul continuous_const ((c3.pow 2).div_const _))

/-- `injective ⇒ injective nearby` for the pencils -/
theorem pencil_open (P : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) (h : z ∈ (Gc P.F P.V k η).resolventSet) :
    ∀ᶠ q in 𝓝 ((mulL P.F, mulL P.V, z) : (L2 →L[ℂ] L2) × (L2 →L[ℂ] L2) × ℂ), Function.Injective (PcF k η q) := by
  rw [Gc_resolvent_iff P hk hη hz, ← injective_iff_ker] at h
  have hb := PcOp_bij P hk hη hz h
  have hu : IsUnit (PcF k η (mulL P.F, mulL P.V, z)) := by
    rw [← PcF_eq]; exact ContinuousLinearMap.isUnit_iff_bijective.2 hb
  have := (PcF_cont k η).continuousAt.eventually (Units.isOpen.mem_nhds hu)
  filter_upwards [this] with q hq
  exact (ContinuousLinearMap.isUnit_iff_bijective.1 hq).1

namespace HypN
variable {F : ℝ → ℝ} {B : ℝ} (h : HypN F B)
include h

/-- bounds and uniform continuity of `F` and three derivatives -/
theorem unif : ∃ A : ℝ, 0 < A ∧ (∀ x, |F x| ≤ A) ∧ (∀ x, |deriv F x| ≤ A) ∧ (∀ x, |deriv (deriv F) x| ≤ A) ∧ (∀ x, |deriv (deriv (deriv F)) x| ≤ A) ∧
    UniformContinuous F ∧ UniformContinuous (deriv F) ∧ UniformContinuous (deriv (deriv F)) ∧ UniformContinuous (deriv (deriv (deriv F))) := by
  obtain ⟨c, A, hc, hc1, hA, b0, b1, b2, b3, -, -, -⟩ := h.bounds
  have hA0 : 0 < A := by linarith
  have ex1 : ∀ x : ℝ, Real.exp (-(c * |x|)) ≤ 1 := fun x => Real.exp_le_one_iff.2 (by have := mul_nonneg hc.le (abs_nonneg x); linarith)
  have b1' : ∀ x, |deriv F x| ≤ A := fun x => (b1 x).trans (mul_le_of_le_one_right hA0.le (ex1 x))
  have b2' : ∀ x, |deriv (deriv F) x| ≤ A := fun x => (b2 x).trans (mul_le_of_le_one_right hA0.le (ex1 x))
  have b3' : ∀ x, |deriv (deriv (deriv F)) x| ≤ A := fun x => (b3 x).trans (mul_le_of_le_one_right hA0.le (ex1 x))
  have uc : ∀ g g1 : ℝ → ℝ, (∀ x, HasDerivAt g (g1 x) x) → (∀ x, |g1 x| ≤ A) → UniformContinuous g := fun g g1 e1 e2 =>
    (lipschitzWith_of_nnnorm_deriv_le (C := Real.toNNReal A) (fun x => (e1 x).differentiableAt) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, (e1 x).deriv, Real.coe_toNNReal _ hA0.le]; exact e2 x).uniformContinuous
  refine ⟨A, hA0, b0, b1', b2', b3', uc F _ h.d1 b1', uc _ _ h.d2 b2', uc _ _ h.d3 b3', h.s3.uniformContinuous_of_tendsto_cocompact (x := 0) ?_⟩
  refine squeeze_zero_norm b3 ?_
  have t1 : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  have t2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_id.const_mul_atTop hc).comp t1)).const_mul A
  rw [mul_zero] at t2; exact t2

omit h in
theorem min_of_deriv {f f1 : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f1 x) x) (h0 : f 0 = 0) {e : ℝ} (hb : ∀ x, |f x| ≤ e) (hb1 : ∀ x, |f1 x| ≤ e) {x : ℝ} (hx : 0 ≤ x) :
    |f x| ≤ e * min x 1 := by
  rcases le_total x 1 with h1 | h1
  · rw [min_eq_left h1]
    have m1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (f := f) (C := e) (fun y _ => (hd y).hasDerivWithinAt) (fun y _ => hb1 y) convex_univ (mem_univ 0) (mem_univ x)
    rwa [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at m1
  · rw [min_eq_right h1, mul_one]; exact hb x

/-- `V_σ` depends continuously on `σ`, uniformly in `x` -/
theorem V_cts {c' C' s0 : ℝ} (hP : ∀ σ, 0 ≤ σ → σ ≤ s0 → ∃ P : Prof c' C', P.F = heat σ F ∧ P.F1 = heat σ (deriv F) ∧ P.V = Vof (heat σ F)) :
    ContinuousOn (fun σ => mulL (Vof (heat σ F))) (Icc 0 s0) := by
  obtain ⟨A, hA0, b0, b1, b2, b3, u0, u1, u2, u3⟩ := h.unif
  intro a ha
  obtain ⟨Pa, qa1, qa2, qa3⟩ := hP a ha.1 ha.2
  have hc' := Pa.c_pos; have hC' := Pa.C_pos
  rw [Metric.continuousWithinAt_iff']; intro ε hε
  set e := ε * c' / (2 * (1 + C')) with he
  have he0 : 0 < e := by positivity
  obtain ⟨d0, hd0, g0⟩ := heat_unif u0 b0 he0
  obtain ⟨d1, hd1, g1⟩ := heat_unif u1 b1 he0
  obtain ⟨d2, hd2, g2⟩ := heat_unif u2 b2 he0
  obtain ⟨d3, hd3, g3⟩ := heat_unif u3 b3 he0
  have hs := fun d (hd : 0 < d) => eventually_nhdsWithin_of_eventually_nhds (s := Icc 0 s0) (Metric.continuousAt_iff'.1 (sqrt2_cont.continuousAt (x := a)) d hd)
  filter_upwards [hs d0 hd0, hs d1 hd1, hs d2 hd2, hs d3 hd3, self_mem_nhdsWithin] with b k0 k1 k2 k3 hb
  simp only [mem_setOf_eq, Real.dist_eq] at k0 k1 k2 k3
  obtain ⟨Pb, qb1, qb2, qb3⟩ := hP b hb.1 hb.2
  have z0 : ∀ σ, heat σ F 0 = 0 := fun σ => by have := heat_odd h.odd σ 0; rw [neg_zero] at this; linarith
  have z2 : ∀ σ, heat σ (deriv (deriv F)) 0 = 0 := fun σ => by have := heat_odd h.odd2 σ 0; rw [neg_zero] at this; linarith
  have m0 : ∀ x, 0 ≤ x → |heat b F x - heat a F x| ≤ e * min x 1 := fun x hx =>
    min_of_deriv (fun x => (heat_dx h.d1 u1.continuous b0 b1 b x).sub (heat_dx h.d1 u1.continuous b0 b1 a x)) (by simp [z0]) (g0 b a k0.le) (g1 b a k1.le) hx
  have m2 : ∀ x, 0 ≤ x → |heat b (deriv (deriv F)) x - heat a (deriv (deriv F)) x| ≤ e * min x 1 := fun x hx =>
    min_of_deriv (fun x => (heat_dx h.d3 u3.continuous b2 b3 b x).sub (heat_dx h.d3 u3.continuous b2 b3 a x)) (by simp [z2]) (g2 b a k2.le) (g3 b a k3.le) hx
  have vF : ∀ σ (P : Prof c' C'), P.F = heat σ F → P.F1 = heat σ (deriv F) → ∀ x > 0, P.V x * heat σ F x = -heat σ (deriv (deriv F)) x := fun σ P w1 w2 x hx => by
    have := (P.hF1 x hx).unique (w2 ▸ heat_dx h.d2 u2.continuous b1 b2 σ x); rw [w1] at this; linarith
  have bV : ∀ x > 0, |Pb.V x + (-1 : ℝ) * Pa.V x| ≤ ε / 2 := fun x hx => by
    have hm : 0 < min x 1 := lt_min hx one_pos
    have p1 := vF b Pb qb1 qb2 x hx; have p2 := vF a Pa qa1 qa2 x hx
    have fb : c' * min x 1 ≤ heat b F x := by rw [← qb1]; exact Pb.F_ge x hx.le
    have fb0 : 0 < heat b F x := lt_of_lt_of_le (by positivity) fb
    have key : (Pb.V x + (-1 : ℝ) * Pa.V x) * heat b F x = -(heat b (deriv (deriv F)) x - heat a (deriv (deriv F)) x) - Pa.V x * (heat b F x - heat a F x) := by linear_combination p1 - p2
    have : |Pb.V x + (-1 : ℝ) * Pa.V x| * heat b F x ≤ (1 + C') * (e * min x 1) := by
      rw [← abs_of_pos fb0, ← abs_mul, key]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_mul]
      have := mul_le_mul (Pa.V_le hx.le) (m0 x hx.le) (abs_nonneg _) hC'.le
      linarith [m2 x hx.le]
    have h3 : |Pb.V x + (-1 : ℝ) * Pa.V x| * (c' * min x 1) ≤ (1 + C') * (e * min x 1) := (mul_le_mul_of_nonneg_left fb (abs_nonneg _)).trans this
    have h4 : (1 + C') * (e * min x 1) = ε / 2 * (c' * min x 1) := by rw [he]; field_simp
    rw [h4] at h3
    exact le_of_mul_le_mul_right h3 (by positivity)
  have e1 : mulL (Vof (heat b F)) - mulL (Vof (heat a F)) = mulL (fun x => Pb.V x + (-1 : ℝ) * Pa.V x) := by
    rw [mulL_lin Pb.bddV Pa.bddV, qb3, qa3, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, sub_eq_add_neg]
  rw [dist_eq_norm, e1]
  exact lt_of_le_of_lt (mulL_norm (Pb.bddV.lin Pa.bddV _) (half_pos hε).le bV) (half_lt_self hε)

/-- the growth rate of the frozen operators is integrable on the time window -/
theorem growth_int {c' C' s0 : ℝ} (hP : ∀ σ, 0 ≤ σ → σ ≤ s0 → ∃ P : Prof c' C', P.F = heat σ F ∧ P.F1 = heat σ (deriv F) ∧ P.V = Vof (heat σ F))
    {k η T : ℝ} (hk : 0 < k) (hη : 0 < η) (hT : 0 ≤ T) (hηT : η * T ≤ s0) :
    IntervalIntegrable (fun t => growth (Gc (heat (η * t) F) (Vof (heat (η * t) F)) k η)) volume 0 T := by
  set g : ℝ → ℝ := fun t => growth (Gc (heat (η * t) F) (Vof (heat (η * t) F)) k η) with hg
  have hs : ∀ t ∈ Icc 0 T, η * t ∈ Icc 0 s0 := fun t ht => ⟨mul_nonneg hη.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hη.le).trans hηT⟩
  have hP' : ∀ t ∈ Icc 0 T, ∃ P : Prof c' C', P.F = heat (η * t) F ∧ P.V = Vof (heat (η * t) F) := fun t ht => by
    obtain ⟨P, a, b, d⟩ := hP _ (hs t ht).1 (hs t ht).2; exact ⟨P, a, d⟩
  set R := 4 * C' ^ 2 / c' * k with hR
  have zb : ∀ t ∈ Icc 0 T, ∀ z : ℂ, 0 < z.re → z ∉ (Gc (heat (η * t) F) (Vof (heat (η * t) F)) k η).resolventSet → ‖z‖ ≤ R := fun t ht z hz hzr => by
    obtain ⟨P, a, b⟩ := hP' t ht; rw [← b, ← a] at hzr; exact z_le_k P hk hη hz hzr
  have g0 : ∀ t, 0 ≤ g t := fun t => Real.sSup_nonneg (by rintro x ⟨z, -, hz, rfl⟩; exact hz.le)
  have gR : ∀ t ∈ Icc 0 T, g t ≤ R := fun t ht => by
    obtain ⟨P, a, b⟩ := hP' t ht
    have := growth_c_le P hk hη; rw [a, b] at this; exact this
  obtain ⟨A, hA0, b0, b1, b2, b3, u0, u1, u2, u3⟩ := h.unif
  have q1 : ContinuousOn (fun t => mulL (heat (η * t) F)) (Icc 0 T) := ((heat_mulL_cont u0 b0).comp (by fun_prop : Continuous fun t : ℝ => η * t)).continuousOn
  have q2 : ContinuousOn (fun t => mulL (Vof (heat (η * t) F))) (Icc 0 T) := (h.V_cts hP).comp (by fun_prop : Continuous fun t : ℝ => η * t).continuousOn hs
  -- superlevel sets are closed
  have cl : ∀ a, 0 < a → IsClosed (Icc 0 T ∩ {t | a ≤ g t}) := fun a ha => by
    refine IsSeqClosed.isClosed fun x t hx hxt => ?_
    have htT : t ∈ Icc 0 T := isClosed_Icc.mem_of_tendsto hxt (Eventually.of_forall fun n => (hx n).1)
    have hz : ∀ n : ℕ, ∃ z : ℂ, z ∉ (Gc (heat (η * x n) F) (Vof (heat (η * x n) F)) k η).resolventSet ∧ 0 < z.re ∧ a - 1 / ((n:ℝ) + 1) < z.re := fun n => by
      have h1 : a ≤ g (x n) := (hx n).2
      have hne : {r | ∃ z : ℂ, z ∉ (Gc (heat (η * x n) F) (Vof (heat (η * x n) F)) k η).resolventSet ∧ 0 < z.re ∧ z.re = r}.Nonempty := by
        by_contra hcon; rw [not_nonempty_iff_eq_empty] at hcon
        have : g (x n) = 0 := by simp only [hg, growth]; rw [hcon, Real.sSup_empty]
        linarith
      have hpos : 0 < 1 / ((n:ℝ) + 1) := by positivity
      obtain ⟨r, ⟨z, z1, z2, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne (show a - 1 / ((n:ℝ) + 1) < _ from lt_of_lt_of_le (by linarith) h1)
      exact ⟨z, z1, z2, hr⟩
    choose z z1 z2 z3 using hz
    obtain ⟨w, -, φ, hφ, hw⟩ := (isCompact_closedBall (0:ℂ) R).tendsto_subseq (fun n => by rw [mem_closedBall_zero_iff]; exact zb _ (hx n).1 _ (z2 n) (z1 n))
    have hφ' := hφ.tendsto_atTop
    have hwre : a ≤ w.re := by
      have t1 : Tendsto (fun n : ℕ => a - 1 / ((n:ℝ) + 1)) atTop (𝓝 (a - 0)) := tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at t1
      exact le_of_tendsto_of_tendsto (t1.comp hφ') ((Complex.continuous_re.tendsto w).comp hw) (Eventually.of_forall fun n => (z3 _).le)
    refine ⟨htT, ?_⟩
    obtain ⟨P, p1, p2⟩ := hP' t htT
    have hwr : w ∉ (Gc (heat (η * t) F) (Vof (heat (η * t) F)) k η).resolventSet := fun hcon => by
      rw [← p2, ← p1] at hcon
      have h1 := pencil_open P hk hη (ha.trans_le hwre) hcon
      rw [p1, p2] at h1
      have t0 : Tendsto (x ∘ φ) atTop (𝓝[Icc 0 T] t) := tendsto_nhdsWithin_iff.2 ⟨hxt.comp hφ', Eventually.of_forall fun n => (hx _).1⟩
      have t1 := ((q1 t htT).tendsto.comp t0).prodMk_nhds (((q2 t htT).tendsto.comp t0).prodMk_nhds hw)
      obtain ⟨n, hn⟩ := (t1.eventually h1).exists
      obtain ⟨Pn, r1, r2⟩ := hP' _ (hx (φ n)).1
      refine z1 (φ n) ?_
      have h2 := (Gc_resolvent_iff Pn hk hη (z2 (φ n))).2 ((injective_iff_ker _).1 (by rw [PcF_eq, r1, r2]; exact hn))
      rwa [r1, r2] at h2
    refine hwre.trans (le_csSup ⟨R, ?_⟩ ⟨w, hwr, ha.trans_le hwre, rfl⟩)
    rintro r ⟨z, y1, y2, rfl⟩; exact (Complex.re_le_norm z).trans (zb t htT z y2 y1)
  have hm : Measurable (indicator (Icc 0 T) g) := by
    refine measurable_of_Ici fun a => ?_
    rcases le_or_gt a 0 with ha | ha
    · have : indicator (Icc 0 T) g ⁻¹' Ici a = univ := eq_univ_of_forall fun t => ha.trans (indicator_nonneg (fun t _ => g0 t) t)
      rw [this]; exact MeasurableSet.univ
    · have : indicator (Icc 0 T) g ⁻¹' Ici a = Icc 0 T ∩ {t | a ≤ g t} := by
        ext t; by_cases ht : t ∈ Icc 0 T
        · simp only [mem_preimage, indicator_of_mem ht, mem_Ici, mem_inter_iff, ht, true_and, mem_setOf_eq]
        · simp only [mem_preimage, indicator_of_notMem ht, mem_Ici, mem_inter_iff, ht, false_and, iff_false, not_le]; exact ha
      rw [this]; exact (cl a ha).measurableSet
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have hms : AEStronglyMeasurable g (volume.restrict (Icc 0 T)) := (aestronglyMeasurable_indicator_iff measurableSet_Icc).1 hm.aestronglyMeasurable
  refine (integrable_const R : Integrable (fun _ : ℝ => R) (volume.restrict (Icc 0 T))).mono' hms ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (g0 t)]; exact gR t ht

end HypN

end

end Tearing
