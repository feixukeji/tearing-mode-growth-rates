import Tearing.SupE
import Tearing.LWc3

/-! # Lemma 4.1: the function `G_k` -/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Tearing

noncomputable section

variable {c C : ℝ}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem intI_congr {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ uIoc a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x :=
  intervalIntegral.integral_congr_ae (Eventually.of_forall h)

/-- two functions glued at `x = 1` -/
def gluo (u v : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ 1 then u x else v x

theorem gluo_mem {u v : ℝ → ℝ} (hu : Continuous u) (hv : MemLp (fun x => (v x : ℂ)) 2 (volume.restrict (Ioi 1))) :
    MemLp (fun x => ((gluo u v x : ℝ) : ℂ)) 2 μp := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun x => (u x : ℂ)) (s := Icc 0 1) (Complex.continuous_ofReal.comp hu).continuousOn
  have h1 : MemLp ((Ioc (0:ℝ) 1).indicator fun x => (u x : ℂ)) 2 μp := memLp_indicator_of_bdd (Complex.continuous_ofReal.comp hu).aestronglyMeasurable
    fun x hx => hM x ⟨hx.1.le, hx.2⟩
  have h2 : MemLp ((Ioi (1:ℝ)).indicator fun x => (v x : ℂ)) 2 μp := by
    rw [memLp_indicator_iff_restrict (μ := μp) (s := Ioi (1:ℝ)) measurableSet_Ioi.nullMeasurableSet, Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi zero_le_one)]
    exact hv
  refine (h1.add h2).ae_eq ?_
  filter_upwards [ae_μp_pos] with x hx
  rw [Pi.add_apply]
  unfold gluo
  rcases le_or_gt x 1 with h | h
  · rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx, h⟩), indicator_of_notMem (by simpa using h), if_pos h, add_zero]
  · rw [indicator_of_notMem (fun h' : x ∈ Ioc (0:ℝ) 1 => not_le.2 h h'.2), indicator_of_mem (show x ∈ Ioi (1:ℝ) from h), if_neg (not_le.2 h), zero_add]

/-- the glued function as an element of `H¹` -/
theorem gluo_H1 {u u1 v v1 : ℝ → ℝ} (hu : Continuous u) (hu1 : Continuous u1) (hd : ∀ x > 0, HasDerivAt u (u1 x) x)
    (hvc : ContinuousOn v (Ici 1)) (hv1c : ContinuousOn v1 (Ici 1)) (hvd : ∀ x > 1, HasDerivAt v (v1 x) x) (h1 : u 1 = v 1)
    (hv : MemLp (fun x => (v x : ℂ)) 2 (volume.restrict (Ioi 1))) (hv1 : MemLp (fun x => (v1 x : ℂ)) 2 (volume.restrict (Ioi 1))) :
    ∃ G : H1, (∀ x, 0 ≤ x → H1.f G x = ((gluo u v x : ℝ) : ℂ)) ∧ (H1.d G : ℝ → ℂ) =ᵐ[μp] fun x => ((gluo u1 v1 x : ℝ) : ℂ) := by
  have hgi : ∀ x, 0 ≤ x → x ≤ 1 → IntervalIntegrable (gluo u1 v1) volume 0 x ∧ ∫ t in (0:ℝ)..x, gluo u1 v1 t = u x - u 0 := fun x hx hx1 => by
    have e : ∀ t ∈ uIoc 0 x, u1 t = gluo u1 v1 t := fun t ht => by rw [uIoc_of_le hx] at ht; rw [gluo, if_pos (ht.2.trans hx1)]
    refine ⟨(hu1.intervalIntegrable 0 x).congr e, ?_⟩
    rw [← intI_congr e]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hu.continuousOn (fun t ht => hd t ht.1) (hu1.intervalIntegrable 0 x)
  have hprim : ∀ x > 0, gluo u v x = gluo u v 0 + ∫ t in (0:ℝ)..x, gluo u1 v1 t := fun x hx => by
    have g0 : gluo u v 0 = u 0 := by rw [gluo, if_pos zero_le_one]
    rcases le_or_gt x 1 with h | h
    · rw [(hgi x hx.le h).2, g0, gluo, if_pos h]; ring
    · have e : ∀ t ∈ uIoc 1 x, v1 t = gluo u1 v1 t := fun t ht => by rw [uIoc_of_le h.le] at ht; rw [gluo, if_neg (not_le.2 ht.1)]
      have i2 : IntervalIntegrable v1 volume 1 x := ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h.le]; exact hv1c.mono Icc_subset_Ici_self)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hgi 1 zero_le_one le_rfl).1 (i2.congr e), (hgi 1 zero_le_one le_rfl).2,
        ← intI_congr e, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le (hvc.mono Icc_subset_Ici_self) (fun t ht => hvd t ht.1) i2,
        g0, gluo, if_neg (not_le.2 h), h1]; ring
  have hcont : ContinuousOn (gluo u v) (Ici 0) := by
    have : ContinuousOn (gluo u v) (Iic 1 ∪ Ici 1) := by
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
      · exact hu.continuousOn.congr fun x hx => by rw [gluo, if_pos (mem_Iic.1 hx)]
      · refine hvc.congr fun x hx => ?_
        rcases (mem_Ici.1 hx).eq_or_lt with h | h
        · rw [gluo, if_pos h.symm.le, ← h, h1]
        · rw [gluo, if_neg (not_le.2 h)]
    exact this.mono fun x _ => by rcases le_total x 1 with h | h; exacts [Or.inl h, Or.inr h]
  refine ⟨H1.mk (fun x => ((gluo u v x : ℝ) : ℂ)) (fun x => ((gluo u1 v1 x : ℝ) : ℂ)) (gluo_mem hu hv) (gluo_mem hu1 hv1) fun x hx => ?_, fun x hx => ?_, H1.mk_d⟩
  · rw [intervalIntegral.integral_ofReal, hprim x hx]; push_cast; rfl
  · exact H1.mk_f (Complex.continuous_ofReal.comp_continuousOn hcont) hx

/-- `Q(u,v)` as an integral -/
theorem Qs_intE (P : Prof c C) (k : ℝ) (u v : H1) : Integrable (fun x => H1.d u x * conj (H1.d v x) + ((k ^ 2 - P.V x : ℝ) : ℂ) * (H1.f u x * conj (H1.f v x))) μp ∧
    Qs P k u v = ∫ x in Ioi (0:ℝ), (H1.d u x * conj (H1.d v x) + ((k ^ 2 - P.V x : ℝ) : ℂ) * (H1.f u x * conj (H1.f v x))) := by
  have i1 : Integrable (fun x => H1.d u x * conj (H1.d v x)) μp := (L2.memLp _).integrable_mul (H1.memLp_conj (L2.memLp _))
  have i2 : Integrable (fun x => H1.f u x * conj (H1.f v x)) μp := (H1.f_memLp u).integrable_mul (H1.memLp_conj (H1.f_memLp v))
  obtain ⟨M, hM⟩ := P.bddV.bdd
  have i3 : Integrable (fun x => (P.V x : ℂ) * (H1.f u x * conj (H1.f v x))) μp := i2.bdd_mul (c := M) (Complex.continuous_ofReal.comp_aestronglyMeasurable P.bddV.meas)
    (ae_μp fun x hx => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hM x hx)
  have e : (fun x => H1.d u x * conj (H1.d v x) + ((k ^ 2 - P.V x : ℝ) : ℂ) * (H1.f u x * conj (H1.f v x))) =
      fun x => H1.d u x * conj (H1.d v x) + ((k:ℂ) ^ 2 * (H1.f u x * conj (H1.f v x)) - (P.V x : ℂ) * (H1.f u x * conj (H1.f v x))) := by
    funext x; push_cast; ring
  rw [e]
  refine ⟨i1.add ((i2.const_mul _).sub i3), ?_⟩
  have g1 := integral_add i1 ((i2.const_mul ((k:ℂ) ^ 2)).sub i3)
  have g2 := integral_sub (i2.const_mul ((k:ℂ) ^ 2)) i3
  refine Eq.trans ?_ (g1.trans (congrArg _ g2)).symm
  rw [Qs, ipk, mulL_add_inner P.bddV, L2.inner_eq, L2.inner_eq, integral_const_mul, add_sub_assoc]
  have a1 : (∫ x in Ioi (0:ℝ), H1.toL2 u x * conj (H1.toL2 v x)) = ∫ x in Ioi (0:ℝ), H1.f u x * conj (H1.f v x) :=
    integral_congr_ae (by filter_upwards [H1.ae_eq u, H1.ae_eq v] with x a b; rw [a, b])
  have a2 : (∫ x in Ioi (0:ℝ), (P.V x : ℂ) * (H1.toL2 u x * conj (H1.toL2 v x))) = ∫ x in Ioi (0:ℝ), (P.V x : ℂ) * (H1.f u x * conj (H1.f v x)) :=
    integral_congr_ae (by filter_upwards [H1.ae_eq u, H1.ae_eq v] with x a b; rw [a, b])
  rw [a1, a2]

/-- `f_k(1)`-normalisation of the outer part of `G_k` -/
def mGk (P : Prof c C) (k : ℝ) : ℝ := P.F 1 / (P.b * P.er k 1)

/-- the function `G_k` of the paper: `F/b` on `[0,1]`, `F(1) f_k(x)/(b f_k(1))` for `x > 1`
(`f_k = f_k(0) e_k`) -/
def Gkf (P : Prof c C) (k : ℝ) : ℝ → ℝ := gluo (fun x => P.F x / P.b) (fun x => P.F 1 * P.er k x / (P.b * P.er k 1))

theorem mem_rest {f : ℝ → ℂ} (h : MemLp f 2 μp) : MemLp f 2 (volume.restrict (Ioi 1)) :=
  h.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)

theorem er_mem (P : Prof c C) {k : ℝ} (hk : 0 < k) : MemLp (fun x => (P.er k x : ℂ)) 2 μp :=
  (H1.f_memLp (P.e k)).ae_eq (ae_μp fun x hx => P.f_e hk (le_of_lt hx))
theorem er1_mem (P : Prof c C) {k : ℝ} (hk : 0 < k) : MemLp (fun x => (P.er1 k x : ℂ)) 2 μp :=
  (H1.f_memLp (P.e1 k)).ae_eq (ae_μp fun x hx => P.f_e1 hk (le_of_lt hx))

theorem exists_Gk (P : Prof c C) {k : ℝ} (hk : 0 < k) : ∃ G : H1, (∀ x, 0 ≤ x → H1.f G x = ((Gkf P k x : ℝ) : ℂ)) ∧
    (H1.d G : ℝ → ℂ) =ᵐ[μp] fun x => ((gluo (fun x => P.F1 x / P.b) (fun x => P.F 1 * P.er1 k x / (P.b * P.er k 1)) x : ℝ) : ℂ) := by
  have hb := P.b_pos; have he := P.er_pos hk (zero_le_one)
  refine gluo_H1 (P.F_cont.div_const _) (P.F1_cont.div_const _) (fun x hx => (P.hF x hx).div_const _)
    ((continuous_const.mul (P.er_cont k)).div_const _).continuousOn ((continuous_const.mul (P.er1_cont k)).div_const _).continuousOn
    (fun x hx => ((P.er_deriv hk (zero_lt_one.trans hx)).const_mul _).div_const _) (show P.F 1 / P.b = P.F 1 * P.er k 1 / (P.b * P.er k 1) by field_simp) (mem_rest ?_) (mem_rest ?_)
  · exact ((er_mem P hk).const_mul ((P.F 1 / (P.b * P.er k 1) : ℝ) : ℂ)).ae_eq (Eventually.of_forall fun x => by push_cast; ring)
  · exact ((er1_mem P hk).const_mul ((P.F 1 / (P.b * P.er k 1) : ℝ) : ℂ)).ae_eq (Eventually.of_forall fun x => by push_cast; ring)

/-- `G_k` as an element of `H¹` -/
def Gk (P : Prof c C) {k : ℝ} (hk : 0 < k) : H1 := (exists_Gk P hk).choose
theorem Gk_f (P : Prof c C) {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) : H1.f (Gk P hk) x = ((Gkf P k x : ℝ) : ℂ) := (exists_Gk P hk).choose_spec.1 x hx
theorem Gk_d (P : Prof c C) {k : ℝ} (hk : 0 < k) : (H1.d (Gk P hk) : ℝ → ℂ) =ᵐ[μp] fun x =>
    ((gluo (fun x => P.F1 x / P.b) (fun x => P.F 1 * P.er1 k x / (P.b * P.er k 1)) x : ℝ) : ℂ) := (exists_Gk P hk).choose_spec.2

/-- the jump of `G_k'` at `x = 1` -/
def jG (P : Prof c C) (k : ℝ) : ℝ := P.F1 1 / P.b - mGk P k * P.er1 k 1

/-- `Q(G_k, v)` for every `v ∈ H¹` -/
theorem Qs_Gk (P : Prof c C) {k : ℝ} (hk : 0 < k) (v : H1) :
    Qs P k (Gk P hk) v = -conj (H1.f v 0) + (jG P k : ℂ) * conj (H1.f v 1) + (k:ℂ) ^ 2 * ∫ x in (0:ℝ)..1, ((P.F x / P.b : ℝ) : ℂ) * conj (H1.f v x) := by
  have hb := P.b_pos; have he := P.er_pos hk (zero_le_one)
  set m := mGk P k with hm
  set w : H1 := Gk P hk - (m : ℂ) • P.e k with hw
  have e0 : Gk P hk = (m : ℂ) • P.e k + w := by rw [hw]; abel
  have wf : ∀ x, 0 ≤ x → H1.f w x = if x ≤ 1 then ((P.F x / P.b - m * P.er k x : ℝ) : ℂ) else 0 := fun x hx => by
    rw [hw, H1.f_sub, H1.f_smul, Gk_f P hk hx, P.f_e hk hx, Gkf, gluo]
    split_ifs with h
    · push_cast; ring
    · rw [hm, mGk]; push_cast; ring
  have wd : (H1.d w : ℝ → ℂ) =ᵐ[μp] fun x => if x ≤ 1 then ((P.F1 x / P.b - m * P.er1 k x : ℝ) : ℂ) else 0 := by
    have a1 : (H1.d w : ℝ → ℂ) =ᵐ[μp] fun x => H1.d (Gk P hk) x - (m:ℂ) * H1.d (P.e k) x := by
      rw [hw, map_sub, map_smul]
      filter_upwards [Lp.coeFn_sub (H1.d (Gk P hk)) ((m:ℂ) • H1.d (P.e k)), Lp.coeFn_smul (m:ℂ) (H1.d (P.e k))] with x a b
      rw [a, Pi.sub_apply, b, Pi.smul_apply, smul_eq_mul]
    filter_upwards [a1, Gk_d P hk, P.d_e hk] with x a b d
    rw [a, b, d, gluo]
    split_ifs with h
    · push_cast; ring
    · rw [hm, mGk]; push_cast; ring
  rw [e0, Qs_add_left, Qs_smul_left, Qs_e P hk]
  have h1 : Qs P k w v = ∫ x in (0:ℝ)..1, (((P.F1 x / P.b - m * P.er1 k x : ℝ) : ℂ) * conj (H1.d v x) +
      ((k ^ 2 - P.V x : ℝ) : ℂ) * (((P.F x / P.b - m * P.er k x : ℝ) : ℂ) * conj (H1.f v x))) := by
    rw [(Qs_intE P k w v).2, intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    have wd' := (ae_restrict_iff' measurableSet_Ioi).1 wd
    refine integral_congr_ae ?_
    filter_upwards [wd'] with x hx
    by_cases h0 : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from h0), hx h0, wf x h0.le]
      by_cases h : x ≤ 1
      · rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨h0, h⟩), if_pos h, if_pos h]
      · rw [indicator_of_notMem (fun h' : x ∈ Ioc (0:ℝ) 1 => h h'.2), if_neg h, if_neg h]; ring
    · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from h0), indicator_of_notMem (fun h' : x ∈ Ioc (0:ℝ) 1 => h0 h'.1)]
  have cU : Continuous fun x => ((P.F1 x / P.b - m * P.er1 k x : ℝ) : ℂ) := Complex.continuous_ofReal.comp ((P.F1_cont.div_const _).sub (continuous_const.mul (P.er1_cont k)))
  have cu : Continuous fun x => ((-(P.V x * P.F x) / P.b - m * ((k ^ 2 - P.V x) * P.er k x) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (((P.V_cont.mul P.F_cont).neg.div_const _).sub (continuous_const.mul ((continuous_const.sub P.V_cont).mul (P.er_cont k))))
  have cf : Continuous fun x => conj (H1.f v x) := Complex.continuous_conj.comp (H1.f_continuous v)
  have h2 := ftc_mul (U := fun x => ((P.F1 x / P.b - m * P.er1 k x : ℝ) : ℂ)) (V := fun x => conj (H1.f v x))
    (u := fun x => ((-(P.V x * P.F x) / P.b - m * ((k ^ 2 - P.V x) * P.er k x) : ℝ) : ℂ)) (v := fun x => conj (H1.d v x)) (zero_le_one' ℝ)
    (fun x hx => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 cU.continuousOn (fun t ht => ?_) (cu.intervalIntegrable _ _)]; · ring
      exact (((P.hF1 t ht.1).div_const _).sub ((P.er1_deriv hk ht.1).const_mul _)).ofReal_comp)
    (fun x hx => by
      rw [H1.f_eq_int v hx.1, map_add, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1, integral_conj])
    (cu.intervalIntegrable _ _) (intInt_conj (L2.intInt _ le_rfl zero_le_one))
  have h3 : Qs P k w v = (∫ x in (0:ℝ)..1, (((-(P.V x * P.F x) / P.b - m * ((k ^ 2 - P.V x) * P.er k x) : ℝ) : ℂ) * conj (H1.f v x) +
      ((P.F1 x / P.b - m * P.er1 k x : ℝ) : ℂ) * conj (H1.d v x))) + (k:ℂ) ^ 2 * ∫ x in (0:ℝ)..1, ((P.F x / P.b : ℝ) : ℂ) * conj (H1.f v x) := by
    rw [h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      push_cast; ring
    · exact ((cu.mul cf).intervalIntegrable _ _).add ((intInt_conj (L2.intInt _ le_rfl zero_le_one)).continuousOn_mul cU.continuousOn)
    · exact (continuous_const.mul ((Complex.continuous_ofReal.comp (P.F_cont.div_const _)).mul cf)).intervalIntegrable _ _
  rw [h3, ← h2, jG, P.F1_0, P.er1_zero]
  have hbc : (P.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  push_cast; field_simp; ring

/-- `Q(G_k, v)` in terms of `f_k`: the jump is `k²/(b f_k(1)) ∫_1^∞ f_k F` -/
theorem jG_eq (P : Prof c C) {k : ℝ} (hk : 0 < k) : jG P k = k ^ 2 / (P.b * P.er k 1) * ∫ x in Ioi (1:ℝ), P.er k x * P.F x := by
  have hb := P.b_pos; have he := P.er_pos hk (zero_le_one)
  obtain ⟨i1, e1⟩ := P.erF_int hk
  have h1 := P.wronskian hk zero_le_one
  have h2 := intervalIntegral.integral_interval_add_Ioi i1 (i1.mono_set (Ioi_subset_Ioi zero_le_one))
  have h3 : k ^ 2 * ∫ x in Ioi (1:ℝ), P.er k x * P.F x = P.er k 1 * P.F1 1 - P.er1 k 1 * P.F 1 := by
    rw [← h2] at e1; linarith
  rw [jG, mGk, div_mul_eq_mul_div (k ^ 2), h3]; field_simp

/-- `J_k = Q(G_k)` -/
theorem Qr_Gk (P : Prof c C) {k : ℝ} (hk : 0 < k) : Qr P k (Gk P hk) = jG P k * (P.F 1 / P.b) + k ^ 2 * ∫ x in (0:ℝ)..1, (P.F x / P.b) ^ 2 := by
  have h := Qs_Gk P hk (Gk P hk)
  have g0 : H1.f (Gk P hk) 0 = 0 := by rw [Gk_f P hk le_rfl, Gkf, gluo, if_pos zero_le_one, P.F0]; simp
  have g1 : H1.f (Gk P hk) 1 = ((P.F 1 / P.b : ℝ) : ℂ) := by rw [Gk_f P hk zero_le_one, Gkf, gluo, if_pos le_rfl]
  have g2 : (∫ x in (0:ℝ)..1, ((P.F x / P.b : ℝ) : ℂ) * conj (H1.f (Gk P hk) x)) = ((∫ x in (0:ℝ)..1, (P.F x / P.b) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [Gk_f P hk hx.1, Gkf, gluo, if_pos hx.2, Complex.conj_ofReal]; push_cast; ring
  rw [Qs_self, g0, g1, g2, map_zero, neg_zero, zero_add, Complex.conj_ofReal] at h
  exact_mod_cast h

end

end Tearing
