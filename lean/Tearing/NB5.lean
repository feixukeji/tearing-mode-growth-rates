import Tearing.NB4
import Mathlib.Analysis.Fourier.AddCircle

/-! # Plancherel on the strip `ℝ × ℝ/(2π/k)`, multiplication by `F(x)` in physical space -/

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal ComplexConjugate

namespace Tearing

noncomputable section

variable {k : ℝ}

/-- Parseval for absolutely convergent series on a period -/
theorem parseval (hk : 0 < k) {c : ℤ → ℂ} (hc : Summable fun n => ‖c n‖) {G : ℝ → ℂ}
    (hG : ∀ y, HasSum (fun n : ℤ => c n * Complex.exp (((k * n * y : ℝ) : ℂ) * Complex.I)) (G y)) :
    ∫⁻ y in Ioc 0 (2 * Real.pi / k), ‖G y‖ₑ ^ 2 = ENNReal.ofReal (2 * Real.pi / k) * ∑' n : ℤ, ‖c n‖ₑ ^ 2 := by
  have hT : 0 < 2 * Real.pi / k := by positivity
  haveI : Fact (0 < 2 * Real.pi / k) := ⟨hT⟩
  set T := 2 * Real.pi / k with hTd
  set g : C(AddCircle T, ℂ) := ⟨fun t => ∑' i : ℤ, AddCircle.fourier i t • c i, by
    refine continuous_tsum (fun i => (AddCircle.fourier i).continuous.smul continuous_const) hc fun i t => ?_
    rw [norm_smul]
    have : ‖(AddCircle.fourier i t : ℂ)‖ = 1 := by rw [AddCircle.fourier_apply, Circle.norm_coe]
    rw [this, one_mul]⟩ with hg
  have hgG : ∀ y : ℝ, g (y : AddCircle T) = G y := fun y => by
    rw [← (hG y).tsum_eq]
    change ∑' i : ℤ, AddCircle.fourier i (y : AddCircle T) • c i = _
    refine tsum_congr fun n => ?_
    rw [AddCircle.fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 2
    rw [hTd]; push_cast
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have hcoef : AddCircle.fourierCoeff (g : AddCircle T → ℂ) = c := AddCircle.fourierCoeff_tsum_fourier_smul hc
  have hm : MemLp g 2 (AddCircle.haarAddCircle (T := T)) := g.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := AddCircle.hasSum_sq_fourierCoeff (hm.toLp g)
  have h2 : ∀ n, AddCircle.fourierCoeff (hm.toLp g) n = c n := fun n => by
    rw [AddCircle.fourierCoeff_congr_ae hm.coeFn_toLp, hcoef]
  simp only [h2] at h1
  have h3 : ∫ t, ‖(hm.toLp g : AddCircle T → ℂ) t‖ ^ 2 ∂(AddCircle.haarAddCircle (T := T)) = T⁻¹ * ∫ y in Ioc 0 T, ‖G y‖ ^ 2 := by
    rw [integral_congr_ae (by filter_upwards [hm.coeFn_toLp] with t ht; rw [ht]), AddCircle.integral_haarAddCircle, smul_eq_mul]
    congr 1
    have := AddCircle.integral_preimage T 0 (fun t : AddCircle T => ‖g t‖ ^ 2)
    rw [zero_add] at this
    rw [← this]; simp only [hgG]
  rw [h3] at h1
  have hGc : Continuous G := by
    have : G = fun y : ℝ => g (y : AddCircle T) := funext fun y => (hgG y).symm
    rw [this]; exact g.continuous.comp (AddCircle.continuous_mk' T)
  have h4 : ∫⁻ y in Ioc 0 T, ‖G y‖ₑ ^ 2 = ENNReal.ofReal (∫ y in Ioc 0 T, ‖G y‖ ^ 2) := by
    have h := ofReal_integral_eq_lintegral_ofReal (f := fun y => ‖G y‖ ^ 2) (μ := volume.restrict (Ioc 0 T)) ((show Continuous fun y => ‖G y‖ ^ 2 from hGc.norm.pow 2).integrableOn_Ioc) (Eventually.of_forall fun _ => sq_nonneg _)
    rw [h]
    congr 1; funext y; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h5 : ∑' n : ℤ, ‖c n‖ₑ ^ 2 = ENNReal.ofReal (∑' n : ℤ, ‖c n‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h1.summable]
    refine tsum_congr fun n => ?_; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h4, h5, h1.tsum_eq, ← ENNReal.ofReal_mul hT.le]
  congr 1; field_simp

/-- **Plancherel** on the strip -/
theorem plancherel (hk : 0 < k) {f : ℝ × ℤ → ℂ} (h1 : Integrable f μZ) (h2 : MemLp f 2 μZ) :
    ∫⁻ x, ∫⁻ y in Ioc 0 (2 * Real.pi / k), ‖ev k f x y‖ₑ ^ 2 = ENNReal.ofReal (2 * Real.pi / k) * ∫⁻ p, ‖f p‖ₑ ^ 2 ∂μZ := by
  obtain ⟨i1, -⟩ := int_G h1
  have hs : Summable fun n : ℤ => ∫ ξ, ‖f (ξ, n)‖ := by
    obtain ⟨-, a⟩ := int_G (f := fun p => (‖f p‖ : ℂ)) h1.norm.ofReal
    have e : (fun n : ℤ => ((∫ ξ, ‖f (ξ, n)‖ : ℝ) : ℂ)) = fun n : ℤ => ∫ ξ, ((‖f (ξ, n)‖ : ℝ) : ℂ) := funext fun n => integral_ofReal.symm
    exact Complex.summable_ofReal.1 (by rw [e]; exact a.summable)
  have hp : ∀ x, ∫⁻ y in Ioc 0 (2 * Real.pi / k), ‖ev k f x y‖ₑ ^ 2 = ENNReal.ofReal (2 * Real.pi / k) * ∑' n : ℤ, ‖(𝓕⁻ (fun ξ => f (ξ, n)) : ℝ → ℂ) x‖ₑ ^ 2 := fun x => by
    refine parseval hk ?_ fun y => ev_sum h1 x y
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
    rw [Real.fourierInv_eq_fourier_neg]; exact Real.norm_fourier_le_integral_norm _ _
  simp_rw [hp]
  have hmeas : ∀ n : ℤ, Measurable fun x => ‖(𝓕⁻ (fun ξ => f (ξ, n)) : ℝ → ℂ) x‖ₑ ^ 2 := fun n => ((fouInv_cont (i1 n)).measurable.enorm.pow_const 2)
  rw [lintegral_const_mul _ (Measurable.tsum hmeas), lintegral_tsum fun n => (hmeas n).aemeasurable, fib_lint h2.aestronglyMeasurable]
  congr 1
  refine tsum_congr fun n => ?_
  have m := fib_memLp h2 n
  have e1 : ∫⁻ x, ‖(𝓕⁻ (fun ξ => f (ξ, n)) : ℝ → ℂ) x‖ₑ ^ 2 = ENNReal.ofReal (‖F2.symm (m.toLp _)‖ ^ 2) := by
    rw [nsq]; refine lintegral_congr_ae ?_
    filter_upwards [F2_symm_eq (i1 n) m] with x hx; rw [hx]
  rw [e1, F2.symm.norm_map, nsq]
  refine lintegral_congr_ae ?_
  filter_upwards [m.coeFn_toLp] with x hx; rw [hx]

/-- a function is determined by its values in physical space -/
theorem ev_inj (hk : 0 < k) {f : ℝ × ℤ → ℂ} (h1 : Integrable f μZ) (h2 : MemLp f 2 μZ) (h : ∀ x y, ev k f x y = 0) : f =ᵐ[μZ] 0 := by
  have h3 := plancherel hk h1 h2
  simp only [h, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, lintegral_zero] at h3
  have h4 : ∫⁻ p, ‖f p‖ₑ ^ 2 ∂μZ = 0 := by
    rcases mul_eq_zero.1 h3.symm with h5 | h5
    · rw [ENNReal.ofReal_eq_zero] at h5
      have : 0 < 2 * Real.pi / k := by positivity
      linarith
    · exact h5
  rw [lintegral_eq_zero_iff' (h2.aestronglyMeasurable.enorm.pow_const 2)] at h4
  filter_upwards [h4] with p hp
  simpa using hp

theorem ph_inj (hk : 0 < k) {f g : LG} (h : ∀ x y, ph k f x y = ph k g x y) : f = g := by
  have e : wf k (f - g : LG) =ᵐ[μZ] 0 := by
    refine ev_inj hk (wf_L1 hk (Lp.memLp _)) (wf_L2 (Lp.memLp _)) fun x y => ?_
    have e1 : wf k (f - g : LG) =ᵐ[μZ] fun p => (-1:ℂ) * wf k g p + wf k f p := by
      filter_upwards [Lp.coeFn_sub f g] with p hp
      unfold wf; rw [hp, Pi.sub_apply]; ring
    rw [ev_congr e1, ev_lin _ (wf_L1 hk (Lp.memLp g)) (wf_L1 hk (Lp.memLp f))]
    have := h x y
    unfold ph at this; rw [this]; ring
  have e2 : (f - g : LG) = 0 := by
    apply Lp.ext
    filter_upwards [e, Lp.coeFn_zero ℂ 2 μZ] with p hp hp0
    rw [hp0, ← La_wf (k := k) (f - g : LG) p, hp]; simp
  exact sub_eq_zero.1 e2

/-- `TH F` is multiplication by `F(x)` in physical space -/
theorem ph_TH (hk : 0 < k) {F F' F'' : ℝ → ℝ} (h : C2b F F' F'') (w : LG) (x y : ℝ) : ph k (TH k F F' F'' w) x y = F x * ph k w x y := by
  have i1 := wf_L1 hk (Lp.memLp (TH k F F' F'' w))
  have i2 := wf_L1 hk (Lp.memLp w)
  have h1 := ev_sum (k := k) i1 x y
  have h2 := (ev_sum (k := k) i2 x y).mul_left (F x : ℂ)
  refine h1.unique ?_
  refine Eq.subst (motive := fun g => HasSum g _) ?_ h2
  funext n
  rw [← mul_assoc]; congr 1
  set v := slice n (mG μZ (fun p => ((La k p ^ (-1:ℝ) : ℝ) : ℂ)) (TH k F F' F'' w)) with hv
  set u := slice n (mG μZ (fun p => ((La k p ^ (-1:ℝ) : ℝ) : ℂ)) w) with hu
  have ev1 : (v : ℝ → ℂ) =ᵐ[volume] fun ξ => wf k (TH k F F' F'' w) (ξ, n) := by
    filter_upwards [slice_ae n (mG μZ (fun p => ((La k p ^ (-1:ℝ) : ℝ) : ℂ)) (TH k F F' F'' w)), ae_G.1 (mG_ae zero_le_one wf_BM (TH k F F' F'' w)) n] with ξ a1 a2
    rw [hv, a1, a2]; rfl
  have eu1 : (u : ℝ → ℂ) =ᵐ[volume] fun ξ => wf k w (ξ, n) := by
    filter_upwards [slice_ae n (mG μZ (fun p => ((La k p ^ (-1:ℝ) : ℝ) : ℂ)) w), ae_G.1 (mG_ae zero_le_one wf_BM w) n] with ξ a1 a2
    rw [hu, a1, a2]; rfl
  have hvu : v = TF F u := by rw [hv, TH_wf h, slice_lift]
  have key := TF_phys h.h0 hvu (((int_G i2).1 n).congr eu1.symm) (((int_G i1).1 n).congr ev1.symm) x
  have c1 : (𝓕⁻ (v : ℝ → ℂ) : ℝ → ℂ) x = (𝓕⁻ (fun ξ => wf k (TH k F F' F'' w) (ξ, n)) : ℝ → ℂ) x := Real.fourierInv_congr_ae ev1 x
  have c2 : (𝓕⁻ (u : ℝ → ℂ) : ℝ → ℂ) x = (𝓕⁻ (fun ξ => wf k w (ξ, n)) : ℝ → ℂ) x := Real.fourierInv_congr_ae eu1 x
  rw [c1, c2] at key
  exact key.symm

theorem ph_cG (f : LG) (x y : ℝ) : ph k (cG f) x y = conj (ph k f x y) := by
  unfold ph
  have e : wf k (cG f) =ᵐ[μZ] fun p => conj (wf k f (-p)) := by
    filter_upwards [cG_ae f] with p hp
    unfold wf; rw [hp, map_mul, Complex.conj_ofReal, La_neg]
  rw [ev_congr e]; unfold ev
  rw [← integral_conj, ← neg_mp.integral_comp' (f := MeasurableEquiv.neg (ℝ × ℤ)) (g := fun p => conj (wf k f p * ch k x y p))]
  congr 1; funext p
  simp only [MeasurableEquiv.neg_apply]
  rw [map_mul, ch_neg, Complex.conj_conj]

theorem cG_TH (hk : 0 < k) {F F' F'' : ℝ → ℝ} (h : C2b F F' F'') (w : LG) : cG (TH k F F' F'' w) = TH k F F' F'' (cG w) :=
  ph_inj hk fun x y => by rw [ph_cG, ph_TH hk h, ph_TH hk h, ph_cG, map_mul, Complex.conj_ofReal]

end

end Tearing
