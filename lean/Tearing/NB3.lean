import Tearing.NB2

/-! # The `H²` algebra: product operator, evaluation in physical space, conjugation -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace Tearing

noncomputable section

variable {k : ℝ}

theorem cE_real (hk : 0 < k) (f g : LG) : ENNReal.ofReal ((√(32 * (cE k).toReal) * ‖f‖ * ‖g‖) ^ 2) = 32 * cE k * (∫⁻ p, ‖f p‖ₑ ^ 2 ∂μZ) * ∫⁻ p, ‖g p‖ₑ ^ 2 ∂μZ := by
  have hc : 0 ≤ (cE k).toReal := ENNReal.toReal_nonneg
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_toReal (cE_lt hk).ne, nsq, nsq]
  norm_num

theorem cv_mem (hk : 0 < k) (f g : LG) : MemLp (cvF k f g) 2 μZ := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hg := (Lp.stronglyMeasurable g).measurable
  rw [eL2 _ (cvF_meas hf hg)]
  refine lt_of_le_of_lt (cvF_lint hf hg) ?_
  rw [← cE_real hk]; exact ENNReal.ofReal_lt_top

theorem wf_congr {f f' : ℝ × ℤ → ℂ} (h : f =ᵐ[μZ] f') : wf k f =ᵐ[μZ] wf k f' := by
  filter_upwards [h] with p hp; unfold wf; rw [hp]

theorem cvF_congr {f f' g g' : ℝ × ℤ → ℂ} (hf : f =ᵐ[μZ] f') (hg : g =ᵐ[μZ] g') : cvF k f g = cvF k f' g' := by
  funext p; unfold cvF; rw [cnv_congr (wf_congr hf) (wf_congr hg)]

theorem wf_lin (a : ℂ) (f f' : ℝ × ℤ → ℂ) : wf k (fun p => a * f p + f' p) = fun p => a * wf k f p + wf k f' p := by
  funext p; unfold wf; ring

theorem cnv_lin_left (a : ℂ) {f f' g : ℝ × ℤ → ℂ} (hf : MemLp f 2 μZ) (hf' : MemLp f' 2 μZ) (hg : MemLp g 2 μZ) (p : ℝ × ℤ) :
    cnv (fun p => a * f p + f' p) g p = a * cnv f g p + cnv f' g p := by
  unfold cnv
  rw [← integral_const_mul, ← integral_add ((cnv_int hf hg p).const_mul a) (cnv_int hf' hg p)]
  congr 1; funext q; ring

theorem cnv_lin_right (a : ℂ) {f g g' : ℝ × ℤ → ℂ} (hf : MemLp f 2 μZ) (hg : MemLp g 2 μZ) (hg' : MemLp g' 2 μZ) (p : ℝ × ℤ) :
    cnv f (fun p => a * g p + g' p) p = a * cnv f g p + cnv f g' p := by
  unfold cnv
  rw [← integral_const_mul, ← integral_add ((cnv_int hf hg p).const_mul a) (cnv_int hf hg' p)]
  congr 1; funext q; ring

theorem cvF_lin_left (a : ℂ) (f f' g : LG) : cvF k (a • f + f' : LG) g = fun p => a * cvF k f g p + cvF k f' g p := by
  have h : (↑↑(a • f + f' : LG) : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => a * f p + f' p := by
    filter_upwards [Lp.coeFn_add (a • f) f', Lp.coeFn_smul a f] with p a1 a2
    rw [a1, Pi.add_apply, a2, Pi.smul_apply, smul_eq_mul]
  rw [cvF_congr h (ae_eq_refl _)]
  funext p; unfold cvF
  rw [wf_lin, cnv_lin_left a (wf_L2 (Lp.memLp f)) (wf_L2 (Lp.memLp f')) (wf_L2 (Lp.memLp g))]; ring

theorem cvF_lin_right (a : ℂ) (f g g' : LG) : cvF k f (a • g + g' : LG) = fun p => a * cvF k f g p + cvF k f g' p := by
  have h : (↑↑(a • g + g' : LG) : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => a * g p + g' p := by
    filter_upwards [Lp.coeFn_add (a • g) g', Lp.coeFn_smul a g] with p a1 a2
    rw [a1, Pi.add_apply, a2, Pi.smul_apply, smul_eq_mul]
  rw [cvF_congr (ae_eq_refl _) h]
  funext p; unfold cvF
  rw [wf_lin, cnv_lin_right a (wf_L2 (Lp.memLp f)) (wf_L2 (Lp.memLp g)) (wf_L2 (Lp.memLp g'))]; ring

theorem toLp_lin {f g h : ℝ × ℤ → ℂ} {a : ℂ} (hf : MemLp f 2 μZ) (hg : MemLp g 2 μZ) (hh : MemLp h 2 μZ) (e : h = fun p => a * f p + g p) :
    hh.toLp h = a • hf.toLp f + hg.toLp g := by
  apply Lp.ext
  filter_upwards [hh.coeFn_toLp, hf.coeFn_toLp, hg.coeFn_toLp, Lp.coeFn_add (a • hf.toLp f) (hg.toLp g), Lp.coeFn_smul a (hf.toLp f)] with p a1 a2 a3 a4 a5
  rw [a1, a4, Pi.add_apply, a5, Pi.smul_apply, a2, a3, e, smul_eq_mul]

theorem toLp_congr_fun {f g : ℝ × ℤ → ℂ} (hf : MemLp f 2 μZ) (hg : MemLp g 2 μZ) (e : f = g) : hf.toLp f = hg.toLp g := by subst e; rfl

/-- the product of two elements of the `H²` algebra -/
def cv0 (hk : 0 < k) (f g : LG) : LG := (cv_mem hk f g).toLp _

theorem cv0_left (hk : 0 < k) (a : ℂ) (f f' g : LG) : cv0 hk (a • f + f') g = a • cv0 hk f g + cv0 hk f' g :=
  toLp_lin (cv_mem hk f g) (cv_mem hk f' g) _ (cvF_lin_left a f f' g)
theorem cv0_right (hk : 0 < k) (a : ℂ) (f g g' : LG) : cv0 hk f (a • g + g') = a • cv0 hk f g + cv0 hk f g' :=
  toLp_lin (cv_mem hk f g) (cv_mem hk f g') _ (cvF_lin_right a f g g')

theorem cv0_norm (hk : 0 < k) (f g : LG) : ‖cv0 hk f g‖ ≤ √(32 * (cE k).toReal) * ‖f‖ * ‖g‖ := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hg := (Lp.stronglyMeasurable g).measurable
  have h1 : ENNReal.ofReal (‖cv0 hk f g‖ ^ 2) ≤ ENNReal.ofReal ((√(32 * (cE k).toReal) * ‖f‖ * ‖g‖) ^ 2) := by
    rw [cE_real hk, nsq]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (cvF_lint hf hg)
    filter_upwards [(cv_mem hk f g).coeFn_toLp] with p hp
    unfold cv0; rw [hp]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h1)

/-- the product in the `H²` algebra as a bounded bilinear map -/
def cv (hk : 0 < k) : LG →L[ℂ] LG →L[ℂ] LG := LinearMap.mkContinuous₂
  (LinearMap.mk₂ ℂ (cv0 hk)
    (fun f f' g => by have := cv0_left hk 1 f f' g; simpa using this)
    (fun a f g => by
      have h0 : cv0 hk 0 g = 0 := by have := cv0_left hk 1 0 0 g; simpa using this
      have := cv0_left hk a f 0 g; rwa [add_zero, h0, add_zero] at this)
    (fun f g g' => by have := cv0_right hk 1 f g g'; simpa using this)
    (fun a f g => by
      have h0 : cv0 hk f 0 = 0 := by have := cv0_right hk 1 f 0 0; simpa using this
      have := cv0_right hk a f g 0; rwa [add_zero, h0, add_zero] at this))
  (√(32 * (cE k).toReal)) (cv0_norm hk)

theorem cv_ae (hk : 0 < k) (f g : LG) : (cv hk f g : ℝ × ℤ → ℂ) =ᵐ[μZ] cvF k f g := (cv_mem hk f g).coeFn_toLp

theorem wf_cv (hk : 0 < k) (f g : LG) : wf k (cv hk f g) =ᵐ[μZ] cnv (wf k f) (wf k g) := by
  filter_upwards [wf_congr (k := k) (cv_ae hk f g)] with p hp
  rw [hp, wf_cvF]

/-! ### evaluation in physical space -/

variable (k) in
/-- the character `e^{i(2πξx + kny)}` -/
def ch (x y : ℝ) (p : ℝ × ℤ) : ℂ := Complex.exp (((2 * Real.pi * p.1 * x + k * p.2 * y : ℝ) : ℂ) * Complex.I)

theorem ch_norm (x y : ℝ) (p : ℝ × ℤ) : ‖ch k x y p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem ch_add (x y : ℝ) (p q : ℝ × ℤ) : ch k x y (p + q) = ch k x y p * ch k x y q := by
  unfold ch; rw [← Complex.exp_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; push_cast; ring
theorem ch_neg (x y : ℝ) (p : ℝ × ℤ) : ch k x y (-p) = conj (ch k x y p) := by
  unfold ch; rw [← Complex.exp_conj]; congr 1; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
theorem ch_meas (x y : ℝ) : Measurable (ch k x y) := by
  unfold ch
  have : Measurable fun p : ℝ × ℤ => (p.2 : ℝ) := (measurable_from_top (f := fun n : ℤ => (n:ℝ))).comp measurable_snd
  fun_prop
theorem ch_BM (x y : ℝ) : BM (ch k x y) 1 := ⟨ch_meas x y, fun p => (ch_norm x y p).le⟩

theorem ch_int (x y : ℝ) {f : ℝ × ℤ → ℂ} (hf : Integrable f μZ) : Integrable (fun p => f p * ch k x y p) μZ :=
  hf.mul_bdd (c := 1) (ch_meas x y).aestronglyMeasurable (Eventually.of_forall fun p => (ch_norm x y p).le)

variable (k) in
/-- the function on the plane with Fourier transform `f` -/
def ev (f : ℝ × ℤ → ℂ) (x y : ℝ) : ℂ := ∫ p, f p * ch k x y p ∂μZ

theorem ev_congr {f g : ℝ × ℤ → ℂ} (h : f =ᵐ[μZ] g) (x y : ℝ) : ev k f x y = ev k g x y := by
  refine integral_congr_ae ?_; filter_upwards [h] with p hp; rw [hp]

theorem ev_lin (a : ℂ) {f g : ℝ × ℤ → ℂ} (hf : Integrable f μZ) (hg : Integrable g μZ) (x y : ℝ) :
    ev k (fun p => a * f p + g p) x y = a * ev k f x y + ev k g x y := by
  unfold ev
  rw [← integral_const_mul, ← integral_add ((ch_int x y hf).const_mul a) (ch_int x y hg)]
  congr 1; funext p; ring

theorem ev_norm {f : ℝ × ℤ → ℂ} (x y : ℝ) : ‖ev k f x y‖ ≤ ∫ p, ‖f p‖ ∂μZ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext p; rw [norm_mul, ch_norm, mul_one]

theorem ev_cnv {f g : ℝ × ℤ → ℂ} (hf : Integrable f μZ) (hg : Integrable g μZ) (x y : ℝ) : ev k (cnv f g) x y = ev k f x y * ev k g x y := by
  have h := integral_convolution (ν := μZ) (μ := μZ) (ContinuousLinearMap.mul ℝ ℂ) (ch_int (k := k) x y hf) (ch_int (k := k) x y hg)
  rw [ContinuousLinearMap.mul_apply'] at h
  unfold ev
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [convolution, cnv, ContinuousLinearMap.mul_apply']
  rw [← integral_mul_const]
  congr 1; funext q
  have : ch k x y p = ch k x y q * ch k x y (p - q) := by rw [← ch_add, add_sub_cancel]
  rw [this]; ring

variable (k) in
/-- physical-space function of an element of the `H²` algebra -/
def ph (f : ℝ × ℤ → ℂ) : ℝ → ℝ → ℂ := ev k (wf k f)

theorem ph_cv (hk : 0 < k) (f g : LG) (x y : ℝ) : ph k (cv hk f g) x y = ph k f x y * ph k g x y := by
  unfold ph
  rw [ev_congr (wf_cv hk f g), ev_cnv (wf_L1 hk (Lp.memLp f)) (wf_L1 hk (Lp.memLp g))]

/-- the product rule on the Fourier side -/
theorem cv_leib (hk : 0 < k) {ζ : ℝ × ℤ → ℂ} (hζ : ∀ p q, ζ p = ζ q + ζ (p - q)) {f g f' g' : LG} (hf : (f' : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => ζ p * f p)
    (hg : (g' : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => ζ p * g p) : (↑↑(cv hk f' g + cv hk f g') : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => ζ p * cv hk f g p := by
  filter_upwards [Lp.coeFn_add (cv hk f' g) (cv hk f g'), cv_ae hk f' g, cv_ae hk f g', cv_ae hk f g] with p a1 a2 a3 a4
  rw [a1, Pi.add_apply, a2, a3, a4]
  unfold cvF
  have e1 : cnv (wf k f') (wf k g) p + cnv (wf k f) (wf k g') p = ζ p * cnv (wf k f) (wf k g) p := by
    unfold cnv
    rw [← integral_add (cnv_int (wf_L2 (Lp.memLp f')) (wf_L2 (Lp.memLp g)) p) (cnv_int (wf_L2 (Lp.memLp f)) (wf_L2 (Lp.memLp g')) p), ← integral_const_mul]
    refine integral_congr_ae ?_
    have h1 := (Measure.measurePreserving_sub_left μZ p).quasiMeasurePreserving.ae_eq_comp hg
    filter_upwards [hf, h1] with q b1 b2
    simp only [Function.comp] at b2
    unfold wf
    rw [b1, b2, hζ p q]; ring
  linear_combination (La k p : ℂ) * e1

/-! ### conjugation -/

theorem neg_mp : MeasurePreserving (Neg.neg : ℝ × ℤ → ℝ × ℤ) μZ μZ := Measure.measurePreserving_neg μZ

theorem conjF_mem {f : ℝ × ℤ → ℂ} (hf : MemLp f 2 μZ) : MemLp (fun p => conj (f (-p))) 2 μZ := by
  have h := hf.comp_measurePreserving neg_mp
  exact h.of_le (Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable) (Eventually.of_forall fun p => by rw [RCLike.norm_conj]; rfl)

/-- complex conjugation in physical space: `f(p) ↦ conj f(-p)` -/
def cG : LG →ₗᵢ⋆[ℂ] LG where
  toFun f := (conjF_mem (Lp.memLp f)).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(conjF_mem (Lp.memLp (f + g))).coeFn_toLp, (conjF_mem (Lp.memLp f)).coeFn_toLp, (conjF_mem (Lp.memLp g)).coeFn_toLp,
      Lp.coeFn_add ((conjF_mem (Lp.memLp f)).toLp _) ((conjF_mem (Lp.memLp g)).toLp _), neg_mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g)] with p a1 a2 a3 a4 a5
    simp only [Function.comp] at a5
    rw [a1, a4, Pi.add_apply, a2, a3, a5, Pi.add_apply, map_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(conjF_mem (Lp.memLp (a • f))).coeFn_toLp, (conjF_mem (Lp.memLp f)).coeFn_toLp,
      Lp.coeFn_smul (conj a) ((conjF_mem (Lp.memLp f)).toLp _), neg_mp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul a f)] with p a1 a2 a3 a4
    simp only [Function.comp] at a4
    rw [a1, a3, Pi.smul_apply, a2, a4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
  norm_map' f := by
    have h1 : ENNReal.ofReal (‖(conjF_mem (Lp.memLp f)).toLp _‖ ^ 2) = ENNReal.ofReal (‖f‖ ^ 2) := by
      rw [nsq, nsq, ← neg_mp.lintegral_comp_emb (MeasurableEquiv.neg _).measurableEmbedding (fun p => ‖f p‖ₑ ^ 2)]
      refine lintegral_congr_ae ?_
      filter_upwards [(conjF_mem (Lp.memLp f)).coeFn_toLp] with p a1
      rw [a1, ← ofReal_norm, RCLike.norm_conj, ofReal_norm]
    have h2 := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).1 h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

theorem cG_ae (f : LG) : (cG f : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => conj (f (-p)) := (conjF_mem (Lp.memLp f)).coeFn_toLp

theorem cG_cG (f : LG) : cG (cG f) = f := by
  apply Lp.ext
  filter_upwards [cG_ae (cG f), neg_mp.quasiMeasurePreserving.ae_eq_comp (cG_ae f)] with p a1 a2
  simp only [Function.comp] at a2
  rw [a1, a2, neg_neg, Complex.conj_conj]

theorem cG_mG {m : ℝ × ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : BM m C) (hm : ∀ p, conj (m (-p)) = m p) (f : LG) : cG (mG μZ m f) = mG μZ m (cG f) := by
  apply Lp.ext
  filter_upwards [cG_ae (mG μZ m f), neg_mp.quasiMeasurePreserving.ae_eq_comp (mG_ae hC h f), mG_ae hC h (cG f), cG_ae f] with p a1 a2 a3 a4
  simp only [Function.comp] at a2
  rw [a1, a2, a3, a4, map_mul, hm]

theorem cG_cv (hk : 0 < k) (f g : LG) : cG (cv hk f g) = cv hk (cG f) (cG g) := by
  apply Lp.ext
  filter_upwards [cG_ae (cv hk f g), neg_mp.quasiMeasurePreserving.ae_eq_comp (cv_ae hk f g), cv_ae hk (cG f) (cG g)] with p a1 a2 a3
  simp only [Function.comp] at a2
  rw [a1, a2, a3, cvF_congr (cG_ae f) (cG_ae g)]
  unfold cvF cnv
  rw [La_neg, map_mul, Complex.conj_ofReal, ← integral_conj, ← neg_mp.integral_comp' (f := MeasurableEquiv.neg (ℝ × ℤ))]
  congr 2; funext q
  simp only [wf, La_neg, map_mul, Complex.conj_ofReal, MeasurableEquiv.neg_apply]
  rw [show -p - -q = -(p - q) by abel, La_neg]

/-- real elements give real functions -/
theorem ev_real {f : ℝ × ℤ → ℂ} (hf : ∀ᵐ p ∂μZ, conj (f (-p)) = f p) (x y : ℝ) : conj (ev k f x y) = ev k f x y := by
  unfold ev
  rw [← integral_conj, ← neg_mp.integral_comp' (f := MeasurableEquiv.neg (ℝ × ℤ))]
  refine integral_congr_ae ?_
  filter_upwards [hf] with p hp
  simp only [MeasurableEquiv.neg_apply]
  rw [map_mul, ← ch_neg, neg_neg, hp]

end

end Tearing
