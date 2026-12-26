import Tearing.NB15

/-! # Tools for the eigenfunction: exponential mild solutions, Fourier transform of a derivative, one mode in `y` -/

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal ComplexConjugate ContDiff SchwartzMap

namespace Tearing

noncomputable section

variable {k : ℝ}

theorem lam_inj {f : LG} (h : mG μZ (rc fun p => La k p ^ (-1:ℝ)) f = 0) : f = 0 := by
  obtain ⟨C, hC, b⟩ := La_Bd (k := k) (s := -1) (by norm_num)
  apply Lp.ext
  filter_upwards [mG_ae hC b f, Lp.coeFn_zero ℂ 2 μZ] with p a1 a2
  rw [h, a2] at a1
  rw [a2]
  have hL : ((La k p ^ (-1:ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (La_pos k p) _).ne'
  exact (mul_eq_zero.1 a1.symm).resolve_left hL

/-- an eigenvector gives an exponential mild solution -/
theorem mild_lin {ν : ℝ} (hν : 0 < ν) (lam0 : ℂ) {a G : LG} (h : ∀ᵐ p ∂μZ, (lam0 + ν * (La k p - 1)) * ((La k p ^ (-1:ℝ) : ℝ) : ℂ) * a p = ((La k p ^ (-(1/4):ℝ) : ℝ) : ℂ) * G p)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hi : IntervalIntegrable (fun s => mG μZ (rc (kh k ν (t - s))) (Complex.exp (lam0 * s) • G)) volume 0 t) :
    Complex.exp (lam0 * t) • a = mG μZ (rc (he k ν t)) a + ∫ s in (0:ℝ)..t, mG μZ (rc (kh k ν (t - s))) (Complex.exp (lam0 * s) • G) := by
  rw [← sub_eq_zero]
  refine lam_inj (k := k) (set_lim (k := k) fun R hR => ?_)
  set Λ := mG μZ (rc fun p => La k p ^ (-1:ℝ)) with hΛ
  set Kq := mG μZ (rc fun p => La k p ^ (-(1/4):ℝ)) with hKq
  set S : ℝ → LG →L[ℂ] LG := fun t => mG μZ (rc (hc k R ν t)) with hS
  set S' : ℝ → LG →L[ℂ] LG := fun t => mG μZ (rc (hc' k R ν t)) with hS'
  set Pc0 := mG μZ (rc (hc k R 1 0)) with hPc
  have cS : ∀ t, HasDerivAt S (S' t) t := fun t => hc_deriv hR hν t
  have cS1 : Continuous S := continuous_iff_continuousAt.2 fun t => (cS t).continuousAt
  have cE : Continuous fun s : ℝ => Complex.exp (lam0 * s) := by fun_prop
  set g : ℝ → LG := fun s => S (-s) (Kq (Complex.exp (lam0 * s) • G)) with hg
  have hgc : Continuous g := (cS1.comp continuous_neg).clm_apply (Kq.continuous.comp (cE.smul continuous_const))
  have l1 : Pc0 (Λ (mG μZ (rc (he k ν t)) a)) = S t (Λ a) := md_l1 hν.le ht.le a
  have l2 : Pc0 (Λ (∫ s in (0:ℝ)..t, mG μZ (rc (kh k ν (t - s))) (Complex.exp (lam0 * s) • G))) = S t (∫ s in (0:ℝ)..t, g s) := by
    have e1 := ((Pc0.comp Λ).intervalIntegral_comp_comm hi).symm
    have e2 := ((S t).intervalIntegral_comp_comm (hgc.intervalIntegrable (μ := volume) 0 t)).symm
    rw [e2]
    refine e1.trans ?_
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs => md_l2 hν (by linarith [hs.2]) (by linarith [hs.1]) _
  -- the primitive of `g`
  have key : ∀ s, lam0 • S (-s) (Λ a) - S' (-s) (Λ a) = S (-s) (Kq G) := fun s => by
    obtain ⟨C1, hC1, b1⟩ := La_Bd (k := k) (s := -1) (by norm_num)
    obtain ⟨C2, hC2, b2⟩ := La_Bd (k := k) (s := -(1/4)) (by norm_num)
    apply Lp.ext
    filter_upwards [h, mG_ae hC1 b1 a, mG_ae hC2 b2 G, mG_ae (Real.exp_pos _).le (hc_BM (k := k) (R := R) hν.le (-s)) (Λ a),
      mG_ae (by positivity) (hc'_BM (k := k) hR.le hν.le (-s)) (Λ a), mG_ae (Real.exp_pos _).le (hc_BM (k := k) (R := R) hν.le (-s)) (Kq G),
      Lp.coeFn_sub (lam0 • S (-s) (Λ a)) (S' (-s) (Λ a)), Lp.coeFn_smul lam0 (S (-s) (Λ a))] with p q0 q1 q2 q3 q4 q5 q6 q7
    rw [q6, Pi.sub_apply, q7, Pi.smul_apply, q3, q4, q5, hΛ, hKq, q1, q2, smul_eq_mul]
    simp only [rc, hc, hc'] at q0 ⊢
    split_ifs
    · push_cast; linear_combination ((he k ν (-s) p : ℝ) : ℂ) * q0
    · simp
  have dy : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (lam0 * s) • S (-s) (Λ a)) (g s) s := fun s => by
    have d1 : HasDerivAt (fun s : ℝ => Complex.exp (lam0 * s)) (Complex.exp (lam0 * s) * lam0) s := by
      have : HasDerivAt (fun s : ℝ => lam0 * (s:ℂ)) lam0 s := by simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul lam0
      exact this.cexp
    have d2 : HasDerivAt (fun s : ℝ => S (-s) (Λ a)) (-(S' (-s) (Λ a))) s := by
      have h1 : HasDerivAt (fun s : ℝ => S (-s)) (-(S' (-s))) s := by
        have := (cS (-s)).scomp s (hasDerivAt_neg s); rw [neg_smul, one_smul] at this; exact this
      have := hd_clm h1 (hasDerivAt_const s (Λ a)); rw [map_zero, add_zero] at this; exact this
    refine (d1.smul d2).congr_deriv ?_
    have : g s = Complex.exp (lam0 * s) • S (-s) (Kq G) := by simp only [hg, map_smul]
    rw [this, ← key s, smul_sub, smul_smul, smul_neg]; abel
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => dy s) (hgc.intervalIntegrable _ _)
  have l5 : S t (S (-t) (Λ a)) = Pc0 (Λ a) := md_l5 hν.le _
  have l6 : S t (S (-0) (Λ a)) = S t (Λ a) := by
    have e1 : S t (Pc0 (Λ a)) = S t (Λ a) := by
      refine mG_comp (hc_Bd hν.le t) (hc_Bd zero_le_one 0) (fun p => ?_) _
      simp only [rc, hc, he_zero]; split_ifs <;> simp
    have e2 : S (-0) = Pc0 := by
      rw [hS, hPc]; simp only [neg_zero]; congr 1; funext p; simp only [rc, hc, he_zero]
    rw [e2, e1]
  rw [map_sub, map_sub, map_add, map_add, l1, l2, h4, map_sub, map_smul, map_smul, map_smul, map_smul, l5, l6]
  simp

/-! ### Fourier transform of a derivative -/

theorem sw_parts {f f' : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : MemLp f 2 volume) (h1 : MemLp f' 2 volume) (u : 𝓢(ℝ, ℂ)) :
    inner ℂ (u.toLp 2 : LR) (h1.toLp f') = -inner ℂ ((SchwartzMap.derivCLM ℂ ℂ u).toLp 2 : LR) (h0.toLp f) := by
  set u1 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ u with hu1
  have du : ∀ x, HasDerivAt u (u1 x) x := fun x => u.differentiableAt.hasDerivAt
  rw [L2.inner_def, L2.inner_def]
  have m0 := u.memLp 2 (by norm_num) volume
  have m1 := u1.memLp 2 (by norm_num) volume
  have c0 : MemLp (fun x => conj (u x)) 2 volume := m0.star
  have c1 : MemLp (fun x => conj (u1 x)) 2 volume := m1.star
  have dc : ∀ x, HasDerivAt (fun x => conj (u x)) (conj (u1 x)) x := fun x => (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (du x))
  have parts := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x => conj (u x)) (v := f) (u' := fun x => conj (u1 x)) (v' := f')
    (fun x _ => dc x) (fun x _ => hd x) (c0.integrable_mul h1) (c1.integrable_mul h0) (c0.integrable_mul h0)
  have p1 : ∫ x, inner ℂ ((u.toLp 2 : LR) x) (h1.toLp f' x) = ∫ x, conj (u x) * f' x := by
    refine integral_congr_ae ?_
    filter_upwards [u.coeFn_toLp two_ne_zero, h1.coeFn_toLp] with x a1 a2; rw [a1, a2, RCLike.inner_apply, mul_comm]
  have p2 : ∫ x, inner ℂ ((u1.toLp 2 : LR) x) (h0.toLp f x) = ∫ x, conj (u1 x) * f x := by
    refine integral_congr_ae ?_
    filter_upwards [u1.coeFn_toLp two_ne_zero, h0.coeFn_toLp] with x a1 a2; rw [a1, a2, RCLike.inner_apply, mul_comm]
  rw [p1, p2]; exact parts

theorem F2_deriv {f f' : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : MemLp f 2 volume) (h1 : MemLp f' 2 volume) :
    (F2 (h1.toLp f') : ℝ → ℂ) =ᵐ[volume] fun ξ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * F2 (h0.toLp f) ξ := by
  have loc : LocallyIntegrable (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * F2 (h0.toLp f) ξ) := by
    exact LocallyIntegrable.continuous_mul (by fun_prop : Continuous fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ((Lp.memLp (F2 (h0.toLp f))).locallyIntegrable (by norm_num))
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) loc fun g hg hg1 => ?_
  set φ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap (f := fun x => (g x : ℂ)) (hg1.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hg) with hφ
  have hφa : ∀ x, φ x = (g x : ℂ) := fun x => rfl
  set u : 𝓢(ℝ, ℂ) := 𝓕⁻ φ with hu
  set u1 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ u with hu1
  set u2 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ u1 with hu2
  have du : ∀ x, HasDerivAt u (u1 x) x := fun x => u.differentiableAt.hasDerivAt
  have du1 : ∀ x, HasDerivAt u1 (u2 x) x := fun x => u1.differentiableAt.hasDerivAt
  have Fu : (𝓕 (u : ℝ → ℂ) : ℝ → ℂ) = φ := by
    have : 𝓕 u = φ := fourier_fourierInv_eq φ
    rw [← this]; exact (SchwartzMap.fourier_coe u).symm
  have Fu1 : ∀ ξ, (𝓕 (u1 : ℝ → ℂ) : ℝ → ℂ) ξ = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * φ ξ := fun ξ => by
    rw [(fou_two (κ := 1) (u.integrable (μ := volume)) (u1.integrable (μ := volume)) (u2.integrable (μ := volume)) du du1 ξ).2, Fu]
  have e2 : F2 (u.toLp 2) = (φ.toLp 2 : LR) := by rw [F2_schwartz, hu, fourier_fourierInv_eq]
  have e3 : F2 (u1.toLp 2) = ((𝓕 u1).toLp 2 : LR) := F2_schwartz u1
  -- left side
  have l1 : ∫ x, g x • (F2 (h1.toLp f') : ℝ → ℂ) x = inner ℂ (u.toLp 2 : LR) (h1.toLp f') := by
    rw [← F2.inner_map_map, e2, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp two_ne_zero] with x hx
    rw [hx, hφa, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
  have l2 : ∫ x, g x • (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I * F2 (h0.toLp f) x) = -inner ℂ (u1.toLp 2 : LR) (h0.toLp f) := by
    rw [← F2.inner_map_map, e3, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [(𝓕 u1).coeFn_toLp two_ne_zero] with x hx
    rw [hx, SchwartzMap.fourier_coe, Fu1, hφa, RCLike.inner_apply, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, Complex.real_smul]; ring
  rw [l1, l2]; exact sw_parts hd h0 h1 u

/-! ### functions with one mode in `y` -/

theorem emb_mem (n : ℤ) (g : LR) : MemLp (fun p : ℝ × ℤ => (if p.2 = n then g else 0 : LR) p.1) 2 μZ := by
  refine glue_memLp (fun m => if m = n then g else 0) ?_
  rw [tsum_eq_single n fun m hm => by rw [if_neg hm]; simp]
  exact ENNReal.ofReal_lt_top

/-- the element of `L²(ℝ × ℤ)` equal to `g` on the fibre `n` -/
def emb (n : ℤ) (g : LR) : LG := (emb_mem n g).toLp _

theorem slice_emb (n m : ℤ) (g : LR) : slice m (emb n g) = if m = n then g else 0 := by
  apply Lp.ext
  filter_upwards [slice_ae m (emb n g), ae_G.1 (emb_mem n g).coeFn_toLp m] with ξ a1 a2
  rw [a1]; exact a2

theorem emb_add (n : ℤ) (g g' : LR) : emb n (g + g') = emb n g + emb n g' := slice_ext fun m => by
  rw [map_add, slice_emb, slice_emb, slice_emb]; split_ifs <;> simp
theorem emb_smul (n : ℤ) (a : ℂ) (g : LR) : emb n (a • g) = a • emb n g := slice_ext fun m => by
  rw [map_smul, slice_emb, slice_emb]; split_ifs <;> simp
theorem emb_zero (n : ℤ) : emb n 0 = 0 := by have := emb_smul n 0 0; simpa using this
theorem emb_inj {n : ℤ} {g : LR} (h : emb n g = 0) : g = 0 := by
  have := slice_emb n n g; rw [h, map_zero, if_pos rfl] at this; exact this.symm

theorem emb_lift (n : ℤ) (A : LR →L[ℂ] LR) (g : LR) : lift A (emb n g) = emb n (A g) := slice_ext fun m => by
  rw [slice_lift, slice_emb, slice_emb]; split_ifs <;> simp

/-- values of `emb` -/
theorem emb_ae (n : ℤ) (g : LR) : ∀ᵐ p ∂μZ, emb n g p = if p.2 = n then g p.1 else 0 := by
  rw [ae_G]; intro m
  filter_upwards [slice_ae m (emb n g), Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ a1 a2
  rw [← a1, slice_emb]; split_ifs
  · rfl
  · exact a2

/-- transform of `f(x) e^{ikny}` -/
def emF (n : ℤ) (f : ℝ → ℂ) : LG := open Classical in if h : MemLp f 2 volume then emb n (F2 (h.toLp f)) else 0

variable {n : ℤ}
theorem emF_eq {f : ℝ → ℂ} (h : MemLp f 2 volume) : emF n f = emb n (F2 (h.toLp f)) := dif_pos h

theorem emF_add {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) : emF n (fun x => f x + g x) = emF n f + emF n g := by
  have h : MemLp (fun x => f x + g x) 2 volume := hf.add hg
  rw [emF_eq hf, emF_eq hg, emF_eq h, ← emb_add, ← map_add]; rfl
theorem emF_smul {f : ℝ → ℂ} (a : ℂ) (hf : MemLp f 2 volume) : emF n (fun x => a * f x) = a • emF n f := by
  have h : MemLp (fun x => a * f x) 2 volume := hf.const_mul a
  rw [emF_eq hf, emF_eq h, ← emb_smul, ← map_smul]; rfl
theorem emF_sub {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) : emF n (fun x => f x - g x) = emF n f - emF n g := by
  have h : MemLp (fun x => f x - g x) 2 volume := hf.sub hg
  have := emF_add (n := n) h hg
  simp only [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem emF_dx {f f' : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : MemLp f 2 volume) (h1 : MemLp f' 2 volume) :
    ∀ᵐ p ∂μZ, emF n f' p = (zx p : ℂ) * Complex.I * emF n f p := by
  rw [emF_eq h0, emF_eq h1]
  have h2 : ∀ᵐ p : ℝ × ℤ ∂μZ, F2 (h1.toLp f') p.1 = ((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I * F2 (h0.toLp f) p.1 := by
    rw [ae_G]; intro m; exact F2_deriv hd h0 h1
  filter_upwards [emb_ae n (F2 (h0.toLp f)), emb_ae n (F2 (h1.toLp f')), h2] with p a1 a2 a3
  rw [a1, a2]; split_ifs
  · rw [a3]; rfl
  · simp

theorem emF_dy (f : ℝ → ℂ) : ∀ᵐ p ∂μZ, (((k * n : ℝ) : ℂ) * Complex.I) * emF n f p = (zy k p : ℂ) * Complex.I * emF n f p := by
  unfold emF; split_ifs with h
  · filter_upwards [emb_ae n (F2 (h.toLp f))] with p a1
    rw [a1]; split_ifs with h0
    · unfold zy; rw [h0]
    · simp
  · filter_upwards [Lp.coeFn_zero ℂ 2 μZ] with p a1; rw [a1]; simp

theorem emF_zy (f : ℝ → ℂ) : ∀ᵐ p ∂μZ, emF n f p ≠ 0 → p.2 = n := by
  unfold emF; split_ifs with h
  · filter_upwards [emb_ae n (F2 (h.toLp f))] with p a1
    rw [a1]; intro h1; by_contra h0; rw [if_neg h0] at h1; exact h1 rfl
  · filter_upwards [Lp.coeFn_zero ℂ 2 μZ] with p a1; rw [a1]; intro h; exact absurd rfl h

theorem emF_mul {G : ℝ → ℝ} (hG : BC G) {f : ℝ → ℂ} (hf : MemLp f 2 volume) : lift (TF G) (emF n f) = emF n fun x => (G x : ℂ) * f x := by
  rw [emF_eq hf, emF_eq (hG.mul_L2 hf), emb_lift, TF_F2 hG]

theorem emF_ne {f : ℝ → ℂ} (hf : MemLp f 2 volume) (hc : Continuous f) (h : emF n f = 0) : f = 0 := by
  rw [emF_eq hf] at h
  have h1 := emb_inj h
  have h2 : hf.toLp f = 0 := F2.injective (by rw [h1, map_zero])
  have h3 : f =ᵐ[volume] 0 := by
    have := hf.coeFn_toLp; rw [h2] at this; exact this.symm.trans (Lp.coeFn_zero _ _ _)
  exact (hc.ae_eq_iff_eq volume continuous_const).1 h3

/-- product rule `∂_x(F u) = F' u + F ∂_x u` for `u ∈ H³`-type elements -/
theorem TH_dx' {F F1 F2 F3 : ℝ → ℝ} (h1 : C2b F F1 F2) (h2 : C2b F1 F2 F3) {a a' : LG} (h : ∀ᵐ p ∂μZ, a' p = (zx p : ℂ) * Complex.I * a p) :
    (↑↑(TH k F1 F2 F3 a + TH k F F1 F2 a') : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => (zx p : ℂ) * Complex.I * TH k F F1 F2 a p := by
  rw [EventuallyEq, ae_G]
  intro n
  set κ := 1 + (k * n) ^ 2 with hκd
  have hκ : 1 ≤ κ := by rw [hκd]; nlinarith [sq_nonneg (k * (n:ℝ))]
  set φ := slice n a with hφ
  have hφ' : slice n a' =ᵐ[volume] fun ξ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * φ ξ := by
    filter_upwards [slice_ae n a', slice_ae n a, ae_G.1 h n] with ξ a1 a2 a3
    rw [a1, a3, hφ, a2]; rfl
  have hpos : ∀ ξ : ℝ, 0 < κ + (2 * Real.pi * ξ) ^ 2 := fun ξ => by positivity
  have eb : mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) (slice n a') =
      mG volume (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) φ := by
    apply Lp.ext
    filter_upwards [mG_ae zero_le_one (wt_BM hκ) (slice n a'), mG_ae zero_le_one (wt1_BM hκ) φ, hφ'] with ξ a1 a2 a3
    rw [a1, a2, a3]; ring
  have key := TF_dx hκ h1 φ
  rw [← eb, ← T1_comm hκ h1, ← T1_comm hκ h2, ← T1_comm hκ h1, ← map_add] at key
  have e2 : slice n (TH k F1 F2 F3 a + TH k F F1 F2 a') = T1 κ F1 F2 F3 φ + T1 κ F F1 F2 (slice n a') := by
    rw [map_add, slice_TH, slice_TH]
  set S := T1 κ F1 F2 F3 φ + T1 κ F F1 F2 (slice n a') with hS
  filter_upwards [slice_ae n (TH k F1 F2 F3 a + TH k F F1 F2 a'), slice_ae n (TH k F F1 F2 a),
    mG_ae zero_le_one (wt_BM hκ) (mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) S), mG_ae zero_le_one (wt_BM hκ) S,
    mG_ae zero_le_one (wt1_BM hκ) (mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) (T1 κ F F1 F2 φ)), mG_ae zero_le_one (wt_BM hκ) (T1 κ F F1 F2 φ)] with ξ a1 a2 a3 a4 a5 a6
  have hne : (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 (hpos ξ)).ne'
  have a7 : (T1 κ F F1 F2 φ : ℝ → ℂ) ξ = TH k F F1 F2 a (ξ, n) := by rw [← a2, slice_TH]
  rw [← a1, e2, ← a7]
  have a8 : mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) (mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) S) ξ =
      mG volume (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ))
        (mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) (T1 κ F F1 F2 φ)) ξ := by rw [key]
  rw [a3, a4, a5, a6] at a8
  have a9 := mul_left_cancel₀ hne (mul_left_cancel₀ hne (a8.trans (by ring) : _ = (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) * ((((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) *
    (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (T1 κ F F1 F2 φ : ℝ → ℂ) ξ))))
  exact a9

end

end Tearing
