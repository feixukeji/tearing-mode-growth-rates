import Tearing.NB8

/-! # `x`-derivative of a product with the profile; regularity of functions given by their Fourier transform -/

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal ComplexConjugate ContDiff SchwartzMap

namespace Tearing

noncomputable section

theorem sw_toLp (u : 𝓢(ℝ, ℂ)) : (u.toLp 2 : LR) = (u.memLp 2 (by norm_num) volume).toLp _ := by
  apply Lp.ext
  filter_upwards [u.coeFn_toLp two_ne_zero, (u.memLp 2 (by norm_num) volume).coeFn_toLp] with x a1 a2
  rw [a1, a2]

/-- density principle: it is enough to check closed statements about `w ∈ L²(ℝ)` when `w/(κ+4π²ξ²)` is the transform of a Schwartz function -/
theorem lr_ind {κ : ℝ} (hκ : 1 ≤ κ) {P : LR → Prop} (hP : IsClosed {w | P w})
    (h : ∀ (w : LR) (u : 𝓢(ℝ, ℂ)), mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) w = F2 (u.toLp 2) →
      mG volume (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) w = F2 ((SchwartzMap.derivCLM ℂ ℂ u).toLp 2) → P w) (w : LR) : P w := by
  set a : ℝ → ℂ := fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) with ha
  have hd := Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := (volume : Measure ℝ)) (p := 2) (by norm_num)
  refine hd.induction (P := P) ?_ hP w
  rintro w ⟨g, hwg, hg1, hg2⟩
  have hpos : ∀ ξ : ℝ, 0 < κ + (2 * Real.pi * ξ) ^ 2 := fun ξ => by positivity
  set φ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap (f := fun ξ => a ξ * g ξ) hg1.mul_left
    ((Complex.ofRealCLM.contDiff.comp (ContDiff.inv (by fun_prop) fun ξ => (hpos ξ).ne')).mul hg2) with hφ
  have hφa : ∀ ξ, φ ξ = a ξ * g ξ := fun ξ => rfl
  set u : 𝓢(ℝ, ℂ) := 𝓕⁻ φ with hu
  set u1 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ u with hu1
  set u2 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ u1 with hu2
  have du : ∀ x, HasDerivAt u (u1 x) x := fun x => u.differentiableAt.hasDerivAt
  have du1 : ∀ x, HasDerivAt u1 (u2 x) x := fun x => u1.differentiableAt.hasDerivAt
  have Fu : (𝓕 (u : ℝ → ℂ) : ℝ → ℂ) = φ := by
    have : 𝓕 u = φ := fourier_fourierInv_eq φ
    rw [← this]; exact (SchwartzMap.fourier_coe u).symm
  have m0 := u.memLp 2 (by norm_num) volume
  have m1 := u1.memLp 2 (by norm_num) volume
  have key := fun ξ => fou_two (κ := κ) (u.integrable (μ := volume)) (u1.integrable (μ := volume)) (u2.integrable (μ := volume)) du du1 ξ
  refine h w u ?_ ?_ <;> rw [sw_toLp]
  · apply Lp.ext
    filter_upwards [hwg, F2_eq (u.integrable (μ := volume)) m0, mG_ae zero_le_one (wt_BM hκ) w] with ξ a1 a2 a3
    rw [a3, a1]; refine Eq.trans ?_ a2.symm; rw [Fu, hφa]
  · apply Lp.ext
    filter_upwards [hwg, F2_eq (u1.integrable (μ := volume)) m1, mG_ae zero_le_one (wt1_BM hκ) w] with ξ a1 a2 a3
    rw [a3, a1]; refine Eq.trans ?_ a2.symm; rw [(key ξ).2, Fu, hφa]; ring

/-- `(F u)' = F' u + F u'` on the Fourier side -/
theorem TF_dx {κ : ℝ} (hκ : 1 ≤ κ) {F F' F'' : ℝ → ℝ} (h : C2b F F' F'') (w : LR) :
    mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ))
      (TF F' (mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) w) +
        TF F (mG volume (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) w)) =
    mG volume (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ))
      (TF F (mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) w)) := by
  set a : ℝ → ℂ := fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) with ha
  set b : ℝ → ℂ := fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) with hb
  refine lr_ind hκ (P := fun w => mG volume a (TF F' (mG volume a w) + TF F (mG volume b w)) = mG volume b (TF F (mG volume a w))) ?_ ?_ w
  · exact isClosed_eq ((mG volume a).continuous.comp (((TF F').continuous.comp (mG volume a).continuous).add ((TF F).continuous.comp (mG volume b).continuous)))
      ((mG volume b).continuous.comp ((TF F).continuous.comp (mG volume a).continuous))
  intro w u e0 e1
  set u1 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ u with hu1
  set u2 : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ u1 with hu2
  have du : ∀ x, HasDerivAt u (u1 x) x := fun x => u.differentiableAt.hasDerivAt
  have du1 : ∀ x, HasDerivAt u1 (u2 x) x := fun x => u1.differentiableAt.hasDerivAt
  have m0 := u.memLp 2 (by norm_num) volume
  have m1 := u1.memLp 2 (by norm_num) volume
  have i0 := u.integrable (μ := volume); have i1 := u1.integrable (μ := volume); have i2 := u2.integrable (μ := volume)
  have hH0 : ∀ x, HasDerivAt (fun x => (F x : ℂ) * u x) ((F' x : ℂ) * u x + (F x : ℂ) * u1 x) x := fun x => (h.d1 x).ofReal_comp.mul (du x)
  have hH1 : ∀ x, HasDerivAt (fun x => (F' x : ℂ) * u x + (F x : ℂ) * u1 x) (((F'' x : ℂ) * u x + (F' x : ℂ) * u1 x) + ((F' x : ℂ) * u1 x + (F x : ℂ) * u2 x)) x :=
    fun x => ((h.d2 x).ofReal_comp.mul (du x)).add ((h.d1 x).ofReal_comp.mul (du1 x))
  have iH := h.h0.mul_int i0
  have iH1 : Integrable (fun x => (F' x : ℂ) * u x + (F x : ℂ) * u1 x) := (h.h1.mul_int i0).add (h.h0.mul_int i1)
  have iH2 : Integrable (fun x => ((F'' x : ℂ) * u x + (F' x : ℂ) * u1 x) + ((F' x : ℂ) * u1 x + (F x : ℂ) * u2 x)) :=
    ((h.h2.mul_int i0).add (h.h1.mul_int i1)).add ((h.h1.mul_int i1).add (h.h0.mul_int i2))
  have mH := h.h0.mul_L2 m0
  have mH1 : MemLp (fun x => (F' x : ℂ) * u x + (F x : ℂ) * u1 x) 2 volume := (h.h1.mul_L2 m0).add (h.h0.mul_L2 m1)
  have e0' : mG volume a w = F2 (m0.toLp _) := by rw [← sw_toLp]; exact e0
  have e1' : mG volume b w = F2 (m1.toLp _) := by rw [← sw_toLp]; exact e1
  have eS : TF F' (mG volume a w) + TF F (mG volume b w) = F2 (mH1.toLp _) := by
    rw [e0', e1', TF_F2 h.h1, TF_F2 h.h0, ← map_add]
    congr 1
  rw [eS, e0', TF_F2 h.h0]
  apply Lp.ext
  filter_upwards [mG_ae zero_le_one (wt_BM hκ) (F2 (mH1.toLp _)), mG_ae zero_le_one (wt1_BM hκ) (F2 (mH.toLp _)), F2_eq iH1 mH1, F2_eq iH mH] with ξ a1 a2 a3 a4
  have e9 := (fou_two (κ := κ) iH iH1 iH2 hH0 hH1 ξ).2
  rw [a1, a2, a3, a4, e9]; ring

variable {k : ℝ}

theorem slice_smul_y {m m' : ℝ × ℤ → ℂ} (h1 : Bd m) (h2 : Bd m') (h : ∀ p, m' p = (zy k p : ℂ) * Complex.I * m p) (n : ℤ) (f : LG) :
    slice n (mG μZ m' f) = (((k * n : ℝ) : ℂ) * Complex.I) • slice n (mG μZ m f) := by
  apply Lp.ext
  obtain ⟨C, hC, b1⟩ := h1; obtain ⟨C', hC', b2⟩ := h2
  filter_upwards [slice_ae n (mG μZ m' f), slice_ae n (mG μZ m f), ae_G.1 (mG_ae hC b1 f) n, ae_G.1 (mG_ae hC' b2 f) n,
    Lp.coeFn_smul (((k * n : ℝ) : ℂ) * Complex.I) (slice n (mG μZ m f))] with ξ a1 a2 a3 a4 a5
  rw [a1, a4, a5, Pi.smul_apply, a2, a3, h, smul_eq_mul]; unfold zy; ring

/-- multiplication by `F(x)` commutes with `∂_y` -/
theorem TH_dy {F F' F'' : ℝ → ℝ} (f : LG) : (TH k F F' F'' (mG μZ (dy k) f) : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => (zy k p : ℂ) * Complex.I * TH k F F' F'' (mG μZ (sg k) f) p := by
  rw [EventuallyEq, ae_G]
  intro n
  have e : slice n (TH k F F' F'' (mG μZ (dy k) f)) = (((k * n : ℝ) : ℂ) * Complex.I) • slice n (TH k F F' F'' (mG μZ (sg k) f)) := by
    rw [slice_TH, slice_TH, slice_smul_y (sg_Bd k) (dy_Bd k) (fun p => rfl), map_smul]
  filter_upwards [slice_ae n (TH k F F' F'' (mG μZ (dy k) f)), slice_ae n (TH k F F' F'' (mG μZ (sg k) f)),
    Lp.coeFn_smul (((k * n : ℝ) : ℂ) * Complex.I) (slice n (TH k F F' F'' (mG μZ (sg k) f)))] with ξ a1 a2 a3
  rw [← a1, e, a3, Pi.smul_apply, a2, smul_eq_mul]; rfl

/-- product rule for `∂_x (F u)` -/
theorem TH_dx {F F1 F2 F3 : ℝ → ℝ} (h1 : C2b F F1 F2) (h2 : C2b F1 F2 F3) (f : LG) :
    (↑↑(TH k F1 F2 F3 (mG μZ (sg k) f) + TH k F F1 F2 (mG μZ (dx k) f)) : ℝ × ℤ → ℂ) =ᵐ[μZ] fun p => (zx p : ℂ) * Complex.I * TH k F F1 F2 (mG μZ (sg k) f) p := by
  rw [EventuallyEq, ae_G]
  intro n
  set κ := 1 + (k * n) ^ 2 with hκd
  have hκ : 1 ≤ κ := by rw [hκd]; nlinarith [sq_nonneg (k * (n:ℝ))]
  set φ := slice n (mG μZ (sg k) f) with hφ
  have hφ' : slice n (mG μZ (dx k) f) =ᵐ[volume] fun ξ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * φ ξ := by
    obtain ⟨C, hC, b1⟩ := sg_Bd k; obtain ⟨C', hC', b2⟩ := dx_Bd k
    filter_upwards [slice_ae n (mG μZ (dx k) f), slice_ae n (mG μZ (sg k) f), ae_G.1 (mG_ae hC b1 f) n, ae_G.1 (mG_ae hC' b2 f) n] with ξ a1 a2 a3 a4
    rw [a1, a4, hφ, a2, a3]; unfold dx sg zx; ring
  have hpos : ∀ ξ : ℝ, 0 < κ + (2 * Real.pi * ξ) ^ 2 := fun ξ => by positivity
  have eb : mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) (slice n (mG μZ (dx k) f)) =
      mG volume (fun ξ : ℝ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) φ := by
    apply Lp.ext
    filter_upwards [mG_ae zero_le_one (wt_BM hκ) (slice n (mG μZ (dx k) f)), mG_ae zero_le_one (wt1_BM hκ) φ, hφ'] with ξ a1 a2 a3
    rw [a1, a2, a3]; ring
  have key := TF_dx hκ h1 φ
  rw [← eb, ← T1_comm hκ h1, ← T1_comm hκ h2, ← T1_comm hκ h1, ← map_add] at key
  have e2 : slice n (TH k F1 F2 F3 (mG μZ (sg k) f) + TH k F F1 F2 (mG μZ (dx k) f)) = T1 κ F1 F2 F3 φ + T1 κ F F1 F2 (slice n (mG μZ (dx k) f)) := by
    rw [map_add, slice_TH, slice_TH]
  set S := T1 κ F1 F2 F3 φ + T1 κ F F1 F2 (slice n (mG μZ (dx k) f)) with hS
  filter_upwards [slice_ae n (TH k F1 F2 F3 (mG μZ (sg k) f) + TH k F F1 F2 (mG μZ (dx k) f)), slice_ae n (TH k F F1 F2 (mG μZ (sg k) f)),
    mG_ae zero_le_one (wt_BM hκ) (mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) S), mG_ae zero_le_one (wt_BM hκ) S,
    mG_ae zero_le_one (wt1_BM hκ) (mG volume (fun ξ : ℝ => (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ)) (T1 κ F F1 F2 φ)), mG_ae zero_le_one (wt_BM hκ) (T1 κ F F1 F2 φ)] with ξ a1 a2 a3 a4 a5 a6
  have hne : (((κ + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 (hpos ξ)).ne'
  have a7 : (T1 κ F F1 F2 φ : ℝ → ℂ) ξ = TH k F F1 F2 (mG μZ (sg k) f) (ξ, n) := by rw [← a2, slice_TH]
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
