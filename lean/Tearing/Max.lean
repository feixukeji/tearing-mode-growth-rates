import Tearing.VA13

/-! # The constants `λ_*`, `κ_*`, `c_*` of Theorem B -/

open MeasureTheory Set Filter Topology

namespace Tearing

noncomputable section

/-- digamma function `Ψ = Γ'/Γ` -/
def Psi (x : ℝ) : ℝ := deriv Real.Gamma x / Real.Gamma x

theorem logGamma_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x => Real.log (Real.Gamma x)) (Psi x) x := by
  have h1 : DifferentiableAt ℝ Real.Gamma x := by
    refine Real.differentiableAt_Gamma fun m h => ?_
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact h1.hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne'

theorem q_concave (h : ℝ) (hh : 0 < h) : ConcaveOn ℝ (Ioi 0) (fun t => Real.log t - Real.log (t + h)) := by
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivAt (fun t => Real.log t - Real.log (t + h)) (1 / t - 1 / (t + h)) t := fun t ht => by
    have ht : 0 < t := ht
    have h1 := Real.hasDerivAt_log ht.ne'
    have h2 : HasDerivAt (fun t => Real.log (t + h)) (1 / (t + h)) t := by
      have := ((hasDerivAt_id t).add_const h).log (by simp; positivity)
      simpa using this
    convert h1.sub h2 using 1; rw [one_div]
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]; exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro a ha b hb hab
    have ha : 0 < a := ha; have hb : 0 < b := hb
    rw [(hd a ha).deriv, (hd b hb).deriv]
    have e : ∀ t : ℝ, 0 < t → 1 / t - 1 / (t + h) = h / (t * (t + h)) := fun t ht => by field_simp; ring
    rw [e a ha, e b hb]; gcongr

/-- `log Γ(a+½) - log Γ(a)` is concave -/
theorem logR_concave : ConcaveOn ℝ (Ioi 0) (fun a => Real.log (Real.Gamma (a + 1/2)) - Real.log (Real.Gamma a)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx : 0 < x := hx; have hy : 0 < y := hy
  have hxy : 0 < a • x + b • y := (convex_Ioi (0:ℝ)) (mem_Ioi.2 hx) (mem_Ioi.2 hy) ha hb hab
  have lim : ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ => Real.BohrMollerup.logGammaSeq (t + 1/2) n - Real.BohrMollerup.logGammaSeq t n) atTop
      (𝓝 (Real.log (Real.Gamma (t + 1/2)) - Real.log (Real.Gamma t))) := fun t ht =>
    (Real.BohrMollerup.tendsto_log_gamma (by linarith)).sub (Real.BohrMollerup.tendsto_log_gamma ht)
  refine le_of_tendsto_of_tendsto' (((lim x hx).const_smul a).add ((lim y hy).const_smul b)) (lim _ hxy) fun n => ?_
  have e : ∀ t : ℝ, Real.BohrMollerup.logGammaSeq (t + 1/2) n - Real.BohrMollerup.logGammaSeq t n =
      1 / 2 * Real.log n + ∑ m ∈ Finset.range (n + 1), (Real.log (t + m) - Real.log (t + m + 1/2)) := fun t => by
    unfold Real.BohrMollerup.logGammaSeq
    rw [Finset.sum_sub_distrib]
    have : ∑ m ∈ Finset.range (n + 1), Real.log (t + 1/2 + m) = ∑ m ∈ Finset.range (n + 1), Real.log (t + m + 1/2) :=
      Finset.sum_congr rfl fun m _ => by ring_nf
    rw [this]; ring
  rw [e, e, e]
  have hs : a • ∑ m ∈ Finset.range (n + 1), (Real.log (x + m) - Real.log (x + m + 1/2)) + b • ∑ m ∈ Finset.range (n + 1), (Real.log (y + m) - Real.log (y + m + 1/2))
      ≤ ∑ m ∈ Finset.range (n + 1), (Real.log (a • x + b • y + m) - Real.log (a • x + b • y + m + 1/2)) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have := (q_concave (1/2) (by norm_num)).2 (mem_Ioi.2 (add_pos_of_pos_of_nonneg hx hm)) (mem_Ioi.2 (add_pos_of_pos_of_nonneg hy hm)) ha hb hab
    have e2 : a • (x + m) + b • (y + m) = a • x + b • y + m := by
      simp only [smul_eq_mul]; linear_combination (m:ℝ) * hab
    simp only [e2] at this
    exact this
  simp only [smul_add, smul_eq_mul] at hs ⊢
  have : a * (1 / 2 * Real.log n) + b * (1 / 2 * Real.log n) = 1 / 2 * Real.log n := by linear_combination (1 / 2 * Real.log n) * hab
  linarith

/-- `log` of `m^{1/2}(1-m)Γ((m+5)/4)/Γ((m+3)/4)` -/
def ell (m : ℝ) : ℝ := (1 / 2 * Real.log m + Real.log (1 - m)) + (Real.log (Real.Gamma ((m + 3) / 4 + 1/2)) - Real.log (Real.Gamma ((m + 3) / 4)))

theorem ell_strict : StrictConcaveOn ℝ (Ioo 0 1) ell := by
  have h1 : StrictConcaveOn ℝ (Ioo (0:ℝ) 1) (fun m => 1 / 2 * Real.log m + Real.log (1 - m)) := by
    have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun m => 1 / 2 * Real.log m + Real.log (1 - m)) (1 / 2 * (1 / t) - 1 / (1 - t)) t := fun t ht => by
      have h1 := (Real.hasDerivAt_log ht.1.ne').const_mul (1/2)
      have h2 : HasDerivAt (fun m : ℝ => Real.log (1 - m)) (-1 / (1 - t)) t :=
        ((hasDerivAt_id t).const_sub 1).log (by have := ht.2; simp only [id]; linarith)
      convert h1.add h2 using 1; rw [one_div t]; ring
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioo]
    intro a ha b hb hab
    rw [(hd a ha).deriv, (hd b hb).deriv]
    have := ha.1; have := hb.2
    have q1 : 1 / b < 1 / a := by gcongr
    have q2 : 1 / (1 - a) < 1 / (1 - b) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith
  have h2 : ConcaveOn ℝ (Ioo (0:ℝ) 1) (fun m => Real.log (Real.Gamma ((m + 3) / 4 + 1/2)) - Real.log (Real.Gamma ((m + 3) / 4))) := by
    refine ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have := logR_concave.2 (show (x + 3) / 4 ∈ Ioi (0:ℝ) from by have := hx.1; exact (by linarith : (0:ℝ) < (x + 3) / 4))
      (show (y + 3) / 4 ∈ Ioi (0:ℝ) from by have := hy.1; exact (by linarith : (0:ℝ) < (y + 3) / 4)) ha hb hab
    have e2 : a • ((x + 3) / 4) + b • ((y + 3) / 4) = (a • x + b • y + 3) / 4 := by
      simp only [smul_eq_mul]; linear_combination (3/4) * hab
    simp only [e2] at this
    exact this
  exact h1.add_concaveOn h2

theorem ell_deriv {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    HasDerivAt ell (1 / 4 * (2 / m - 4 / (1 - m) + Psi ((m + 5) / 4) - Psi ((m + 3) / 4))) m := by
  have h1 := (Real.hasDerivAt_log hm.1.ne').const_mul (1/2)
  have h2 : HasDerivAt (fun m : ℝ => Real.log (1 - m)) (-1 / (1 - m)) m :=
    ((hasDerivAt_id m).const_sub 1).log (by have := hm.2; simp only [id]; linarith)
  have a1 : HasDerivAt (fun m : ℝ => (m + 3) / 4) (1 / 4) m := ((hasDerivAt_id m).add_const 3).div_const 4
  have a2 : HasDerivAt (fun m : ℝ => (m + 3) / 4 + 1/2) (1 / 4) m := a1.add_const _
  have hp := hm.1
  have h3 := hd_comp (g := fun m : ℝ => (m + 3) / 4) (logGamma_deriv (x := (m + 3) / 4) (by linarith)) a1
  have h4 := hd_comp (g := fun m : ℝ => (m + 3) / 4 + 1/2) (logGamma_deriv (x := (m + 3) / 4 + 1/2) (by linarith)) a2
  have := (h1.add h2).add (h4.sub h3)
  refine this.congr_deriv ?_
  rw [show (m + 5) / 4 = (m + 3) / 4 + 1/2 by ring]
  have h6 := hm.1; have h7 := hm.2
  have h8 : 1 - m ≠ 0 := by linarith
  field_simp; ring

/-- `W(m) = m^{1/2}(1-m)Γ((m+5)/4)/Γ((m+3)/4)` -/
def Wm (m : ℝ) : ℝ := √m * (1 - m) * (Real.Gamma ((m + 3) / 4 + 1/2) / Real.Gamma ((m + 3) / 4))

theorem Wm_cont : ContinuousOn Wm (Icc 0 1) := by
  intro m hm
  have h0 := hm.1
  have g1 : ContinuousAt (fun m : ℝ => Real.Gamma ((m + 3) / 4)) m :=
    ContinuousAt.comp (f := fun m : ℝ => (m + 3) / 4) (gamma_cont (by linarith : (0:ℝ) < (m + 3) / 4)) (by fun_prop)
  have g2 : ContinuousAt (fun m : ℝ => Real.Gamma ((m + 3) / 4 + 1/2)) m :=
    ContinuousAt.comp (f := fun m : ℝ => (m + 3) / 4 + 1/2) (gamma_cont (by linarith : (0:ℝ) < (m + 3) / 4 + 1/2)) (by fun_prop)
  have hne : Real.Gamma ((m + 3) / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have g3 : ContinuousAt (fun m : ℝ => √m * (1 - m)) m := by fun_prop
  exact (g3.mul (g2.div g1 hne)).continuousWithinAt

theorem Wm_pos {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) : 0 < Wm m := by
  have h1 := hm.1; have h2 := hm.2
  have g1 : 0 < Real.Gamma ((m + 3) / 4) := Real.Gamma_pos_of_pos (by linarith)
  have g2 : 0 < Real.Gamma ((m + 3) / 4 + 1/2) := Real.Gamma_pos_of_pos (by linarith)
  have : 0 < 1 - m := by linarith
  unfold Wm; positivity

theorem Wm_log {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) : Real.log (Wm m) = ell m := by
  have h1 := hm.1; have h2 := hm.2
  have g1 : 0 < Real.Gamma ((m + 3) / 4) := Real.Gamma_pos_of_pos (by linarith)
  have g2 : 0 < Real.Gamma ((m + 3) / 4 + 1/2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < 1 - m := by linarith
  have h4 : 0 < √m := Real.sqrt_pos.2 h1
  unfold Wm ell
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul h4.ne' h3.ne', Real.log_div g2.ne' g1.ne', Real.log_sqrt h1.le]; ring

/-- the unique maximum in the variable `m = λ^{3/2}` -/
theorem mS_exists : ∃ m ∈ Ioo (0:ℝ) 1, (∀ m' ∈ Icc (0:ℝ) 1, m' ≠ m → Wm m' < Wm m) ∧
    ∀ m' ∈ Ioo (0:ℝ) 1, 2 / m' - 4 / (1 - m') + Psi ((m' + 5) / 4) - Psi ((m' + 3) / 4) = 0 ↔ m' = m := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by simp⟩ : (Icc (0:ℝ) 1).Nonempty) Wm_cont
  have h12 : 0 < Wm m := lt_of_lt_of_le (Wm_pos (m := 1/2) (by norm_num)) (hmax (by norm_num))
  have hm' : m ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hm.1 fun h => ?_, lt_of_le_of_ne hm.2 fun h => ?_⟩
    · rw [← h] at h12; simp [Wm] at h12
    · rw [h] at h12; simp [Wm] at h12
  have hell : IsMaxOn ell (Ioo 0 1) m := fun m' hm2 => by
    change ell m' ≤ ell m
    rw [← Wm_log hm2, ← Wm_log hm']
    exact Real.log_le_log (Wm_pos hm2) (hmax ⟨hm2.1.le, hm2.2.le⟩)
  have huniq : ∀ m' ∈ Ioo (0:ℝ) 1, m' ≠ m → ell m' < ell m := fun m' hm2 hne =>
    lt_of_le_of_ne (hell hm2) fun h => hne (ell_strict.eq_of_isMaxOn (fun x hx => (hell hx).trans h.ge) hell hm2 hm')
  refine ⟨m, hm', fun m' hm2 hne => ?_, fun m' hm2 => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_cases h : m' ∈ Ioo (0:ℝ) 1
    · have := huniq m' h hne
      rw [← Wm_log h, ← Wm_log hm'] at this
      exact (Real.log_lt_log_iff (Wm_pos h) h12).1 this
    · have : m' = 0 ∨ m' = 1 := by
        by_contra hcon; push Not at hcon
        exact h ⟨lt_of_le_of_ne hm2.1 hcon.1.symm, lt_of_le_of_ne hm2.2 hcon.2⟩
      rcases this with h | h <;> · rw [h]; simpa [Wm] using h12
  · -- a critical point of a concave function is a maximum
    by_contra hne
    have h1 := ell_deriv hm2
    rw [h, mul_zero] at h1
    have hlt := huniq m' hm2 hne
    have h2 : IsMaxOn ell (Ioo 0 1) m' := by
      have hc := ell_strict.concaveOn
      intro x hx
      change ell x ≤ ell m'
      rcases lt_trichotomy x m' with hxm | hxm | hxm
      · have := hc.le_slope_of_hasDerivAt hx hm2 hxm h1
        rw [slope_def_field, le_div_iff₀ (by linarith), zero_mul] at this; linarith
      · rw [hxm]
      · have := hc.slope_le_of_hasDerivAt hm2 hx hxm h1
        rw [slope_def_field, div_le_iff₀ (by linarith), zero_mul] at this; linarith
    exact absurd (h2 hm') (not_le.2 hlt)
  · rw [h]
    have h1 := (hell.isLocalMax (isOpen_Ioo.mem_nhds hm')).hasDerivAt_eq_zero (ell_deriv hm')
    linarith

/-- the left side of the equation for `λ_*` -/
def Estar (l : ℝ) : ℝ := 2 / l ^ (3/2:ℝ) - 4 / (1 - l ^ (3/2:ℝ)) + Psi ((l ^ (3/2:ℝ) + 5) / 4) - Psi ((l ^ (3/2:ℝ) + 3) / 4)

theorem Hd_sq {l : ℝ} (hl : 0 < l) : l ^ 2 * Hd l = 4 / Real.pi * Wm (l ^ (3/2:ℝ)) := by
  have hπ := Real.pi_pos
  have ha := al_gt hl
  have g1 : 0 < Real.Gamma (al l + 1) := Real.Gamma_pos_of_pos (by linarith)
  have g2 : 0 < Real.Gamma (al l + 3/2) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < √l := Real.sqrt_pos.2 hl
  have h5 : 1 - l ^ (3/2:ℝ) = -4 * al l := by unfold al; ring
  have h6 : √(l ^ (3/2:ℝ)) = l ^ (3/4:ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl.le]; norm_num
  have h7 : l ^ (7/4:ℝ) * l ^ (3/4:ℝ) = l ^ 2 * √l := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hl, ← Real.rpow_two, ← Real.rpow_add hl]; norm_num
  have h8 : 0 < l ^ (7/4:ℝ) := by positivity
  rw [Hd_eq hl]
  unfold Wm vn
  rw [h6, h5, show (l ^ (3/2:ℝ) + 3) / 4 + 1/2 = al l + 3/2 by unfold al; ring, show (l ^ (3/2:ℝ) + 3) / 4 = al l + 1 by unfold al; ring]
  set G1 := Real.Gamma (al l + 1)
  set G2 := Real.Gamma (al l + 3/2)
  have : l ^ 2 * √l * 8 = 8 * (l ^ (7/4:ℝ) * l ^ (3/4:ℝ)) := by rw [h7]; ring
  field_simp
  linear_combination (-2 * al l) * this

theorem m_bij : ∀ m ∈ Ioo (0:ℝ) 1, ∃ l ∈ Ioo (0:ℝ) 1, l ^ (3/2:ℝ) = m := fun m hm => by
  refine ⟨m ^ (2/3:ℝ), ⟨Real.rpow_pos_of_pos hm.1 _, Real.rpow_lt_one hm.1.le hm.2 (by norm_num)⟩, ?_⟩
  rw [← Real.rpow_mul hm.1.le]; norm_num

theorem lamS_exists : ∃! l : ℝ, l ∈ Ioo (0:ℝ) 1 ∧ Estar l = 0 := by
  obtain ⟨m, hm, -, h2⟩ := mS_exists
  obtain ⟨l, hl, e⟩ := m_bij m hm
  refine ⟨l, ⟨hl, ?_⟩, fun l' ⟨hl', h'⟩ => ?_⟩
  · unfold Estar; rw [e]; exact (h2 m hm).2 rfl
  · have hm' : l' ^ (3/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨Real.rpow_pos_of_pos hl'.1 _, Real.rpow_lt_one hl'.1.le hl'.2 (by norm_num)⟩
    have := (h2 _ hm').1 h'
    rw [← e] at this
    exact (Real.rpow_left_inj hl'.1.le hl.1.le (by norm_num)).1 this

/-- `λ_*` -/
def lamS : ℝ := lamS_exists.choose
theorem lamS_mem : lamS ∈ Ioo (0:ℝ) 1 := lamS_exists.choose_spec.1.1
theorem lamS_eq : Estar lamS = 0 := lamS_exists.choose_spec.1.2

/-- `λ_*` is the unique maximizer of `λ²H(λ)` on `(0,1]` -/
theorem lamS_max {l : ℝ} (h0 : 0 < l) (h1 : l ≤ 1) (hne : l ≠ lamS) : l ^ 2 * Hd l < lamS ^ 2 * Hd lamS := by
  obtain ⟨m, hm, h3, h2⟩ := mS_exists
  have hS := lamS_mem
  have hmS : lamS ^ (3/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨Real.rpow_pos_of_pos hS.1 _, Real.rpow_lt_one hS.1.le hS.2 (by norm_num)⟩
  have e := (h2 _ hmS).1 lamS_eq
  rw [Hd_sq h0, Hd_sq hS.1, e]
  have hπ := Real.pi_pos
  gcongr
  refine h3 _ ⟨by positivity, Real.rpow_le_one h0.le h1 (by norm_num)⟩ fun h => hne ?_
  rw [← e] at h
  exact (Real.rpow_left_inj h0.le hS.1.le (by norm_num)).1 h

theorem Hd_lamS_pos : 0 < Hd lamS := by
  have := Hd_lt lamS_mem.1 lamS_mem.2
  rwa [Hd_one] at this

/-- `κ_* = b^{5/4} B^{-3/2} H(λ_*)^{3/4}` -/
def kapS (b B : ℝ) : ℝ := b ^ (5/4:ℝ) * B ^ (-(3/2):ℝ) * Hd lamS ^ (3/4:ℝ)
/-- `c_* = λ_* (b κ_*)^{2/3}` -/
def cS (b B : ℝ) : ℝ := lamS * (b * kapS b B) ^ (2/3:ℝ)

/-- the limit curve `Γ(κ) = (bκ)^{2/3} λ(B² b^{-5/3} κ^{4/3})` -/
def Gam (b B κ : ℝ) : ℝ := (b * κ) ^ (2/3:ℝ) * lam (B ^ 2 * b ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ))

theorem kapS_pos {b B : ℝ} (hb : 0 < b) (hB : 0 < B) : 0 < kapS b B := by
  have := Hd_lamS_pos; unfold kapS; positivity
theorem cS_pos {b B : ℝ} (hb : 0 < b) (hB : 0 < B) : 0 < cS b B := by
  have := kapS_pos hb hB; have := lamS_mem.1; unfold cS; positivity

theorem Gam_sq {b B κ : ℝ} (hb : 0 < b) (hB : 0 < B) (hκ : 0 < κ) :
    Gam b B κ ^ 2 = b ^ 3 / B ^ 2 * (lam (B ^ 2 * b ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ)) ^ 2 * Hd (lam (B ^ 2 * b ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ)))) := by
  have hμ : 0 ≤ B ^ 2 * b ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ) := by positivity
  rw [(lam_spec hμ).2.2]
  unfold Gam
  have e1 : ((b * κ) ^ (2/3:ℝ)) ^ 2 = b ^ (4/3:ℝ) * κ ^ (4/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow hb.le hκ.le]; norm_num
  have e2 : b ^ 3 * b ^ (-(5/3):ℝ) = b ^ (4/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hb]; norm_num
  rw [mul_pow, e1, ← e2]; field_simp

theorem mu_kapS {b B : ℝ} (hb : 0 < b) (hB : 0 < B) : B ^ 2 * b ^ (-(5/3):ℝ) * kapS b B ^ (4/3:ℝ) = Hd lamS := by
  have hH := Hd_lamS_pos
  unfold kapS
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hb.le, ← Real.rpow_mul hB.le,
    ← Real.rpow_mul hH.le]
  norm_num
  have e1 : b ^ (-(5/3):ℝ) * b ^ (5/3:ℝ) = 1 := by rw [← Real.rpow_add hb]; norm_num
  rw [show B ^ 2 * b ^ (-(5/3):ℝ) * (b ^ (5/3:ℝ) * (B ^ 2)⁻¹ * Hd lamS) = (b ^ (-(5/3):ℝ) * b ^ (5/3:ℝ)) * (B ^ 2 * (B ^ 2)⁻¹) * Hd lamS by ring, e1,
    mul_inv_cancel₀ (by positivity)]; ring

theorem Gam_kapS {b B : ℝ} (hb : 0 < b) (hB : 0 < B) : Gam b B (kapS b B) = cS b B := by
  unfold Gam cS
  rw [mu_kapS hb hB, lam_Hd lamS_mem.1 lamS_mem.2.le, mul_comm]

/-- `κ_*` is the unique maximizer of the limit curve, with value `c_*` -/
theorem Gam_lt {b B κ : ℝ} (hb : 0 < b) (hB : 0 < B) (hκ : 0 < κ) (hne : κ ≠ kapS b B) : Gam b B κ < cS b B := by
  have hc := cS_pos hb hB
  have hkS := kapS_pos hb hB
  refine lt_of_pow_lt_pow_left₀ 2 hc.le ?_
  rw [← Gam_kapS hb hB, Gam_sq hb hB hκ, Gam_sq hb hB hkS, mu_kapS hb hB, lam_Hd lamS_mem.1 lamS_mem.2.le]
  have hμ : 0 ≤ B ^ 2 * b ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ) := by positivity
  obtain ⟨p1, p2, p3⟩ := lam_spec hμ
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  refine lamS_max p1 p2 fun h => hne ?_
  rw [h, ← mu_kapS hb hB] at p3
  have h1 : 0 < B ^ 2 * b ^ (-(5/3):ℝ) := by positivity
  have h2 := mul_left_cancel₀ h1.ne' p3
  exact ((Real.rpow_left_inj hkS.le hκ.le (by norm_num)).1 h2).symm

theorem Gam_cont {b B : ℝ} (hb : 0 < b) : ContinuousOn (Gam b B) (Ioi 0) := by
  intro κ hκ
  have hκ : 0 < κ := hκ
  unfold Gam
  refine ContinuousWithinAt.mul ?_ ?_
  · exact ((continuous_const.mul continuous_id).continuousAt.rpow_const (Or.inl (by have := mul_pos hb hκ; exact this.ne'))).continuousWithinAt
  · have h1 : ContinuousWithinAt (fun κ : ℝ => B ^ 2 * b ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ)) (Ioi 0) κ :=
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hκ.ne'))).continuousWithinAt
    refine ContinuousWithinAt.comp (t := Ici 0) (lam_cont _ (show (0:ℝ) ≤ _ by positivity)) h1 fun x hx => ?_
    have hx : 0 < x := hx
    exact (by positivity : (0:ℝ) ≤ B ^ 2 * b ^ (-(5/3):ℝ) * x ^ (4/3:ℝ))

end

end Tearing
