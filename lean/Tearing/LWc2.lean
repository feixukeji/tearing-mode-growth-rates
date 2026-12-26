import Tearing.LWc1

/-! # Sup-norm bounds for the constant-resistivity problem; `|z| ≤ K k` for every eigenvalue -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- sup norm of an `H¹` function -/
def sN (u : H1) : ℝ := ⨆ x : ℝ, ‖H1.f u x‖

theorem sN_bdd (u : H1) : BddAbove (range fun x : ℝ => ‖H1.f u x‖) := ⟨‖u‖, by rintro _ ⟨x, rfl⟩; exact H1.f_norm_le u x⟩
theorem le_sN (u : H1) (x : ℝ) : ‖H1.f u x‖ ≤ sN u := le_ciSup (sN_bdd u) x
theorem sN_nonneg (u : H1) : 0 ≤ sN u := (norm_nonneg _).trans (le_sN u 0)
theorem sN_le {u : H1} {a : ℝ} (h : ∀ x, 0 ≤ x → ‖H1.f u x‖ ≤ a) : sN u ≤ a :=
  ciSup_le fun x => by rw [H1.f_max]; exact h _ (le_max_right _ _)
theorem eq_zero_of_sN {u : H1} (h : sN u ≤ 0) : u = 0 := H1.eq_of_f fun x _ => by
  have := (le_sN u x).trans h
  rw [norm_le_zero_iff.1 this]
  have : H1.f (0 : H1) x = 0 := (H1.ev x).map_zero
  rw [this]

theorem exists_sqrt {w : ℂ} (hw : 0 < w.re) : ∃ β : ℂ, β ^ 2 = w ∧ 0 < β.re ∧ ‖β‖ ≤ 2 * β.re := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  obtain ⟨γ, hγ⟩ : ∃ γ : ℂ, w = γ ^ 2 := ⟨w ^ (((2:ℕ):ℂ)⁻¹), (Complex.cpow_nat_inv_pow w two_ne_zero).symm⟩
  have hre : w.re = γ.re ^ 2 - γ.im ^ 2 := by rw [hγ, sq, Complex.mul_re]; ring
  have key : ∀ β : ℂ, β ^ 2 = w → 0 < β.re → ‖β‖ ≤ 2 * β.re := by
    intro β hβ h
    have h1 : w.re = β.re ^ 2 - β.im ^ 2 := by rw [← hβ, sq, Complex.mul_re]; ring
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
  have hne : γ.re ≠ 0 := fun h => by rw [h] at hre; nlinarith [sq_nonneg γ.im]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨-γ, by rw [neg_sq]; exact hγ.symm, by simpa using h, key _ (by rw [neg_sq]; exact hγ.symm) (by simpa using h)⟩
  · exact ⟨γ, hγ.symm, h, key _ hγ.symm h⟩

/-- `ψ'' = β²ψ + s` -/
theorem nb {ψ ψ1 : H1} {β : ℂ} (hr : 0 < β.re) (e1 : ∀ᵐ x ∂μp, H1.d ψ x = H1.f ψ1 x) {s : ℝ → ℂ}
    (e2 : ∀ᵐ x ∂μp, H1.d ψ1 x = β ^ 2 * H1.f ψ x + s x) {G : ℝ → ℝ} (hG : IntegrableOn G (Ioi 0)) (hG0 : ∀ y > 0, 0 ≤ G y) {M I : ℝ}
    (hM : 0 ≤ M) (hI : ∫ y in Ioi (0:ℝ), G y ≤ I) (hh : ∀ᵐ y ∂μp, ‖s y‖ ≤ G y + M) {x : ℝ} (hx : 0 ≤ x) :
    ‖β‖ * ‖H1.f ψ x‖ ≤ ‖H1.f ψ1 0‖ + 2 * (I + M / β.re) ∧ ‖H1.f ψ1 x‖ ≤ ‖H1.f ψ1 0‖ + 2 * (I + M / β.re) := by
  have a1 : ∀ᵐ x ∂μp, H1.d (ψ1 + β • ψ) x = β * H1.f (ψ1 + β • ψ) x + s x := by
    have e : H1.d (ψ1 + β • ψ) = H1.d ψ1 + β • H1.d ψ := by rw [map_add, map_smul]
    rw [e]
    filter_upwards [Lp.coeFn_add (H1.d ψ1) (β • H1.d ψ), Lp.coeFn_smul β (H1.d ψ), e1, e2] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, H1.f_add, H1.f_smul, smul_eq_mul]; ring
  have a2 : ∀ᵐ x ∂μp, H1.d (ψ1 + (-β) • ψ) x = -(β * H1.f (ψ1 + (-β) • ψ) x) + s x := by
    have e : H1.d (ψ1 + (-β) • ψ) = H1.d ψ1 + (-β) • H1.d ψ := by rw [map_add, map_smul]
    rw [e]
    filter_upwards [Lp.coeFn_add (H1.d ψ1) ((-β) • H1.d ψ), Lp.coeFn_smul (-β) (H1.d ψ), e1, e2] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, H1.f_add, H1.f_smul, smul_eq_mul]; ring
  set T := I + M / β.re with hT
  have b1 : ∀ x, 0 ≤ x → ‖H1.f ψ1 x + β * H1.f ψ x‖ ≤ T := fun x hx => by
    have := fo1 hr a1 hG hG0 hM hI hh hx; rwa [H1.f_add, H1.f_smul] at this
  have b2 := fo2 hr a2 hG hG0 hM hI hh hx
  rw [H1.f_add, H1.f_smul, H1.f_add, H1.f_smul] at b2
  have b3 : ‖H1.f ψ1 0 + -β * H1.f ψ 0‖ ≤ 2 * ‖H1.f ψ1 0‖ + T := by
    rw [show H1.f ψ1 0 + -β * H1.f ψ 0 = 2 * H1.f ψ1 0 - (H1.f ψ1 0 + β * H1.f ψ 0) by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]; have := b1 0 le_rfl; linarith
  have b4 := b1 x hx
  have hT0 : 0 ≤ T := (norm_nonneg _).trans b4
  constructor
  · have : 2 * (‖β‖ * ‖H1.f ψ x‖) = ‖(H1.f ψ1 x + β * H1.f ψ x) - (H1.f ψ1 x + -β * H1.f ψ x)‖ := by
      rw [show (H1.f ψ1 x + β * H1.f ψ x) - (H1.f ψ1 x + -β * H1.f ψ x) = 2 * (β * H1.f ψ x) by ring, norm_mul, norm_mul, Complex.norm_ofNat]
    have h3 := norm_sub_le (H1.f ψ1 x + β * H1.f ψ x) (H1.f ψ1 x + -β * H1.f ψ x)
    linarith
  · have : 2 * ‖H1.f ψ1 x‖ = ‖(H1.f ψ1 x + β * H1.f ψ x) + (H1.f ψ1 x + -β * H1.f ψ x)‖ := by
      rw [show (H1.f ψ1 x + β * H1.f ψ x) + (H1.f ψ1 x + -β * H1.f ψ x) = 2 * H1.f ψ1 x by ring, norm_mul, Complex.norm_ofNat]
    have h3 := norm_add_le (H1.f ψ1 x + β * H1.f ψ x) (H1.f ψ1 x + -β * H1.f ψ x)
    linarith

/-- the pair `g' = p + r₂`, `p' = k²g + r₁`, `g(0) = 0` with integrable data -/
theorem gb {g p : H1} {k : ℝ} (hk : 0 < k) (h0 : H1.f g 0 = 0) {r1 r2 : ℝ → ℂ}
    (e1 : ∀ᵐ x ∂μp, H1.d g x = H1.f p x + r2 x) (e2 : ∀ᵐ x ∂μp, H1.d p x = k ^ 2 * H1.f g x + r1 x)
    {G : ℝ → ℝ} (hG : IntegrableOn G (Ioi 0)) (hG0 : ∀ y > 0, 0 ≤ G y) {I : ℝ} (hI : ∫ y in Ioi (0:ℝ), G y ≤ I)
    (hh : ∀ᵐ y ∂μp, ‖r1 y‖ + k * ‖r2 y‖ ≤ G y) {x : ℝ} (hx : 0 ≤ x) : ‖H1.f g x‖ ≤ 3 * I / (2 * k) := by
  have hkr : 0 < ((k:ℝ):ℂ).re := by simpa using hk
  have a1 : ∀ᵐ x ∂μp, H1.d (p + (k:ℂ) • g) x = (k:ℂ) * H1.f (p + (k:ℂ) • g) x + (r1 x + k * r2 x) := by
    have e : H1.d (p + (k:ℂ) • g) = H1.d p + (k:ℂ) • H1.d g := by rw [map_add, map_smul]
    rw [e]
    filter_upwards [Lp.coeFn_add (H1.d p) ((k:ℂ) • H1.d g), Lp.coeFn_smul (k:ℂ) (H1.d g), e1, e2] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, H1.f_add, H1.f_smul, smul_eq_mul]; ring
  have a2 : ∀ᵐ x ∂μp, H1.d (p + (-(k:ℂ)) • g) x = -((k:ℂ) * H1.f (p + (-(k:ℂ)) • g) x) + (r1 x - k * r2 x) := by
    have e : H1.d (p + (-(k:ℂ)) • g) = H1.d p + (-(k:ℂ)) • H1.d g := by rw [map_add, map_smul]
    rw [e]
    filter_upwards [Lp.coeFn_add (H1.d p) ((-(k:ℂ)) • H1.d g), Lp.coeFn_smul (-(k:ℂ)) (H1.d g), e1, e2] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, H1.f_add, H1.f_smul, smul_eq_mul]; ring
  have nk : ‖(k:ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  have h1' : ∀ᵐ y ∂μp, ‖r1 y + k * r2 y‖ ≤ G y + 0 := by
    filter_upwards [hh] with y hy
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, nk, add_zero]; exact hy
  have h2' : ∀ᵐ y ∂μp, ‖r1 y - k * r2 y‖ ≤ G y + 0 := by
    filter_upwards [hh] with y hy
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, nk, add_zero]; exact hy
  have b1 : ∀ x, 0 ≤ x → ‖H1.f p x + k * H1.f g x‖ ≤ I := fun x hx => by
    have := fo1 hkr a1 hG hG0 le_rfl hI h1' hx; rwa [H1.f_add, H1.f_smul, zero_div, add_zero] at this
  have b2 := fo2 hkr a2 hG hG0 le_rfl hI h2' hx
  rw [H1.f_add, H1.f_smul, H1.f_add, H1.f_smul, zero_div, add_zero, h0, mul_zero] at b2
  have b0 := b1 0 le_rfl
  rw [h0, mul_zero] at b0
  have b3 := b1 x hx
  have : 2 * (k * ‖H1.f g x‖) = ‖(H1.f p x + k * H1.f g x) - (H1.f p x + -k * H1.f g x)‖ := by
    rw [show (H1.f p x + k * H1.f g x) - (H1.f p x + -k * H1.f g x) = 2 * (k * H1.f g x) by ring, norm_mul, norm_mul, Complex.norm_ofNat, nk]
  have h3 := norm_sub_le (H1.f p x + k * H1.f g x) (H1.f p x + -k * H1.f g x)
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem ecx (hc : 0 < c) (a : ℝ) : IntegrableOn (fun x => a * Real.exp (-(c * x))) (Ioi 0) ∧ ∫ x in Ioi (0:ℝ), a * Real.exp (-(c * x)) ≤ a / c := by
  have h := exp_int c hc 0
  exact ⟨h.1.const_mul a, by rw [integral_const_mul, h.2]; simp; rw [div_eq_mul_inv]⟩

/-- `‖g‖ ≤ 3(C/c)‖ψ‖` -/
theorem g_bound (P : Prof c C) {k : ℝ} (hk : 0 < k) {ψ g p : H1} (h0 : H1.f g 0 = 0)
    (e1 : ∀ᵐ x ∂μp, H1.d g x = H1.f p x + 2 * P.F1 x * H1.f ψ x) (e2 : ∀ᵐ x ∂μp, H1.d p x = k ^ 2 * H1.f g x) :
    sN g ≤ 3 * (C / c) * sN ψ := by
  have hC := P.C_pos
  have hN := sN_nonneg ψ
  obtain ⟨i1, i2⟩ := ecx P.c_pos (k * (2 * C * sN ψ))
  refine sN_le fun x hx => ?_
  have := gb hk h0 (r1 := 0) (r2 := fun x => 2 * P.F1 x * H1.f ψ x) e1 (by simpa using e2) i1
    (fun y _ => by have := Real.exp_pos (-(c * y)); positivity) i2 (by
      filter_upwards [ae_μp_pos] with y hy
      have h1 := P.F1_dec y hy.le
      have h2 := le_sN ψ y
      rw [Pi.zero_apply, norm_zero, zero_add, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ k * (2 * (C * Real.exp (-(c * y))) * sN ψ) := by gcongr
        _ = _ := by ring) hx
  refine this.trans (le_of_eq ?_)
  have := P.c_pos
  field_simp

/-- every eigenvalue in the right half-plane satisfies `|z| ≤ K k`, for all `k, η > 0` -/
theorem z_le_k (P : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re)
    (h : z ∉ (Gc P.F P.V k η).resolventSet) : ‖z‖ ≤ 4 * C ^ 2 / c * k := by
  rw [Gc_resolvent_iff P hk hη hz] at h
  push Not at h
  obtain ⟨U, hU, hU0⟩ := h
  obtain ⟨ψ1, g, p, a0, b0, a1, a2, a3, a4, a5⟩ := lw_sys P (h := 0) (U := U) (fun W => by rw [hU W, inner_zero_right])
  have hc := P.c_pos; have hC := P.C_pos; have hC1 := P.C_ge; have hc1 := P.c_le
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => by rw [h] at hz; simp at hz
  set ψ := HH.p1 U
  set ξ := HH.x U
  set N := sN ψ
  set X := sN ξ
  have hN := sN_nonneg ψ
  have hX := sN_nonneg ξ
  have nk : ‖(k:ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  have nη : ‖(η:ℂ)‖ = η := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  -- displacement
  have g1 := g_bound P hk b0 a4 a5
  have x1 : ‖z‖ ^ 2 / k ^ 2 * X ≤ 4 * (C / c) * N := by
    have : X ≤ 4 * (C / c) * N / (‖z‖ ^ 2 / k ^ 2) := by
      refine sN_le fun x hx => ?_
      rw [le_div_iff₀ (by positivity)]
      have e := a3 x hx
      have e' : z ^ 2 / k ^ 2 * H1.f ξ x = H1.f g x - P.F x * H1.f ψ x := by rw [e]; ring
      have e2 := congrArg norm e'
      rw [norm_mul, norm_div, norm_pow, norm_pow, nk] at e2
      have e3 : ‖H1.f g x - P.F x * H1.f ψ x‖ ≤ 3 * (C / c) * N + C * N := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.F_nonneg hx)]
        gcongr
        · exact (le_sN g x).trans g1
        · exact P.F_le x hx
        · exact le_sN ψ x
      have e4 : C ≤ C / c := by rw [le_div_iff₀ hc]; nlinarith
      calc ‖H1.f ξ x‖ * (‖z‖ ^ 2 / k ^ 2) = ‖z‖ ^ 2 / k ^ 2 * ‖H1.f ξ x‖ := by ring
        _ ≤ 3 * (C / c) * N + C * N := e2.le.trans e3
        _ ≤ 3 * (C / c) * N + C / c * N := by gcongr
        _ = _ := by ring
    rw [le_div_iff₀ (by positivity)] at this; linarith
  -- flux
  have hw : 0 < ((k:ℂ) ^ 2 + z / η).re := by
    rw [Complex.add_re, Complex.div_ofReal_re, ← Complex.ofReal_pow, Complex.ofReal_re]; positivity
  obtain ⟨β, hβ, hr, hβr⟩ := exists_sqrt hw
  have hβn : ‖z‖ / η ≤ ‖β‖ ^ 2 := by
    rw [← norm_pow, hβ, show ‖z‖ / η = ‖z / (η:ℂ)‖ by rw [norm_div, nη]]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    have h1 : ((k:ℂ) ^ 2 + z / η).re = k ^ 2 + (z / η).re := by rw [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : ((k:ℂ) ^ 2 + z / η).im = (z / η).im := by rw [Complex.add_im, ← Complex.ofReal_pow, Complex.ofReal_im, zero_add]
    have h3 : 0 < (z / η).re := by rw [Complex.div_ofReal_re]; positivity
    rw [h1, h2]; nlinarith [sq_nonneg (k ^ 2), mul_pos (pow_pos hk 2) h3]
  have hβ0 : 0 < ‖β‖ := lt_of_lt_of_le hr (Complex.re_le_norm β)
  have p1 : N ≤ 4 * C * X := by
    refine sN_le fun x hx => ?_
    have := (nb hr a1 (s := fun x => -(z / η * (P.F x * H1.f ξ x))) (β := β) (by
        filter_upwards [a2, Lp.coeFn_zero ℂ 2 μp] with x hx h0
        rw [hx, h0, hβ, Pi.zero_apply]; ring) (G := 0) (I := 0) (M := ‖z‖ / η * (C * X)) integrableOn_zero (fun _ _ => le_rfl) (by positivity)
      (by simp) (by
        filter_upwards [ae_μp_pos] with y hy
        rw [norm_neg, norm_mul, norm_mul, norm_div, nη, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.F_nonneg hy.le), Pi.zero_apply, zero_add]
        gcongr
        · exact P.F_le y hy.le
        · exact le_sN ξ y) hx).1
    rw [a0, norm_zero, zero_add, zero_add] at this
    have h2 : ‖β‖ * (‖β‖ * ‖H1.f ψ x‖) ≤ ‖β‖ ^ 2 * (4 * C * X) := by
      calc _ ≤ ‖β‖ * (2 * (‖z‖ / η * (C * X) / β.re)) := by gcongr
        _ = ‖β‖ * (2 * (‖z‖ / η * (C * X))) / β.re := by ring
        _ ≤ (2 * β.re) * (2 * (‖z‖ / η * (C * X))) / β.re := by gcongr
        _ = ‖z‖ / η * (4 * C * X) := by field_simp; ring
        _ ≤ _ := by gcongr
    have h3 : ‖β‖ ^ 2 * ‖H1.f ψ x‖ ≤ ‖β‖ ^ 2 * (4 * C * X) := by rw [sq, mul_assoc]; rw [sq] at h2; exact h2
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hX0 : 0 < X := by
    rcases hX.eq_or_lt with h | h
    · exfalso; apply hU0
      have p2 : N ≤ 0 := p1.trans (le_of_eq (by rw [show X = 0 from h.symm, mul_zero]))
      exact HH.ext' (by rw [map_zero]; exact eq_zero_of_sN p2) (by rw [map_zero]; exact eq_zero_of_sN h.symm.le)
    · exact h
  have f1 : ‖z‖ ^ 2 / k ^ 2 * X ≤ 16 * C ^ 2 / c * X := by
    calc _ ≤ 4 * (C / c) * N := x1
      _ ≤ 4 * (C / c) * (4 * C * X) := by gcongr
      _ = _ := by ring
  have f2 := le_of_mul_le_mul_right f1 hX0
  rw [div_le_iff₀ (by positivity)] at f2
  apply le_of_sq_le_sq _ (by positivity)
  refine f2.trans ?_
  have : 16 * C ^ 2 / c ≤ (4 * C ^ 2 / c) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hc (by positivity)]
    have : c ≤ C ^ 2 := by nlinarith
    have : c * (C ^ 2 * c) ≤ C ^ 2 * (C ^ 2 * c) := by gcongr
    nlinarith
  calc _ ≤ (4 * C ^ 2 / c) ^ 2 * k ^ 2 := by gcongr
    _ = _ := by ring

end

end Tearing
