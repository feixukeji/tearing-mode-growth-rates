import Tearing.Barston

/-! # Barston's criterion, part 2: zeros of `𝔪` and the spectrum of `G^t` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C)

theorem mt_large (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) : ∃ s, 0 < s ∧ 0 < mt P k η s := by
  rcases le_or_gt (P.D k) 0 with hD | hD
  · exact ⟨1, one_pos, mt_pos_of_D P hP hk hη one_pos hD⟩
  by_contra hcon
  push Not at hcon
  have hC := P.C_pos
  have hr : ∀ x > 0, 0 ≤ P.r x := fun x hx => (div_pos (hP.F1_pos x hx.le) P.b_pos).le
  -- a priori bound of the flux
  set A := ‖H1.d (P.e k)‖ + √((k ^ 2 + C) / k ^ 2 * P.D k) with hA
  have hA0 : 0 ≤ A := by positivity
  set X := min 1 ((1 / (4 * (A + 1))) ^ 2) with hX
  have hX0 : 0 < X := lt_min one_pos (by positivity)
  have hX1 : X ≤ 1 := min_le_left _ _
  have hsX : √X ≤ 1 / (4 * (A + 1)) := by
    rw [Real.sqrt_le_left (by positivity)]; exact min_le_right _ _
  -- lower bound of `r` on `[0, X]`
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hX0.le) P.r_cont.continuousOn
  set r0 := P.r x0 with hr0
  have hr0p : 0 < r0 := div_pos (hP.F1_pos x0 hx0.1) P.b_pos
  -- the parameter
  set s := 1 + 4 * C * (k * √(P.D k)) + η * P.D k * 5 / (r0 * X) with hs
  have hs0 : 0 < s := by positivity
  have h0 := hcon s hs0
  obtain ⟨⟨U, hU, e⟩, -⟩ := mt_isLeast P hP hk hη hs0
  have hU' : H1.f (HH.p1 U) 0 = 1 := hU
  have hU1 : HH.p0 U = 1 := hU
  rw [← e] at h0
  have q1 := Qr_ge_D P hk _ hU'
  have q2 := wq_nonneg hr (wL P U)
  have q3 := wq_nonneg (fun x (hx : x > 0) => hP.V_nonneg x hx.le) (wL P U)
  have q4 := nk2_nonneg k (HH.x U)
  have p1 : 0 ≤ s / η * wq P.r (wL P U) := by positivity
  have p2 : 0 ≤ s ^ 2 / k ^ 2 * nk2 k (HH.x U) := by positivity
  unfold EE at h0
  have b1 : s / η * wq P.r (wL P U) ≤ P.D k := by linarith
  have b2 : s ^ 2 / k ^ 2 * nk2 k (HH.x U) ≤ P.D k := by linarith
  have b3 : ‖H1.d (HH.x U)‖ ≤ k * √(P.D k) / s := by
    refine (d_le_nk k _).trans ?_
    unfold nk
    rw [Real.sqrt_le_left (by positivity), div_pow, mul_pow, Real.sq_sqrt hD.le, le_div_iff₀ (by positivity)]
    have : s ^ 2 / k ^ 2 * nk2 k (HH.x U) * k ^ 2 ≤ P.D k * k ^ 2 := by gcongr
    calc _ = s ^ 2 / k ^ 2 * nk2 k (HH.x U) * k ^ 2 := by field_simp
      _ ≤ _ := by linarith
  have b4 : ‖H1.d (HH.p1 U)‖ ≤ A := by
    have h1 := Q_split P hk (HH.p1 U)
    have h2 : HH.p1 U - H1.f (HH.p1 U) 0 • P.e k ∈ H10 := by
      rw [mem_H10, H1.f_sub, H1.f_smul, (P.outer hk).e0]; ring
    have h3 := Qr_coercive P hk ⟨_, h2⟩
    have h4 : ‖H1.f (HH.p1 U) 0‖ = 1 := by rw [hU', norm_one]
    rw [h4] at h1
    set χ := HH.p1 U - H1.f (HH.p1 U) 0 • P.e k with hχ
    have h5 : ‖H1.d χ‖ ≤ √((k ^ 2 + C) / k ^ 2 * P.D k) := by
      refine (d_le_nk k χ).trans (Real.sqrt_le_sqrt ?_)
      have h6 : k ^ 2 / (k ^ 2 + C) * nk2 k χ ≤ P.D k := h3.trans (by simp only; linarith)
      calc nk2 k χ = (k ^ 2 + C) / k ^ 2 * (k ^ 2 / (k ^ 2 + C) * nk2 k χ) := by field_simp
        _ ≤ _ := by gcongr
    have h7 : HH.p1 U = P.e k + χ := by rw [hχ, hU', one_smul]; abel
    rw [h7, map_add]
    exact (norm_add_le _ _).trans (by rw [hA]; gcongr)
  have c1 : A * √X ≤ ‖HH.p0 U‖ / 4 := by
    rw [hU1, norm_one]
    calc A * √X ≤ A * (1 / (4 * (A + 1))) := by gcongr
      _ ≤ 1 / 4 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have c2 : C * (k * √(P.D k) / s) * (X * √X) ≤ ‖HH.p0 U‖ / 4 := by
    rw [hU1, norm_one]
    have h1 : C * (k * √(P.D k) / s) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ hs0 (by norm_num), hs]
      have : 0 ≤ η * P.D k * 5 / (r0 * X) := by positivity
      linarith
    have h2 : X * √X ≤ 1 := by
      have : √X ≤ 1 := (Real.sqrt_le_sqrt hX1).trans (by rw [Real.sqrt_one])
      nlinarith [Real.sqrt_nonneg X]
    calc C * (k * √(P.D k) / s) * (X * √X) ≤ 1 / 4 * 1 := by gcongr
      _ = 1 / 4 := by ring
  have c3 := wq_lower P P.bddr hr hX0 hX1 (m0 := r0) (fun x hx => hmin ⟨hx.1.le, hx.2⟩) hr0p.le U b4 b3 c1 c2
  rw [hU1, norm_one] at c3
  have c4 : s / η * (r0 * (1 / 2) ^ 2 * X) ≤ P.D k := le_trans (by gcongr) b1
  have c5 : η * P.D k * 5 / (r0 * X) ≤ s := by
    rw [hs]; have : 0 ≤ 4 * C * (k * √(P.D k)) := by positivity
    linarith
  rw [div_le_iff₀ (by positivity)] at c5
  have c6 : s / η * (r0 * (1 / 2) ^ 2 * X) = s * (r0 * X) / (4 * η) := by field_simp; norm_num
  rw [c6, div_le_iff₀ (by positivity)] at c4
  nlinarith [mul_pos hη hD]

theorem mt_small (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) (hD : 0 < P.D k) :
    ∀ s1 > 0, ∃ s, 0 < s ∧ s ≤ s1 ∧ mt P k η s < 0 := by
  intro s1 hs1
  obtain ⟨J, hJ, hw⟩ := wint (p := 0) (n := 4) (by norm_num) (by norm_num)
  have hC := P.C_pos
  have hKL := KL_pos
  obtain ⟨E, hE⟩ : ∃ E : ℝ, ∀ x, ‖H1.f (P.e k) x‖ ≤ E := ⟨_, H1.f_norm_le (P.e k)⟩
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0)
  set G := C * (KL ^ 2 * E ^ 2) * J with hG
  have hG0 : 0 ≤ G := by positivity
  -- choice of the layer width
  set a := (4 * (G + 1) / P.D k) ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hsec : Sec (a : ℂ) := ⟨by simpa using ha0, by
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le, Complex.ofReal_re]; linarith⟩
  set U := HH.mk (P.e k) (xiA P hsec k) with hUd
  have hU : HH.p0 U = 1 := (P.outer hk).e0
  have hV : wq P.V (wL P U) ≤ P.D k / 4 := by
    obtain ⟨i1, l1⟩ := hw a ha0
    have h1 : wq P.V (wL P U) ≤ ∫ x in Ioi (0:ℝ), C * (KL ^ 2 * E ^ 2) * (x ^ (0:ℝ) / (1 + a * x ^ 2) ^ 4) := by
      apply integral_mono_ae (wq_int P.bddV _) (i1.const_mul _)
      filter_upwards [wv_xiA P hsec hk, ae_μp_pos] with x b1 hx
      rw [wL_apply, hUd, HH.p1_mk, HH.x_mk, b1, ← P.f_e hk hx.le]
      have h2 := qb_le hsec x
      have h3 : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
      rw [h3] at h2
      have h4 : ‖qb a x * H1.f (P.e k) x‖ ≤ KL * (1 / (1 + a * x ^ 2) ^ 2) * E := by
        rw [norm_mul]; gcongr; exact hE x
      have h5 : P.V x ≤ C := (abs_le.1 (P.V_le hx.le)).2
      have h6 := hP.V_nonneg x hx.le
      calc _ ≤ C * (KL * (1 / (1 + a * x ^ 2) ^ 2) * E) ^ 2 := by gcongr
        _ = _ := by rw [Real.rpow_zero]; field_simp
    rw [integral_const_mul] at h1
    have h2 : a ^ (-((0:ℝ) + 1) / 2) = P.D k / (4 * (G + 1)) := by
      rw [show -((0:ℝ) + 1) / 2 = -(1/2) by norm_num, Real.rpow_neg ha0.le, ← Real.sqrt_eq_rpow, ha,
        Real.sqrt_sq (by positivity), inv_div]
    rw [h2] at l1
    calc _ ≤ C * (KL ^ 2 * E ^ 2) * (J * (P.D k / (4 * (G + 1)))) := h1.trans (by gcongr)
      _ = G * P.D k / (4 * (G + 1)) := by rw [hG]; ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hQ : Qr P k (HH.p1 U) = -P.D k := by
    have := Qs_e P hk (P.e k)
    rw [Qs_self, (P.outer hk).e0, map_one, mul_one] at this
    exact_mod_cast this
  have hcont : ContinuousAt (fun s : ℝ => s / η * wq P.r (wL P U) + s ^ 2 / k ^ 2 * nk2 k (HH.x U)) 0 := by
    fun_prop
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), s / η * wq P.r (wL P U) + s ^ 2 / k ^ 2 * nk2 k (HH.x U) < P.D k / 4 := by
    apply (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
    simp; positivity
  obtain ⟨s, hs, hs2⟩ := (hev.and (Ioc_mem_nhdsGT hs1)).exists
  refine ⟨s, hs2.1, hs2.2, ?_⟩
  refine lt_of_le_of_lt ((mt_isLeast P hP hk hη hs2.1).2 ⟨U, hU, rfl⟩) ?_
  unfold EE; rw [hQ]; linarith

/-- zero of `𝔪` -/
theorem exists_zero (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) (hD : 0 < P.D k) :
    ∃ γ, 0 < γ ∧ mt P k η γ = 0 := by
  obtain ⟨s2, h2, h2'⟩ := mt_large P hP hk hη
  obtain ⟨s1, h1, h12, h1'⟩ := mt_small P hP hk hη hD s2 h2
  obtain ⟨γ, hγ, e⟩ := intermediate_value_Icc h12
    ((mt_continuous P hP hk hη).mono fun x hx => h1.trans_le hx.1) ⟨h1'.le, h2'.le⟩
  exact ⟨γ, h1.trans_le hγ.1, e⟩

/-- the kernel is trivial off the real axis -/
theorem ker_real (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) {U : HH}
    (hU : U ≠ 0) (h : ⟪U, PtOp P k η z U⟫ = 0) : z.im = 0 := by
  rw [PtOp_self] at h
  have h1 := congrArg Complex.im h
  have e1 : ((Qr P k (HH.p1 U) : ℂ) + z / η * wq P.r (wL P U) + wq P.V (wL P U) +
      z ^ 2 / k ^ 2 * nk2 k (HH.x U)).im =
      z.im * (1 / η * wq P.r (wL P U) + 2 * z.re / k ^ 2 * nk2 k (HH.x U)) := by
    have a1 : z / η * (wq P.r (wL P U) : ℂ) = z * ((1 / η * wq P.r (wL P U) : ℝ) : ℂ) := by
      push_cast; ring
    have a2 : z ^ 2 / k ^ 2 * (nk2 k (HH.x U) : ℂ) = z ^ 2 * ((1 / k ^ 2 * nk2 k (HH.x U) : ℝ) : ℂ) := by
      push_cast; ring
    rw [a1, a2]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, sq, Complex.mul_re]
    ring
  rw [e1, Complex.zero_im] at h1
  exact (mul_eq_zero.1 h1).resolve_right
    (damping_pos P hP hk hU (a := 1 / η) (b := 2 * z.re / k ^ 2) (by positivity) (by positivity)).ne'

/-- nontrivial kernel at real `s` iff `𝔪(s) = 0` -/
theorem ker_iff (hP : P.Mono) {k η s : ℝ} (hk : 0 < k) (hη : 0 < η) (hs : 0 < s) :
    (∃ U : HH, U ≠ 0 ∧ ∀ W, ⟪W, PtOp P k η s U⟫ = 0) ↔ mt P k η s = 0 := by
  obtain ⟨Us, h1, h2, h3, h4⟩ := exists_min P hP hk hη hs
  have hm : mt P k η s = EE P k η s Us := by
    have h5 := mt_isLeast P hP hk hη hs
    apply le_antisymm (h5.2 ⟨Us, h1, rfl⟩)
    obtain ⟨⟨U, hU, e⟩, -⟩ := h5
    have := h3 U
    rw [show HH.p0 U = 1 from hU] at this
    rw [← e]; simpa using this
  constructor
  · rintro ⟨U, hU, h⟩
    have h5 := h4 U fun W _ => h W
    have h6 : HH.p0 U ≠ 0 := fun h0 => hU (by rw [h5, h0, zero_smul])
    have h7 := h Us
    rw [h5, map_smul, inner_smul_right, PtOp_self_real] at h7
    rw [hm]
    exact_mod_cast (mul_eq_zero.1 h7).resolve_left h6
  · intro h
    refine ⟨Us, p0_ne h1, fun W => ?_⟩
    have h5 : W = (W - HH.p0 W • Us) + HH.p0 W • Us := by abel
    have h6 : HH.p0 (W - HH.p0 W • Us) = 0 := by rw [map_sub, map_smul, h1]; simp
    rw [h5, inner_add_left, h2 _ h6, inner_smul_left, PtOp_self_real, ← hm, h]; simp

/-- the kernel is one-dimensional -/
theorem ker_dim (hP : P.Mono) {k η s : ℝ} (hk : 0 < k) (hη : 0 < η) (hs : 0 < s) {U U' : HH} (hU : U ≠ 0)
    (h : ∀ W, ⟪W, PtOp P k η s U⟫ = 0) (h' : ∀ W, ⟪W, PtOp P k η s U'⟫ = 0) : ∃ a : ℂ, U' = a • U := by
  obtain ⟨Us, h1, h2, h3, h4⟩ := exists_min P hP hk hη hs
  have h5 := h4 U fun W _ => h W
  have h6 := h4 U' fun W _ => h' W
  have h7 : HH.p0 U ≠ 0 := fun h0 => hU (by rw [h5, h0, zero_smul])
  refine ⟨HH.p0 U' / HH.p0 U, ?_⟩
  nth_rewrite 2 [h5]
  rw [smul_smul, div_mul_cancel₀ _ h7]; exact h6

/-- **Proposition 2.4 (Barston)** and **Theorem A (i)**. -/
theorem barston (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    (P.D k ≤ 0 → ∀ z : ℂ, 0 < z.re → z ∈ (Gt P.F P.V P.r k η).resolventSet) ∧
    (0 < P.D k → ∃ γ : ℝ, 0 < γ ∧ mt P k η γ = 0 ∧ IsSimpleEig (GtG P.F P.V P.r k η) γ ∧
      ∀ z : ℂ, 0 < z.re → (z ∉ (Gt P.F P.V P.r k η).resolventSet ↔ z = γ)) := by
  have hspec : ∀ z : ℂ, 0 < z.re → (z ∉ (Gt P.F P.V P.r k η).resolventSet ↔
      ∃ s : ℝ, 0 < s ∧ z = s ∧ mt P k η s = 0) := by
    intro z hz
    rw [Gt_resolvent_iff P hP hk hη hz]
    push Not
    constructor
    · rintro ⟨U, h, hU⟩
      have him := ker_real P hP hk hη hz hU (h U)
      have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
      refine ⟨z.re, hz, e, (ker_iff P hP hk hη hz).1 ⟨U, hU, ?_⟩⟩
      rwa [e] at h
    · rintro ⟨s, hs, rfl, h⟩
      obtain ⟨U, hU, h'⟩ := (ker_iff P hP hk hη hs).2 h
      exact ⟨U, h', hU⟩
  constructor
  · intro hD z hz
    by_contra h
    obtain ⟨s, hs, -, h0⟩ := (hspec z hz).1 h
    exact absurd h0 (mt_pos_of_D P hP hk hη hs hD).ne'
  · intro hD
    obtain ⟨γ, hγ, h0⟩ := exists_zero P hP hk hη hD
    have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
    refine ⟨γ, hγ, h0, ?_, fun z hz => ?_⟩
    · obtain ⟨U, hU, hker⟩ := (ker_iff P hP hk hη hγ).2 h0
      -- the eigenvector
      set x : Xt := (HH.p1 U, HH.p2 U, (γ / k : ℂ) • HH.p2 U) with hx
      -- first order kernel
      have K1 : ∀ y : Xt, (y, (γ:ℂ) • y) ∈ GtG P.F P.V P.r k η ↔
          y.2.2 = (γ / k : ℂ) • y.2.1 ∧ ∀ W, ⟪W, PtOp P k η γ (HH.mk y.1 y.2.1)⟫ = 0 := by
        rintro ⟨ψ, ξ, φ⟩
        have := Gt_weak P hP hk hη hγc ψ ξ φ 0 0 0
        have e0 : (γ:ℂ) • ((ψ, ξ, φ) : Xt) - (0, 0, 0) = (γ:ℂ) • ((ψ, ξ, φ) : Xt) := by simp
        rw [e0] at this
        rw [this]
        apply and_congr
        · rw [sub_zero, smul_smul, one_div, inv_mul_eq_div]
        · constructor
          · intro h W
            rw [inner_PtOp]
            simp only [HH.p1_mk, HH.x_mk]
            exact (h (HH.p1 W) (HH.p2 W)).trans (by simp)
          · intro h χ ζ
            have := h (HH.mk χ ζ)
            rw [inner_PtOp] at this
            simp only [HH.p1_mk, HH.x_mk] at this
            rw [this]; simp
      have hx0 : x ≠ 0 := by
        intro h
        rw [hx] at h
        simp only [Prod.mk_eq_zero] at h
        exact hU (HH.ext' (by rw [h.1, map_zero]) (by rw [HH.x_eq, h.2.1, map_zero]; rfl))
      refine ⟨x, hx0, (K1 x).2 ⟨rfl, hker⟩, ?_⟩
      have K2 : ∀ y : Xt, (y, (γ:ℂ) • y) ∈ GtG P.F P.V P.r k η → ∃ a : ℂ, y = a • x := by
        intro y hy
        obtain ⟨h1, h2⟩ := (K1 y).1 hy
        obtain ⟨a, ha⟩ := ker_dim P hP hk hη hγ hU hker h2
        refine ⟨a, ?_⟩
        have e1 : y.1 = a • HH.p1 U := by have := congrArg HH.p1 ha; simpa using this
        have e2 : y.2.1 = a • HH.p2 U := by have := congrArg HH.p2 ha; simpa using this
        refine Prod.ext e1 (Prod.ext e2 ?_)
        rw [h1, e2, smul_comm]; rfl
      -- no Jordan block
      have K3 : ∀ (y : Xt) (a : ℂ), (y, (γ:ℂ) • y + a • x) ∈ GtG P.F P.V P.r k η → a = 0 := by
        rintro ⟨ψ, ξ, φ⟩ a hy
        have h1 := Gt_weak P hP hk hη hγc ψ ξ φ (-(a • HH.p1 U)) (-(a • HH.p2 U)) (-(a • (γ / k : ℂ) • HH.p2 U))
        have e0 : (γ:ℂ) • ((ψ, ξ, φ) : Xt) - (-(a • HH.p1 U), -(a • HH.p2 U), -(a • (γ / k : ℂ) • HH.p2 U)) =
            (γ:ℂ) • ((ψ, ξ, φ) : Xt) + a • x := by simp [hx]
        rw [e0] at h1
        have h2 := (h1.1 hy).2 (HH.p1 U) (HH.p2 U)
        have h3 : Pt P k η γ ψ ξ (HH.p1 U) (HH.p2 U) = 0 := by
          have := PtOp_symm P k η γ U (HH.mk ψ ξ)
          rw [hker, map_zero, inner_PtOp] at this
          exact this
        rw [h3] at h2
        have e2 : H1.toL2 (-(a • HH.p1 U)) - mulL P.F (H1.toL2 ((-(a • HH.p2 U) : H10) : H1)) =
            -a • wL P U := by
          rw [wL_apply, wv, HH.x_eq]
          simp only [map_neg, map_smul, Submodule.coe_neg, Submodule.coe_smul, smul_sub, neg_smul]
        have e3 : ((γ:ℂ) • (-(a • HH.p2 U)) + (k:ℂ) • (-(a • (γ / k : ℂ) • HH.p2 U)) : H10) =
            (-(2 * γ * a) : ℂ) • HH.p2 U := by
          rw [smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, ← neg_smul, ← neg_smul, ← add_smul]
          congr 1; field_simp; try ring
        rw [e2, e3, map_smul, inner_smul_right, inner_smul_right, ← HH.x_eq, ← wL_apply,
          inner_mulL_self P.bddr, Submodule.coe_smul, ipk_smul_left, ← HH.x_eq, ipk_self] at h2
        have h4 : a * ((1 / η * wq P.r (wL P U) + 2 * γ / k ^ 2 * nk2 k (HH.x U) : ℝ) : ℂ) = 0 := by
          push_cast; linear_combination h2
        refine (mul_eq_zero.1 h4).resolve_right ?_
        have h5 := damping_pos P hP hk hU (a := 1 / η) (b := 2 * γ / k ^ 2) (by positivity) (by positivity)
        exact Complex.ofReal_ne_zero.2 h5.ne'
      intro n
      induction n with
      | zero => intro y hy; exact ⟨0, by rw [zero_smul]; exact hy⟩
      | succ n ih =>
        rintro y ⟨y', hy', hy⟩
        obtain ⟨a, rfl⟩ := ih y' hy'
        have := K3 y a hy
        rw [this, zero_smul, add_zero] at hy
        exact K2 y hy
    · rw [hspec z hz]
      constructor
      · rintro ⟨s, hs, rfl, h⟩
        rw [(mt_strictMono P hP hk hη).injOn hs hγ (h.trans h0.symm)]
      · rintro rfl; exact ⟨γ, hγ, rfl, h0⟩

end

end Tearing
