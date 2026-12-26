import Tearing.Vte
import Tearing.Bar
import Tearing.PcCF

/-! # Theorem E, transported resistivity: exactly one unstable eigenvalue iff `Δ' > 0` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C)

/-- the three coefficient operators of the viscous pencil -/
def qV (k : ℝ) : HV →L[ℂ] HV := pull (penOp P k (mulL P.V) 0 0)
def d1V (k η ν : ℝ) : HV →L[ℂ] HV := (1 / η : ℂ) • pull ((wL P).adjoint.comp ((mulL P.r).comp (wL P))) + (ν / k ^ 2 : ℂ) • NuOp k
def d2V (k : ℝ) : HV →L[ℂ] HV := (1 / k ^ 2 : ℂ) • pull ((HH.x).adjoint.comp ((LapOp k).comp HH.x))

theorem inner_qV (k : ℝ) (U W : HV) : ⟪W, qV P k U⟫ = Qs P k (HH.p1 (HV.j U)) (HH.p1 (HV.j W)) + ⟪wL P (HV.j W), mulL P.V (wL P (HV.j U))⟫ := by
  rw [qV, inner_pull, inner_penOp]; simp
theorem d1V_def (k η ν : ℝ) : d1V P k η ν = (1 / η : ℂ) • pull ((wL P).adjoint.comp ((mulL P.r).comp (wL P))) + (ν / k ^ 2 : ℂ) • NuOp k := rfl
theorem d2V_def (k : ℝ) : d2V k = (1 / k ^ 2 : ℂ) • pull ((HH.x).adjoint.comp ((LapOp k).comp HH.x)) := rfl
theorem inner_d1V (k η ν : ℝ) (U W : HV) : ⟪W, d1V P k η ν U⟫ = 1 / η * ⟪wL P (HV.j W), mulL P.r (wL P (HV.j U))⟫ + ν / k ^ 2 * ⟪HV.Lx k W, HV.Lx k U⟫ := by
  rw [d1V_def, add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right, inner_smul_right, inner_pull, inner_NuOp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
theorem inner_d2V (k : ℝ) (U W : HV) : ⟪W, d2V k U⟫ = 1 / k ^ 2 * ipk k (HH.x (HV.j U)) (HH.x (HV.j W)) := by
  rw [d2V_def, smul_apply, inner_smul_right, inner_pull]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_LapOp]

theorem BT_eq (k η ν : ℝ) (z : ℂ) : BT (qV P k) (d1V P k η ν) (d2V k) z = PtV P k η ν z := by
  ext U
  refine ext_inner_left ℂ fun W => ?_
  unfold BT
  rw [add_apply, add_apply, smul_apply, smul_apply, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_qV, inner_d1V, inner_d2V, inner_PtV, inner_PtOp, Pt, inner_add_right, inner_smul_right, ← wL_apply, ← wL_apply]
  ring

/-- `E^ν_s` -/
def EVv (k η ν s : ℝ) (U : HV) : ℝ := EE P k η s (HV.j U) + ν * s / k ^ 2 * ‖HV.Lx k U‖ ^ 2

theorem q1s (k : ℝ) (U : HV) : (⟪U, qV P k U⟫).re = Qr P k (HH.p1 (HV.j U)) + wq P.V (wL P (HV.j U)) := by
  rw [inner_qV, Qs_self, inner_mulL_self P.bddV, ← Complex.ofReal_add, Complex.ofReal_re]
theorem d1s (k η ν : ℝ) (U : HV) : (⟪U, d1V P k η ν U⟫).re = 1 / η * wq P.r (wL P (HV.j U)) + ν / k ^ 2 * ‖HV.Lx k U‖ ^ 2 := by
  rw [inner_d1V, inner_mulL_self P.bddr, inner_self_eq_norm_sq_to_K]
  have : (1 / (η:ℂ) * (wq P.r (wL P (HV.j U)) : ℂ) + ν / k ^ 2 * ((‖HV.Lx k U‖ : ℝ) : ℂ) ^ 2) = ((1 / η * wq P.r (wL P (HV.j U)) + ν / k ^ 2 * ‖HV.Lx k U‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  exact (congrArg Complex.re this).trans (Complex.ofReal_re _)
theorem d2s (k : ℝ) (U : HV) : (⟪U, d2V k U⟫).re = 1 / k ^ 2 * nk2 k (HH.x (HV.j U)) := by
  rw [inner_d2V, ipk_self]
  have : (1 / (k:ℂ) ^ 2 * (nk2 k (HH.x (HV.j U)) : ℂ)) = ((1 / k ^ 2 * nk2 k (HH.x (HV.j U)) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]

theorem BE_eq (k η ν s : ℝ) (U : HV) : BE (qV P k) (d1V P k η ν) (d2V k) s U = EVv P k η ν s U := by
  unfold BE EVv EE; rw [q1s, d1s, d2s]; ring

set_option maxHeartbeats 2000000 in
theorem barV (hP : P.Mono) {k η ν : ℝ} (hk : 0 < k) (hη : 0 < η) (hν : 0 < ν) : Bar (qV P k) (d1V P k η ν) (d2V k) HV.p0 where
  sQ u v := by
    rw [inner_qV, inner_qV, map_add, Qs_conj, inner_conj_symm, mulL_symm P.bddV]
  s1 u v := by
    rw [inner_d1V, inner_d1V, map_add, map_mul, map_mul, inner_conj_symm, inner_conj_symm, mulL_symm P.bddr]
    simp only [map_div₀, map_pow, map_one, Complex.conj_ofReal]
  s2 u v := by
    rw [inner_d2V, inner_d2V, map_mul, ipk_conj]
    simp only [map_div₀, map_pow, map_one, Complex.conj_ofReal]
  p1 u := by
    rw [d1s]
    have := wq_nonneg (fun x (hx : x > 0) => (div_pos (hP.F1_pos x hx.le) P.b_pos).le) (wL P (HV.j u))
    change 0 ≤ wq P.r _ at this
    positivity
  p2 u := by rw [d2s]; have := nk2_nonneg k (HH.x (HV.j u)); positivity
  dp u hu := by
    have hj : HV.j u ≠ 0 := fun h => hu (HV.ext_j (by rw [h, map_zero]))
    have h1 := damping_pos P hP hk hj (a := 1 / η) (b := 1 / k ^ 2) (by positivity) (by positivity)
    rw [d1s, d2s]
    have h2 : 0 ≤ ν / k ^ 2 * ‖HV.Lx k u‖ ^ 2 := by positivity
    by_contra hcon; push Not at hcon; linarith
  un := ⟨UV P hk one_pos le_rfl, UV_p0 P hk one_pos le_rfl⟩
  co s hs := by
    have hC := P.C_pos
    set d := min (k ^ 2 / (k ^ 2 + C)) (s ^ 2 / k ^ 2) * min 1 (k ^ 2) with hd
    have hd0 : 0 < d := mul_pos (lt_min (by positivity) (by positivity)) (lt_min one_pos (by positivity))
    refine ⟨min (d / (2 + 2 * k ^ 4)) (ν * s / (2 * k ^ 2)), lt_min (by positivity) (by positivity), fun u hu => ?_⟩
    have h1 := EE_coercive P hP hk hη hs (HV.j u) hu
    have h2 := HV.norm_le k u
    have h3 : (⟪u, qV P k u⟫).re + s * (⟪u, d1V P k η ν u⟫).re + s ^ 2 * (⟪u, d2V k u⟫).re = EVv P k η ν s u := BE_eq P k η ν s u
    rw [h3, EVv]
    set m := min (d / (2 + 2 * k ^ 4)) (ν * s / (2 * k ^ 2)) with hm
    have hm0 : 0 ≤ m := (lt_min (by positivity) (by positivity)).le
    have m1 : m * (2 + 2 * k ^ 4) ≤ d := by
      have := min_le_left (d / (2 + 2 * k ^ 4)) (ν * s / (2 * k ^ 2)); rwa [← hm, le_div_iff₀ (by positivity)] at this
    have m2 : m * 2 ≤ ν * s / k ^ 2 := by
      have := min_le_right (d / (2 + 2 * k ^ 4)) (ν * s / (2 * k ^ 2)); rw [← hm, le_div_iff₀ (by positivity)] at this
      rw [le_div_iff₀ (by positivity)]; linarith
    calc _ ≤ m * ((2 + 2 * k ^ 4) * ‖HV.j u‖ ^ 2 + 2 * ‖HV.Lx k u‖ ^ 2) := by gcongr
      _ = m * (2 + 2 * k ^ 4) * ‖HV.j u‖ ^ 2 + m * 2 * ‖HV.Lx k u‖ ^ 2 := by ring
      _ ≤ d * ‖HV.j u‖ ^ 2 + ν * s / k ^ 2 * ‖HV.Lx k u‖ ^ 2 := by gcongr
      _ ≤ _ := by gcongr

/-- `min_{ψ(0)=1} E^ν_s` -/
def mV (k η ν s : ℝ) : ℝ := Bar.m (qV P k) (d1V P k η ν) (d2V k) HV.p0 s

theorem mV_isLeast (hP : P.Mono) {k η ν s : ℝ} (hk : 0 < k) (hη : 0 < η) (hν : 0 < ν) (hs : 0 < s) :
    IsLeast (EVv P k η ν s '' {U | HV.p0 U = 1}) (mV P k η ν s) := by
  have := (barV P hP hk hη hν).m_isLeast hs
  rwa [show BE (qV P k) (d1V P k η ν) (d2V k) s = EVv P k η ν s from funext fun U => BE_eq P k η ν s U] at this

theorem mt_le_mV (hP : P.Mono) {k η ν s : ℝ} (hk : 0 < k) (hη : 0 < η) (hν : 0 < ν) (hs : 0 < s) : mt P k η s ≤ mV P k η ν s := by
  obtain ⟨⟨U, hU, e⟩, -⟩ := mV_isLeast P hP hk hη hν hs
  have h1 := (mt_isLeast P hP hk hη hs).2 ⟨HV.j U, hU, rfl⟩
  have h2 : 0 ≤ ν * s / k ^ 2 * ‖HV.Lx k U‖ ^ 2 := by positivity
  rw [← e, EVv]; linarith

theorem Qr_e {k : ℝ} (hk : 0 < k) : Qr P k (P.e k) = -P.D k := by
  have := Qs_e P hk (P.e k)
  rw [Qs_self, (P.outer hk).e0, map_one, mul_one] at this
  exact_mod_cast this

theorem mV_small (hP : P.Mono) {k η ν : ℝ} (hk : 0 < k) (hη : 0 < η) (hν : 0 < ν) (hD : 0 < P.D k) :
    ∃ s, 0 < s ∧ mV P k η ν s < 0 := by
  obtain ⟨K, hK, h⟩ := UV_val P hk
  have hC := P.C_pos
  have hCv := Cv_pos
  set δ := min 1 (P.D k / (4 * C * (Cv + K))) with hδd
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  set U := UV P hk hδ hδ1 with hU
  have h1 := (abs_le.1 (h δ hδ hδ1)).2
  rw [← hU] at h1
  have hw : ‖wL P (HV.j U)‖ ^ 2 ≤ (Cv + K) * δ := by
    have h2 : 0 ≤ P.b ^ 2 * δ ^ 6 * ‖HV.Lx k U‖ ^ 2 := by have := P.b_pos; positivity
    have h3 : K * δ ^ 2 ≤ K * δ := by gcongr; nlinarith
    linarith
  have hV : wq P.V (wL P (HV.j U)) ≤ P.D k / 4 := by
    have h2 : wq P.V (wL P (HV.j U)) ≤ C * ‖wL P (HV.j U)‖ ^ 2 := by
      rw [← wq_const]
      apply integral_mono_ae (wq_int P.bddV _) (wq_int (bdd_const C) _)
      filter_upwards [ae_μp_pos] with x hx
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (P.V_le hx.le)) (sq_nonneg _)
    have h3 : δ ≤ P.D k / (4 * C * (Cv + K)) := min_le_right _ _
    calc _ ≤ C * ((Cv + K) * (P.D k / (4 * C * (Cv + K)))) := h2.trans (by gcongr; exact hw.trans (by gcongr))
      _ = _ := by field_simp
  have hcont : ContinuousAt (fun s : ℝ => s / η * wq P.r (wL P (HV.j U)) + s ^ 2 / k ^ 2 * nk2 k (HH.x (HV.j U)) + ν * s / k ^ 2 * ‖HV.Lx k U‖ ^ 2) 0 := by
    fun_prop
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), s / η * wq P.r (wL P (HV.j U)) + s ^ 2 / k ^ 2 * nk2 k (HH.x (HV.j U)) + ν * s / k ^ 2 * ‖HV.Lx k U‖ ^ 2 < P.D k / 4 := by
    apply (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
    simp; positivity
  obtain ⟨s, hs, hs2⟩ := (hev.and self_mem_nhdsWithin).exists
  have hs2 : 0 < s := hs2
  refine ⟨s, hs2, lt_of_le_of_lt ((mV_isLeast P hP hk hη hν hs2).2 ⟨U, UV_p0 P hk hδ hδ1, rfl⟩) ?_⟩
  have hQ : Qr P k (HH.p1 (HV.j U)) = -P.D k := Qr_e P hk
  unfold EVv EE; rw [hQ]; linarith

set_option maxHeartbeats 2000000 in
/-- **Theorem E**, last statement: for transported resistivity and any `η, ν > 0` there is exactly one spectral point with
`Re z > 0` if `Δ' > 0` (a positive, algebraically simple eigenvalue) and none if `Δ' ≤ 0`. -/
theorem barstonV (hP : P.Mono) {k η ν : ℝ} (hk : 0 < k) (hη : 0 < η) (hν : 0 < ν) :
    (P.D k ≤ 0 → ∀ z : ℂ, 0 < z.re → z ∈ (GtV P.F P.V P.r k η ν).resolventSet) ∧
    (0 < P.D k → ∃ γ : ℝ, 0 < γ ∧ mV P k η ν γ = 0 ∧ IsSimpleEig (GtVG P.F P.V P.r k η ν) γ ∧
      ∀ z : ℂ, 0 < z.re → (z ∉ (GtV P.F P.V P.r k η ν).resolventSet ↔ z = γ)) := by
  have B := barV P hP hk hη hν
  have hspec : ∀ z : ℂ, 0 < z.re → (z ∉ (GtV P.F P.V P.r k η ν).resolventSet ↔
      ∃ s : ℝ, 0 < s ∧ z = s ∧ mV P k η ν s = 0) := by
    intro z hz
    rw [GtV_resolvent_iff P hP hk hη hν hz, ← BT_eq]
    push Not
    refine Iff.trans ?_ (B.ker_char hz)
    exact ⟨fun ⟨U, h, h'⟩ => ⟨U, h', h⟩, fun ⟨U, h, h'⟩ => ⟨U, h', h⟩⟩
  constructor
  · intro hD z hz
    by_contra h
    obtain ⟨s, hs, -, h0⟩ := (hspec z hz).1 h
    have h1 := mt_pos_of_D P hP hk hη hs hD
    have h2 := mt_le_mV P hP hk hη hν hs
    linarith
  · intro hD
    obtain ⟨s1, hs1, h1⟩ := mV_small P hP hk hη hν hD
    obtain ⟨s2, hs2, h2⟩ := mt_large P hP hk hη
    obtain ⟨γ, hγ1, -, h0, huniq⟩ := B.zero_unique hs1 hs2 h1 (h2.trans_le (mt_le_mV P hP hk hη hν hs2))
    have hγ : 0 < γ := hs1.trans hγ1
    have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
    refine ⟨γ, hγ, h0, ?_, fun z hz => ?_⟩
    swap
    · rw [hspec z hz]
      constructor
      · rintro ⟨s, hs, rfl, h⟩; rw [huniq s hs h]
      · rintro rfl; exact ⟨γ, hγ, rfl, h0⟩
    obtain ⟨U, hU, hker⟩ := (B.ker_iff hγ).2 h0
    have hker' : ∀ W, ⟪W, PtV P k η ν γ U⟫ = 0 := by rw [← BT_eq]; exact hker
    have ekz : (k / γ * (γ / k) : ℂ) = 1 := by field_simp
    set x : Xt := (HH.p1 (HV.j U), HH.p2 (HV.j U), (γ / k : ℂ) • HH.p2 (HV.j U)) with hx
    have K1 : ∀ y : Xt, (y, (γ:ℂ) • y) ∈ GtVG P.F P.V P.r k η ν ↔
        y.2.2 = (γ / k : ℂ) • y.2.1 ∧ ∃ V : HV, HV.j V = HH.mk y.1 y.2.1 ∧ ∀ W, ⟪W, PtV P k η ν γ V⟫ = 0 := by
      rintro ⟨ψ, ξ, φ⟩
      have := GtV_weak P hP hk hη hν hγc ψ ξ φ 0 0 0
      have e0 : (γ:ℂ) • ((ψ, ξ, φ) : Xt) - (0, 0, 0) = (γ:ℂ) • ((ψ, ξ, φ) : Xt) := by simp
      have e : HH.mk 0 ((γ:ℂ)⁻¹ • (0:H10)) = 0 := by apply HH.ext' <;> simp
      rw [e0] at this
      rw [this, sub_zero, smul_smul, one_div, inv_mul_eq_div]
      refine and_congr_right fun h1 => exists_congr fun V => ?_
      rw [h1, smul_smul, ekz, one_smul]
      refine and_congr_right fun _ => forall_congr' fun W => ?_
      rw [e, map_zero, sub_zero, inner_Rt]; simp [ipk]
    have hx0 : x ≠ 0 := by
      intro h
      rw [hx] at h
      simp only [Prod.mk_eq_zero] at h
      exact hU (HV.ext_j (HH.ext' (by rw [h.1, map_zero, map_zero]) (by rw [HH.x_eq, h.2.1, map_zero, map_zero]; rfl)))
    refine ⟨x, hx0, (K1 x).2 ⟨rfl, U, rfl, hker'⟩, ?_⟩
    have K2 : ∀ y : Xt, (y, (γ:ℂ) • y) ∈ GtVG P.F P.V P.r k η ν → ∃ a : ℂ, y = a • x := by
      intro y hy
      obtain ⟨h1, V, h2, h3⟩ := (K1 y).1 hy
      obtain ⟨a, ha⟩ := B.ker_dim hγ hU hker (by rw [BT_eq]; exact h3)
      refine ⟨a, ?_⟩
      rw [ha, map_smul] at h2
      have e1 : y.1 = a • HH.p1 (HV.j U) := by have := congrArg HH.p1 h2; simpa using this.symm
      have e2 : y.2.1 = a • HH.p2 (HV.j U) := by have := congrArg HH.p2 h2; simpa using this.symm
      refine Prod.ext e1 (Prod.ext e2 ?_)
      rw [h1, e2, smul_comm]; rfl
    have K3 : ∀ (y : Xt) (a : ℂ), (y, (γ:ℂ) • y + a • x) ∈ GtVG P.F P.V P.r k η ν → a = 0 := by
      rintro ⟨ψ, ξ, φ⟩ a hy
      have h1 := GtV_weak P hP hk hη hν hγc ψ ξ φ (-(a • HH.p1 (HV.j U))) (-(a • HH.p2 (HV.j U))) (-(a • (γ / k : ℂ) • HH.p2 (HV.j U)))
      have e0 : (γ:ℂ) • ((ψ, ξ, φ) : Xt) - (-(a • HH.p1 (HV.j U)), -(a • HH.p2 (HV.j U)), -(a • (γ / k : ℂ) • HH.p2 (HV.j U))) =
          (γ:ℂ) • ((ψ, ξ, φ) : Xt) + a • x := by simp [hx]
      rw [e0] at h1
      obtain ⟨-, U2, -, h2⟩ := h1.1 hy
      have h2 := h2 U
      have h3 : ⟪U, PtV P k η ν γ U2⟫ = 0 := by
        have := B.T_symm γ U U2
        rwa [BT_eq, hker', map_zero] at this
      -- the pure displacement part of `U`
      set U' : HV := HV.mk 0 (HH.p2 (HV.j U)) (HV.x1 U) (HV.x1_eq U) with hU'
      have hL : HV.Lx k U' = HV.Lx k U := by rw [HV.Lx_apply, HV.Lx_apply]; rfl
      have h4 : ⟪U, PtV P k η ν γ U'⟫ = 0 := by
        have := B.T_symm γ U U'
        rwa [BT_eq, hker', map_zero] at this
      rw [inner_PtV, hL, inner_self_eq_norm_sq_to_K] at h4
      have h4' : ⟪HV.j U, PtOp P k η γ (HH.mk 0 (HH.p2 (HV.j U)))⟫ + ν * γ / k ^ 2 * ((‖HV.Lx k U‖ : ℝ) : ℂ) ^ 2 = 0 := h4
      have e4 : HH.mk 0 ((γ:ℂ)⁻¹ • (-(a • HH.p2 (HV.j U)))) = (-(a / γ) : ℂ) • HH.mk 0 (HH.p2 (HV.j U)) := by
        apply HH.ext'
        · simp
        · rw [map_smul]; simp only [HH.x_mk, Submodule.coe_smul, Submodule.coe_neg]; module
      rw [h3, inner_sub_right, e4, map_smul, inner_smul_right, inner_Rt] at h2
      have e2 : H1.toL2 (-(a • HH.p1 (HV.j U))) - mulL P.F (H1.toL2 ((-(a • HH.p2 (HV.j U)) : H10) : H1)) = -a • wL P (HV.j U) := by
        rw [wL_apply, wv, HH.x_eq]
        simp only [map_neg, map_smul, Submodule.coe_neg, Submodule.coe_smul, smul_sub, neg_smul]
      have e3 : ((γ:ℂ) • (-(a • HH.p2 (HV.j U))) + (k:ℂ) • (-(a • (γ / k : ℂ) • HH.p2 (HV.j U))) : H10) =
          (-(2 * γ * a) : ℂ) • HH.p2 (HV.j U) := by
        rw [smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, ← neg_smul, ← neg_smul, ← add_smul]
        congr 1; field_simp; try ring
      rw [e2, e3, map_smul, inner_smul_right, inner_smul_right, ← wL_apply,
        inner_mulL_self P.bddr, Submodule.coe_smul, ipk_smul_left, ← HH.x_eq, ipk_self] at h2
      have h5 : a * ((1 / η * wq P.r (wL P (HV.j U)) + 2 * γ / k ^ 2 * nk2 k (HH.x (HV.j U)) + ν / k ^ 2 * ‖HV.Lx k U‖ ^ 2 : ℝ) : ℂ) = 0 := by
        have h6 : (a / γ * (ν * γ / k ^ 2 * ((‖HV.Lx k U‖ : ℝ) : ℂ) ^ 2) : ℂ) = a * (ν / k ^ 2 * ((‖HV.Lx k U‖ : ℝ) : ℂ) ^ 2) := by field_simp
        push_cast; linear_combination h2 + (a / γ) * h4' - h6
      refine (mul_eq_zero.1 h5).resolve_right ?_
      have hj : HV.j U ≠ 0 := fun h => hU (HV.ext_j (by rw [h, map_zero]))
      have h7 := damping_pos P hP hk hj (a := 1 / η) (b := 2 * γ / k ^ 2) (by positivity) (by positivity)
      have h8 : 0 ≤ ν / k ^ 2 * ‖HV.Lx k U‖ ^ 2 := by positivity
      exact Complex.ofReal_ne_zero.2 (by linarith : (0:ℝ) < _).ne'
    intro n
    induction n with
    | zero => intro y hy; exact ⟨0, by rw [zero_smul]; exact hy⟩
    | succ n ih =>
      rintro y ⟨y', hy', hy⟩
      obtain ⟨a, rfl⟩ := ih y' hy'
      have := K3 y a hy
      rw [this, zero_smul, add_zero] at hy
      exact K2 y hy

end

end Tearing
