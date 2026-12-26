import Tearing.Concl
import Tearing.Fr3
import Tearing.Energy
import Tearing.E7b
import Tearing.WLU

/-! # The supporting lemmas of Sections 2 and 3 in the notation of the paper -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- `Q(ψ) = ‖ψ‖_k² - ∫₀^∞ V|ψ|²`, `V = -F''/F` -/
def QF (F : ℝ → ℝ) (k : ℝ) (ψ : H1) : ℝ := nk2 k ψ - ∫ x in Ioi (0:ℝ), Vof F x * ‖H1.f ψ x‖ ^ 2

theorem Prof.QF_eq (P : Prof c C) {F : ℝ → ℝ} (hV : P.V = Vof F) (k : ℝ) (ψ : H1) : QF F k ψ = Qr P k ψ := by
  unfold QF Qr Vq; rw [hV]

/-- **Lemma 2.1 (a)** (`lem:outer`): `Q(v) = ∫ F²|(v/F)'|² + k²‖v‖²` on `H¹₀`, where `F²|(v/F)'|² = |v' - (F'/F)v|²`; and
`Q(v) ≥ c‖v‖_k²` with `c > 0` uniform for `k ≥ ka > 0`. -/
theorem HypN.Lem21a {F : ℝ → ℝ} {B : ℝ} (h : HypN F B) :
    (∀ (k : ℝ) (v : H10), IntegrableOn (fun x => ‖H1.d (v:H1) x - (deriv F x / F x : ℝ) * H1.f (v:H1) x‖ ^ 2) (Ioi 0) ∧
      QF F k v = (∫ x in Ioi (0:ℝ), ‖H1.d (v:H1) x - (deriv F x / F x : ℝ) * H1.f (v:H1) x‖ ^ 2) + k ^ 2 * ‖H1.toL2 (v:H1)‖ ^ 2) ∧
    ∀ ka > 0, ∃ c0 > 0, ∀ k ≥ ka, ∀ v : H10, c0 * nk2 k v ≤ QF F k v := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  have hg : ∀ x, P.g x = deriv F x / F x := fun x => by unfold Prof.g; rw [p1, p2]
  constructor
  · intro k v
    have := ground_state P k v
    simp_rw [hg] at this
    rw [P.QF_eq p3]; exact this
  · intro ka hka
    have hC := P.C_pos
    refine ⟨ka ^ 2 / (ka ^ 2 + C), by positivity, fun k hk v => ?_⟩
    have hk0 : 0 < k := hka.trans_le hk
    rw [P.QF_eq p3]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (nk2_nonneg _ _)) (Qr_coercive P hk0 v)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ka ^ 2 ≤ k ^ 2 := by gcongr
    nlinarith

/-- **Lemma 2.1 (b)**, equation (2.1), and **(c)**, `D'(k) = -2k‖e_k‖²` (`D = Δ'/2`): `e k` is the unique element of `H¹` with `M e = 0`, `e(0) = 1`
(weak form: `Q(e,v) = 0` for `v ∈ H¹₀`), its representative is the classical outer solution. -/
theorem HypN.Lem21b {F : ℝ → ℝ} {B : ℝ} (h : HypN F B) : ∃ e : ℝ → H1, ∀ k > 0,
    (∃ f f1, IsOuter F k f f1 ∧ ∀ x, 0 ≤ x → H1.f (e k) x = (f x : ℂ)) ∧
    (∀ u : H1, H1.f u 0 = 1 → (∀ v : H10, ipk k u v = ∫ x in Ioi (0:ℝ), Vof F x * H1.f u x * conj (H1.f (v:H1) x)) → u = e k) ∧
    (∀ ψ : H1, QF F k ψ = -(DeltaP F k / 2) * ‖H1.f ψ 0‖ ^ 2 + QF F k (ψ - H1.f ψ 0 • e k)) ∧
    HasDerivAt (fun k => DeltaP F k / 2) (-(2 * k * ‖H1.toL2 (e k)‖ ^ 2)) k := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  have hD : ∀ {k}, 0 < k → DeltaP F k / 2 = P.D k := fun hk => by rw [P.DeltaP_eq p3 hk]; ring
  refine ⟨P.e, fun k hk => ⟨⟨P.er k, P.er1 k, P.isOuter p3 hk, fun x hx => P.f_e hk hx⟩, fun u hu hv => ?_, fun ψ => ?_, ?_⟩⟩
  · refine P.e_unique hk hu fun v => ?_
    unfold Qs
    rw [hv v, sub_eq_zero, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulL_ae P.bddV (H1.toL2 u), H1.ae_eq (v:H1), H1.ae_eq u] with x a b c
    rw [a, b, c, p3]; simp only [RCLike.inner_apply]
  · rw [P.QF_eq p3, P.QF_eq p3, hD hk]; exact Q_split P hk ψ
  · refine (P.D_hasDerivAt hk).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hk] with k' hk' using hD hk'

/-- `E_s(ψ,ξ) = Q(ψ) + ∫ (s r/η + V)|w|² + (s²/k²)‖ξ‖_k²`, `w = ψ - Fξ`, `r = F'/b` -/
def EsF (F : ℝ → ℝ) (k η s : ℝ) (ψ : H1) (ξ : H10) : ℝ :=
  QF F k ψ + (∫ x in Ioi (0:ℝ), (s * rF F x / η + Vof F x) * ‖H1.f ψ x - F x * H1.f (ξ:H1) x‖ ^ 2) + s ^ 2 / k ^ 2 * nk2 k (ξ:H1)

theorem EsF_eq (P : Prof c C) {F : ℝ → ℝ} (p1 : P.F = F) (p3 : P.V = Vof F) (hr : P.r = rF F) (k η s : ℝ) (ψ : H1) (ξ : H10) :
    EsF F k η s ψ ξ = EE P k η s (HH.mk ψ ξ) := by
  have h1 : s / η * wq P.r (wL P (HH.mk ψ ξ)) + wq P.V (wL P (HH.mk ψ ξ)) =
      ∫ x in Ioi (0:ℝ), (s * rF F x / η + Vof F x) * ‖H1.f ψ x - F x * H1.f (ξ:H1) x‖ ^ 2 := by
    unfold wq
    rw [← integral_const_mul]
    have g1 := integral_add ((wq_int P.bddr (wL P (HH.mk ψ ξ))).const_mul (s / η)) (wq_int P.bddV (wL P (HH.mk ψ ξ)))
    refine g1.symm.trans (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (H1.toL2 ψ) (mulL P.F (H1.toL2 (ξ:H1))), mulL_ae P.bddF (H1.toL2 (ξ:H1)), H1.ae_eq ψ, H1.ae_eq (ξ:H1)] with x a b c d
    have : (wL P (HH.mk ψ ξ)) x = H1.f ψ x - F x * H1.f (ξ:H1) x := by
      rw [show wL P (HH.mk ψ ξ) = H1.toL2 ψ - mulL P.F (H1.toL2 (ξ:H1)) from rfl, a, Pi.sub_apply, b, c, d, p1]
    rw [this, hr, p3]; ring
  unfold EsF EE
  rw [P.QF_eq p3, ← h1]
  simp only [HH.p1_mk, HH.x_mk]; ring

/-- **Proposition 2.4** (`prop:barston`, Barston), complete statement. -/
theorem HypH.Prop24 {F : ℝ → ℝ} {B : ℝ} (h : HypH F B) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    (DeltaP F k ≤ 0 → ∀ z : ℂ, 0 < z.re → z ∈ (Gt F (Vof F) (rF F) k η).resolventSet) ∧
    ∃ m : ℝ → ℝ, (∀ s > 0, IsLeast {y | ∃ (ψ : H1) (ξ : H10), H1.f ψ 0 = 1 ∧ y = EsF F k η s ψ ξ} (m s)) ∧
      ContinuousOn m (Ioi 0) ∧ StrictMonoOn m (Ioi 0) ∧
      (0 < DeltaP F k → ∃ γ : ℝ, 0 < γ ∧ IsSimpleEig (GtG F (Vof F) (rF F) k η) γ ∧
        (∀ z : ℂ, 0 < z.re → (z ∉ (Gt F (Vof F) (rF F) k η).resolventSet ↔ z = γ)) ∧
        (∀ s > 0, m s = 0 ↔ s = γ) ∧ ∀ s > 0, s < γ ↔ m s < 0) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, hP, -⟩ := h.exists_prof
  have hr := P.r_eq p2 p4
  obtain ⟨b1, b2⟩ := barston P hP hk hη
  rw [p1, p3, hr] at b1 b2
  have hD := P.DeltaP_eq p3 hk
  have mono := mt_strictMono P hP hk hη
  refine ⟨fun h0 => b1 (by linarith), mt P k η, fun s hs => ?_, mt_continuous P hP hk hη, mono, fun h0 => ?_⟩
  · have := mt_isLeast P hP hk hη hs
    convert this using 1
    ext y; constructor
    · rintro ⟨ψ, ξ, h1, rfl⟩; exact ⟨HH.mk ψ ξ, h1, (EsF_eq P p1 p3 hr k η s ψ ξ).symm⟩
    · rintro ⟨U, h1, rfl⟩; exact ⟨HH.p1 U, HH.p2 U, h1, by rw [EsF_eq P p1 p3 hr, HH.mk_eta]⟩
  · obtain ⟨γ, g1, g2, g3, g4⟩ := b2 (by linarith)
    refine ⟨γ, g1, g3, g4, fun s hs => ⟨fun h1 => mono.injOn hs g1 (h1.trans g2.symm), fun h1 => by rw [h1, g2]⟩, fun s hs => ?_⟩
    rw [← mono.lt_iff_lt hs g1, g2]

/-- **Lemma 2.5/3.1** (`lem:energy`): eigenvector `(ψ,φ)` of `G^c`, eigenvalue `z`, `Re z > 0`; `ψ1 = ψ'`, `ψ2 = ψ''`, `Lψ = k²ψ - ψ2`, `φ = zξ/k`,
`K = ‖φ‖_k²`, `w = ψ - Fξ`. -/
theorem HypN.Lem31 {F : ℝ → ℝ} {B : ℝ} (h : HypN F B) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) {ψ : H1} {φ : H10}
    (hG : ((ψ, φ), z • ((ψ, φ) : Xc)) ∈ GcG F (Vof F) k η) :
    ∃ (ψ1 ψ2 : H1) (ξ : H10), H1.toL2 ψ1 = H1.d ψ ∧ H1.toL2 ψ2 = H1.d ψ1 ∧ H1.f ψ1 0 = 0 ∧ φ = (z / k : ℂ) • ξ ∧
      let Lψ := (k:ℂ) ^ 2 • H1.toL2 ψ - H1.toL2 ψ2
      let Vψ := mulL (Vof F) (H1.toL2 ψ)
      let w := H1.toL2 ψ - mulL F (H1.toL2 (ξ:H1))
      let K := nk2 k (φ:H1)
      K = ‖z‖ ^ 2 * nk2 k (ξ:H1) / k ^ 2 ∧
      z.re * (QF F k ψ + K) + η * (‖Lψ‖ ^ 2 - (⟪Lψ, Vψ⟫).re) = 0 ∧
      ∀ θ, 0 < θ → θ < 1 → QF F k ψ + K + (1 - θ) * (‖z‖ ^ 2 / (z.re * η)) * ‖w‖ ^ 2 ≤ η / (4 * θ * z.re) * ‖Vψ‖ ^ 2 := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  have hkc : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  have hG' : ((ψ, φ), z • ((ψ, φ) : Xc)) ∈ GcGraph P k η := by unfold GcGraph; rw [p1, p3]; exact hG
  obtain ⟨ξ, hφ, hW⟩ := ((Lem23a_c P hk hη hz).2 ψ φ).1 hG'
  obtain ⟨ψ1, ψ2, a1, a2, a3, a4, a5⟩ := hG
  have hK : nk2 k (φ:H1) = ‖z‖ ^ 2 * nk2 k (ξ:H1) / k ^ 2 := by
    rw [hφ]; unfold nk2
    simp only [Submodule.coe_smul, map_smul, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le]
    field_simp
  refine ⟨ψ1, ψ2, ξ, a1, a2, a3, hφ, hK, ?_, fun θ h1 h2 => ?_⟩
  · have e := energy1 P hη hW
    set Lψ := (k:ℂ) ^ 2 • H1.toL2 ψ - H1.toL2 ψ2 with hL
    have hw : wL P (HH.mk ψ ξ) = H1.toL2 ψ - mulL F (H1.toL2 (ξ:H1)) := by rw [← p1]; rfl
    set w := H1.toL2 ψ - mulL F (H1.toL2 (ξ:H1)) with hwd
    have e1 : (η:ℂ) • Lψ = -(z • w) := by
      have a4' : z • H1.toL2 ψ = -(η:ℂ) • Lψ + (k:ℂ) • mulL F (H1.toL2 (φ:H1)) := by rw [← map_smul]; exact a4
      have : (k:ℂ) • mulL F (H1.toL2 (φ:H1)) = z • mulL F (H1.toL2 (ξ:H1)) := by
        rw [hφ, Submodule.coe_smul, map_smul, map_smul, smul_smul]; congr 1; field_simp
      rw [this] at a4'
      rw [hwd, smul_sub z, a4', neg_smul]; abel
    have e2 : η ^ 2 * ‖Lψ‖ ^ 2 = ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
      have := congrArg norm e1
      rw [norm_neg, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le] at this
      rw [← mul_pow, ← mul_pow, this]
    have e3 : (conj z * ⟪w, Vψ P (HH.mk ψ ξ)⟫).re = -(η * (⟪Lψ, Vψ P (HH.mk ψ ξ)⟫).re) := by
      have := congrArg (fun u => (⟪u, Vψ P (HH.mk ψ ξ)⟫).re) e1
      simp only [inner_neg_left, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.neg_re] at this
      linarith
    have hV : Vψ P (HH.mk ψ ξ) = mulL (Vof F) (H1.toL2 ψ) := by rw [← p3]; rfl
    rw [hw, e3, hV] at e
    have e4 : ‖z‖ ^ 2 / η * ‖w‖ ^ 2 = η * ‖Lψ‖ ^ 2 := by rw [div_mul_eq_mul_div, ← e2]; field_simp
    have hKi : Kin k z (HH.mk ψ ξ) = nk2 k (φ:H1) := by rw [hK]; unfold Kin; simp only [HH.x_mk]; ring
    rw [e4, hKi, HH.p1_mk, ← P.QF_eq p3] at e
    linarith
  · have e := energy2 P hη hz hW h1
    have hKi : Kin k z (HH.mk ψ ξ) = nk2 k (φ:H1) := by rw [hK]; unfold Kin; simp only [HH.x_mk]; ring
    have hw : wL P (HH.mk ψ ξ) = H1.toL2 ψ - mulL F (H1.toL2 (ξ:H1)) := by rw [← p1]; rfl
    have hV : Vψ P (HH.mk ψ ξ) = mulL (Vof F) (H1.toL2 ψ) := by rw [← p3]; rfl
    rw [hKi, hw, hV, HH.p1_mk, ← P.QF_eq p3] at e
    exact e

/-- **Lemma 3.2** (`lem:realpart`), constant resistivity -/
theorem HypN.Lem32_c {F : ℝ → ℝ} {B : ℝ} (h : HypN F B) {ka : ℝ} (hka : 0 < ka) : ∃ K, ∃ η0 > 0, ∀ (k η : ℝ) (z : ℂ), ka ≤ k → 0 < η → η ≤ η0 →
    0 < z.re → z ∉ (Gc F (Vof F) k η).resolventSet → z.re ≤ K * η ^ (3/5:ℝ) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  obtain ⟨K, η0, h0, h1⟩ := h.ThmD_d.1 ka hka
  refine ⟨K, η0, h0, fun k η z a1 a2 a3 a4 a5 => le_trans ?_ (h1 k η a1 a2 a3)⟩
  have hk := hka.trans_le a1
  refine le_csSup ⟨4 * C ^ 2 / c * k, ?_⟩ ⟨z, a5, a4, rfl⟩
  rintro x ⟨w, b1, b2, rfl⟩
  exact (Complex.re_le_norm w).trans (z_le_k P hk a2 b2 (by rw [p1, p3]; exact b1))

/-- **Lemma 3.2** (`lem:realpart`), transported resistivity -/
theorem HypH.Lem32_t {F : ℝ → ℝ} {B : ℝ} (h : HypH F B) {ka : ℝ} (hka : 0 < ka) : ∃ K, ∃ η0 > 0, ∀ (k η : ℝ) (z : ℂ), ka ≤ k → 0 < η → η ≤ η0 →
    0 < z.re → z ∉ (Gt F (Vof F) (rF F) k η).resolventSet → z.re ≤ K * η ^ (3/5:ℝ) := by
  obtain ⟨K, η0, h0, h1⟩ := h.ThmD_d_t.1 ka hka
  refine ⟨K, η0, h0, fun k η z a1 a2 a3 a4 a5 => le_trans ?_ (h1 k η a1 a2 a3)⟩
  have hk := hka.trans_le a1
  obtain ⟨c1, c2⟩ := h.ThmA_i hk a2
  rcases le_or_gt (DeltaP F k) 0 with hD | hD
  · exact absurd (c1 hD z a4) a5
  obtain ⟨γ, -, -, hγ⟩ := c2 hD
  refine le_csSup ⟨γ, ?_⟩ ⟨z, a5, a4, rfl⟩
  rintro x ⟨w, b1, b2, rfl⟩
  rw [(hγ w b2).1 b1]; simp

/-- **Lemma 3.3** (`lem:modulus`): `|z| ≤ Kη^{3/5}` for `k` in a compact set; and if there are eigenvalues in `Re z > 0` for `k → k1`, `η → 0`, then
`Δ'(k1) ≥ 0`, i.e. `Δ'(k1) > 0` unless `k1 = k_c`. The level sets of `F` are null under (H) (`HypH.lev`). -/
theorem HypN.Lem33 {F : ℝ → ℝ} {B : ℝ} (h : HypN F B) (hL : LevF F) :
    (∀ ka kb : ℝ, 0 < ka → ka ≤ kb → ∃ K, ∃ η0 > 0, ∀ (k η : ℝ) (z : ℂ), ka ≤ k → k ≤ kb → 0 < η → η ≤ η0 → 0 < z.re →
      z ∉ (Gc F (Vof F) k η).resolventSet → ‖z‖ ≤ K * η ^ (3/5:ℝ)) ∧
    ∀ k1 > 0, DeltaP F k1 ≠ 0 → (∀ d > 0, ∃ (k η : ℝ) (z : ℂ), |k - k1| < d ∧ 0 < η ∧ η < d ∧ 0 < z.re ∧ z ∉ (Gc F (Vof F) k η).resolventSet) →
      0 < DeltaP F k1 := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  have hlev : P.Lev := by intro y; rw [p1]; exact hL y
  constructor
  · intro ka kb hka hkab
    obtain ⟨B1, η1, hB, hη1, h1⟩ := eig_bounds P.c_pos P.C_ge P hlev hka hkab one_pos
    obtain ⟨B', η2, hB', hη2, h2⟩ := z_bound P.c_pos P.C_ge hka hkab hB
    refine ⟨B', min η1 η2, lt_min hη1 hη2, fun k η z a1 a2 a3 a4 a5 a6 => ?_⟩
    rw [← p3, ← p1, Gc_resolvent_iff P (hka.trans_le a1) a3 a5] at a6
    push Not at a6
    obtain ⟨U, hU, hU0⟩ := a6
    exact h2 P k η z U a1 a2 a3 (a4.trans (min_le_right _ _)) a5 (h1 k η z U a1 a2 a3 (a4.trans (min_le_left _ _)) a5 hU hU0).2
  · intro k1 hk1 hD0 hs
    by_contra hneg
    have hD : P.D k1 < 0 := by
      have := P.DeltaP_eq p3 hk1
      rcases lt_or_eq_of_le (not_lt.1 hneg) with h3 | h3
      · linarith
      · exact absurd h3 hD0
    have hcont := (P.D_hasDerivAt hk1).continuousAt
    obtain ⟨d, hd, hd1⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (gt_mem_nhds (show P.D k1 < P.D k1 / 2 by linarith)))
    set d' := min d (k1 / 2) with hd'
    have hd'0 : 0 < d' := lt_min hd (by positivity)
    obtain ⟨η0, hη0, h1⟩ := stable_c P.c_pos P.C_ge P hlev (ka := k1 / 2) (kb := 2 * k1) (d0 := -(P.D k1 / 2)) (by positivity) (by linarith) (by linarith)
    obtain ⟨k, η, z, a1, a2, a3, a4, a5⟩ := hs (min d' η0) (lt_min hd'0 hη0)
    have b1 := a1.trans_le (min_le_left _ _)
    have b2 := b1.trans_le (min_le_right _ _)
    have b3 := abs_lt.1 b2
    have := h1 k η z (by linarith) (by linarith) a2 (a3.le.trans (min_le_right _ _)) a4 (by
      rw [neg_neg]; exact (hd1 (by rw [Real.dist_eq]; exact b1.trans_le (min_le_left _ _))).le)
    rw [p1, p3] at this
    exact a5 this

/-- `ϖ β² = b²` for `β = (b²/ϖ)^{1/2}` -/
theorem rel_of (P : Prof c C) {ϖ : ℂ} (h : 0 ≤ ϖ.re) (h0 : ϖ ≠ 0) :
    Rel P ϖ ((ϖ / P.b ^ 2) ^ (-(1/2) : ℂ)) ∧ ((ϖ / P.b ^ 2) ^ (-(1/2) : ℂ)) ^ (-(1/2) : ℂ) = (ϖ / P.b ^ 2) ^ (1/4 : ℂ) := by
  have hb := P.b_pos
  set v : ℂ := ϖ / P.b ^ 2 with hv
  have hbc : ((P.b:ℂ)) ≠ 0 := by exact_mod_cast hb.ne'
  have hv' : v = ((1 / P.b ^ 2 : ℝ) : ℂ) * ϖ := by rw [hv]; push_cast; field_simp
  have hv0 : v ≠ 0 := div_ne_zero h0 (pow_ne_zero _ hbc)
  have hvre : 0 ≤ v.re := by rw [hv', Complex.re_ofReal_mul]; positivity
  have harg : |v.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.2 hvre
  have ha := abs_le.1 harg
  have hpi := Real.pi_pos
  have e : v ^ (-(1/2) : ℂ) = ((‖v‖ ^ (-(1/2):ℝ) : ℝ) : ℂ) * Complex.exp (((-(1/2) * v.arg : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hv0, Complex.log, add_mul, Complex.exp_add, Real.rpow_def_of_pos (norm_pos_iff.2 hv0)]
    push_cast; congr 2; ring
  have hn : 0 < ‖v‖ ^ (-(1/2):ℝ) := by have := norm_pos_iff.2 hv0; positivity
  have hcos : 1 / 2 ≤ Real.cos (-(1/2) * v.arg) := by
    refine Real.cos_pi_div_three.symm.le.trans ?_
    rw [← Real.cos_abs (-(1/2) * v.arg)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; linarith
  have hre : (v ^ (-(1/2) : ℂ)).re = ‖v‖ ^ (-(1/2):ℝ) * Real.cos (-(1/2) * v.arg) := by
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hnr : ‖v ^ (-(1/2) : ℂ)‖ = ‖v‖ ^ (-(1/2):ℝ) := by
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hn.le]
  refine ⟨⟨⟨by rw [hre]; exact mul_pos hn (by linarith), by rw [hre, hnr]; nlinarith⟩, ?_⟩, ?_⟩
  · rw [← Complex.cpow_nat_mul]
    rw [show ((2:ℕ):ℂ) * (-(1/2)) = -1 by push_cast; ring, Complex.cpow_neg_one, hv]; field_simp
  · rw [← Complex.cpow_mul]
    · norm_num
    · have : (Complex.log v * (-(1/2) : ℂ)).im = -(1/2) * v.arg := by
        rw [show (-(1/2) : ℂ) = ((-(1/2) : ℝ) : ℂ) by push_cast; ring, Complex.im_mul_ofReal, Complex.log_im]; ring
      rw [this]; linarith [ha.1, ha.2]
    · have : (Complex.log v * (-(1/2) : ℂ)).im = -(1/2) * v.arg := by
        rw [show (-(1/2) : ℂ) = ((-(1/2) : ℝ) : ℂ) by push_cast; ring, Complex.im_mul_ofReal, Complex.log_im]; ring
      rw [this]; linarith [ha.1, ha.2]

/-- **Lemma 3.5** (`lem:Tt`). `T_ϖ = ϖ(P + ϖ)⁻¹`, `P = F L_D⁻¹ F` (first clause), and formula (3.5) for `⟨T_s f, f⟩`.
`⟨T_ϖ f, f̃⟩ = ⟪f̃, T_ϖ f⟫`. -/
theorem HypN.Lem35 {F : ℝ → ℝ} {B : ℝ} (h : HypN F B) {ka kb : ℝ} (hka : 0 < ka) (hkab : ka ≤ kb) :
    ∃ T : ℝ → ℂ → L2 →L[ℂ] L2, ∃ K > 0,
    -- definition and variational formula
    (∀ k > 0, ∀ ϖ : ℂ, 0 ≤ ϖ.re → ϖ ≠ 0 → ∀ f : L2,
      mulL F (H1.toL2 (LDinv k (mulL F (T k ϖ f)) : H1)) + ϖ • T k ϖ f = ϖ • f) ∧
    (∀ k > 0, ∀ s : ℝ, 0 < s → ∀ f : L2, IsLeast (range fun ξ : H10 => ‖f - mulL F (H1.toL2 (ξ:H1))‖ ^ 2 + s * nk2 k (ξ:H1)) (⟪f, T k s f⟫).re ∧ (⟪f, T k s f⟫).im = 0) ∧
    -- asymptotics
    (∀ ε > 0, ∃ s0 > 0, ∀ (k : ℝ) (ϖ : ℂ), ka ≤ k → k ≤ kb → 0 ≤ ϖ.re → ϖ ≠ 0 → ‖ϖ‖ ≤ s0 → ∀ f g : H1,
      ‖⟪H1.toL2 g, T k ϖ (H1.toL2 f)⟫ - C0 * (ϖ / ((deriv F 0 : ℝ) : ℂ) ^ 2) ^ (1/4 : ℂ) * H1.f f 0 * conj (H1.f g 0)‖ ≤
        ε * (‖ϖ‖ / (deriv F 0) ^ 2) ^ (1/4:ℝ) * (‖f‖ * ‖g‖)) ∧
    -- the bounds
    (∀ (k : ℝ) (ϖ : ℂ), 0 < k → 0 ≤ ϖ.re → ϖ ≠ 0 → ∀ f g : L2,
      ‖⟪g, T k ϖ f⟫‖ ≤ 2 * (√(⟪f, T k (‖ϖ‖:ℝ) f⟫).re * √(⟪g, T k (‖ϖ‖:ℝ) g⟫).re)) ∧
    (∀ k > 0, ∀ s : ℝ, 0 < s → ∀ f : L2, (⟪f, T k s f⟫).re ≤ ‖f‖ ^ 2) ∧
    (∀ k s : ℝ, 0 < k → k ≤ kb → 0 < s → s ≤ (deriv F 0) ^ 2 → ∀ f : H10,
      (⟪H1.toL2 (f:H1), T k s (H1.toL2 (f:H1))⟫).re ≤ K * ((s / (deriv F 0) ^ 2) ^ (1/4:ℝ)) ^ 2 * ‖(f:H1)‖ ^ 2) := by
  obtain ⟨c, C, P, p1, p2, p3, p4, p5, -⟩ := h.exists_prof
  have hkb := hka.trans_le hkab
  have hb := P.b_pos
  obtain ⟨K, hK, h10⟩ := JT_H10 P.c_pos P.C_ge kb hkb
  obtain ⟨K1, hK1, has⟩ := Tw_asym P.c_pos P.C_ge hka hkab
  have hmin : ∀ {k s : ℝ}, 0 < k → 0 < s → ∀ f : L2, ⟪f, Tw P k (s:ℝ) f⟫ = (JT P k s f (xiT P k (s:ℝ) f) : ℂ) ∧ ∀ ζ : H10, JT P k s f (xiT P k (s:ℝ) f) ≤ JT P k s f ζ := fun hk hs f => Tw_min P hk hs f
  refine ⟨Tw P, K, hK, fun k hk ϖ h1 h0 f => ?_, fun k hk s hs f => ?_, fun ε hε => ?_, fun k ϖ hk h1 h0 f g => ?_, fun k hk s hs f => ?_, fun k s hk hkb' hs hs1 f => ?_⟩
  · have := Tw_right P hk h1 h0 f
    rw [← p1]; exact this
  · obtain ⟨a, b⟩ := hmin hk hs f
    rw [a]
    refine ⟨⟨⟨xiT P k (s:ℝ) f, by simp only [Complex.ofReal_re, JT, FH_apply, p1]⟩, ?_⟩, Complex.ofReal_im _⟩
    rintro _ ⟨ζ, rfl⟩
    have := b ζ
    simp only [JT, FH_apply, p1] at this
    simpa only [Complex.ofReal_re, JT, FH_apply, p1] using this
  · refine ⟨min 1 (P.b ^ 2 * min (1 / K1 ^ 2) ((ε / K1) ^ 8)), by positivity, fun k ϖ a1 a2 a3 a4 a5 f g => ?_⟩
    obtain ⟨hr, hq⟩ := rel_of P a3 a4
    set β := (ϖ / (P.b:ℂ) ^ 2) ^ (-(1/2) : ℂ) with hβ
    have hn : 0 < ‖ϖ‖ := norm_pos_iff.2 a4
    set y := ‖ϖ‖ / P.b ^ 2 with hy
    have hy0 : 0 < y := by positivity
    have hyn : ‖β‖ = y ^ (-(1/2):ℝ) := by
      have hz : ϖ / (P.b:ℂ) ^ 2 ≠ 0 := div_ne_zero a4 (pow_ne_zero _ (by exact_mod_cast hb.ne'))
      have := Complex.norm_cpow_of_ne_zero hz (-(1/2) : ℂ)
      rw [hβ, this, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hb.le]
      simp [hy]
    have hy1 : y ≤ min (1 / K1 ^ 2) ((ε / K1) ^ 8) := by
      rw [hy, div_le_iff₀ (by positivity), mul_comm]; exact a5.trans (min_le_right _ _)
    have hK10 : 0 < K1 := by linarith
    have g1 : K1 ≤ ‖β‖ := by
      rw [hyn]
      calc K1 = (1 / K1 ^ 2) ^ (-(1/2):ℝ) := by
            rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, ← Real.sqrt_eq_rpow, Real.sqrt_sq hK10.le]
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hy0 (hy1.trans (min_le_left _ _)) (by norm_num)
    have := has P k ϖ β a1 a2 hr a3 g1 f g
    rw [hq] at this
    rw [← p4]
    have e : H1.f f 0 * conj (H1.f g 0) * (C0 * (ϖ / (P.b:ℂ) ^ 2) ^ (1/4 : ℂ)) = C0 * (ϖ / (P.b:ℂ) ^ 2) ^ (1/4 : ℂ) * H1.f f 0 * conj (H1.f g 0) := by ring
    rw [e] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have g2 : ‖β‖ ^ (-(3/4):ℝ) = y ^ (1/8:ℝ) * y ^ (1/4:ℝ) := by
      rw [hyn, ← Real.rpow_mul hy0.le, ← Real.rpow_add hy0]; norm_num
    have g3 : y ^ (1/8:ℝ) ≤ ε / K1 := by
      calc _ ≤ ((ε / K1) ^ 8) ^ (1/8:ℝ) := by gcongr; exact hy1.trans (min_le_right _ _)
        _ = _ := by
          have := Real.pow_rpow_inv_natCast (show 0 ≤ ε / K1 by positivity) (show 8 ≠ 0 by norm_num)
          norm_num at this ⊢; exact this
    rw [g2]
    calc _ ≤ K1 * (ε / K1 * y ^ (1/4:ℝ)) := by gcongr
      _ = _ := by rw [← hy]; field_simp
  · have hn : 0 < ‖ϖ‖ := norm_pos_iff.2 h0
    rw [(hmin hk hn f).1, (hmin hk hn g).1, Complex.ofReal_re, Complex.ofReal_re]
    exact Tw_pair P hk h1 h0 f g _ _
  · obtain ⟨a, b⟩ := hmin hk hs f
    rw [a, Complex.ofReal_re]
    exact (b 0).trans (JT_zero P k s f).le
  · obtain ⟨a, b⟩ := hmin hk hs (H1.toL2 (f:H1))
    rw [← p4] at hs1 ⊢
    rw [a, Complex.ofReal_re]
    set l := (s / P.b ^ 2) ^ (1/4:ℝ) with hl
    have hl0 : 0 < l := by positivity
    have hl4 : P.b ^ 2 * l ^ 4 = s := by
      have := Real.rpow_inv_natCast_pow (show 0 ≤ s / P.b ^ 2 by positivity) (show 4 ≠ 0 by norm_num)
      have e : l ^ 4 = s / P.b ^ 2 := by rw [hl, one_div]; exact_mod_cast this
      rw [e]; field_simp
    have hl1 : l ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).2 hs1) (by norm_num)
    obtain ⟨ζ, hζ⟩ := h10 P k l hk hkb' hl0 hl1 f
    rw [hl4] at hζ
    exact (b ζ).trans hζ

end

end Tearing
