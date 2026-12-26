import Tearing.Uniq2
import Tearing.Loc2

/-! # Theorem A(ii): exactly one, algebraically simple, positive eigenvalue (constant resistivity) -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem gc_ker (P : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : z ≠ 0) (y : H1 × H10) :
    (y, z • y) ∈ GcG P.F P.V k η ↔
      ∀ W, ⟪W, PcOp P k η z (HH.mk y.1 ((k / z : ℂ) • y.2))⟫ = 0 := by
  obtain ⟨ψ, φ⟩ := y
  have := Gc_weak P hk hη hz ψ φ 0 0
  have e0 : z • ((ψ, φ) : H1 × H10) - (0, 0) = z • ((ψ, φ) : H1 × H10) := by simp
  rw [e0] at this
  refine this.trans ?_
  constructor
  · intro h W
    rw [inner_PcOp]; simp only [HH.p1_mk, HH.x_mk]
    exact (h (HH.p1 W) (HH.p2 W)).trans (by simp)
  · intro h χ ζ
    have := h (HH.mk χ ζ)
    rw [inner_PcOp] at this
    simp only [HH.p1_mk, HH.x_mk] at this
    exact this.trans (by simp)

/-- a Jordan vector in terms of the pencil -/
theorem gc_jordan (P : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : z ≠ 0) (U : HH) (a : ℂ)
    (y : H1 × H10) (h : (y, z • y + a • ((HH.p1 U, (z / k : ℂ) • HH.p2 U) : H1 × H10)) ∈ GcG P.F P.V k η) (W : HH) :
    ⟪W, PcOp P k η z (HH.mk y.1 ((k / z : ℂ) • y.2 - (a / z) • HH.p2 U))⟫ = -a * Rb P k η (2 * z) U W := by
  obtain ⟨ψ, φ⟩ := y
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hηc : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have h1 := Gc_weak P hk hη hz ψ φ (-(a • HH.p1 U)) (-(a • (z / k : ℂ) • HH.p2 U))
  have e0 : z • ((ψ, φ) : H1 × H10) - (-(a • HH.p1 U), -(a • (z / k : ℂ) • HH.p2 U)) =
      z • ((ψ, φ) : H1 × H10) + a • ((HH.p1 U, (z / k : ℂ) • HH.p2 U) : H1 × H10) := by simp
  rw [e0] at h1
  have h2 := (h1.1 h) (HH.p1 W) (HH.p2 W)
  have e1 : HH.mk ψ ((k / z : ℂ) • φ - (a / z) • HH.p2 U) = HH.mk ψ ((k / z : ℂ) • φ) + (-(a / z)) • HH.mk 0 (HH.p2 U) := by
    apply HH.ext'
    · simp
    · rw [map_add, map_smul]; simp only [HH.x_mk]
      rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, neg_smul, sub_eq_add_neg]
  have e2 : ⟪W, PcOp P k η z (HH.mk ψ ((k / z : ℂ) • φ))⟫ = 1 / η * ⟪wL P W, H1.toL2 (-(a • HH.p1 U))⟫ +
      1 / k * ipk k (((-(a • (z / k : ℂ) • HH.p2 U) : H10)) : H1) (HH.x W) := by
    rw [inner_PcOp]; simp only [HH.p1_mk, HH.x_mk]; exact h2
  have e3 : wL P (HH.mk 0 (HH.p2 U)) = wL P U - H1.toL2 (HH.p1 U) := by
    rw [wL_apply, wL_apply, wv, wv]; simp only [HH.p1_mk, HH.x_mk, map_zero, HH.x_eq]; abel
  have e4 : ⟪W, PcOp P k η z (HH.mk 0 (HH.p2 U))⟫ = z / η * ⟪wL P W, wL P U - H1.toL2 (HH.p1 U)⟫ +
      z ^ 2 / k ^ 2 * ipk k (HH.x U) (HH.x W) := by
    rw [← e3, inner_PcOp, Pc, ← wL_apply, ← wL_apply]
    simp only [HH.p1_mk, HH.x_mk, map_zero, add_zero, HH.x_eq, inner_smul_right, inner_add_right, inner_zero_right]
    rw [show Qs P k 0 (HH.p1 W) = 0 from by have := Qs_smul_left P k 0 0 (HH.p1 W); simpa using this]
    ring_nf; rfl
  simp only
  rw [e1, map_add, map_smul, inner_add_right, inner_smul_right, e2, e4]
  unfold Rb
  rw [map_neg, map_smul, inner_neg_right, inner_smul_right, inner_sub_right, Submodule.coe_neg, Submodule.coe_smul,
    Submodule.coe_smul, ← HH.x_eq, ← neg_smul, ipk_smul_left, ipk_smul_left]
  field_simp; ring

/-- **Theorem A (ii)**, uniform version on compact sets of wavenumbers with `D ≥ d0 > 0` -/
theorem count_c (hc : 0 < c) (hC : 1 ≤ C) (P : Prof c C) (hP : P.Lev) {L : ℝ} (hL : 0 ≤ L)
    (hV : ∀ x, 0 < x → |P.V x - P.V 0| ≤ L * x) {ka kb d0 : ℝ} (hka : 0 < ka)
    (hkab : ka ≤ kb) (hd0 : 0 < d0) {ε : ℝ} (hε : 0 < ε) : ∃ η0, 0 < η0 ∧ ∀ (k η : ℝ), ka ≤ k → k ≤ kb →
      0 < η → η ≤ η0 → d0 ≤ P.D k → ∃ γ : ℝ, 0 < γ ∧ |γ - gF P k η| ≤ ε * gF P k η ∧
        IsSimpleEig (GcG P.F P.V k η) γ ∧
        ∀ z : ℂ, 0 < z.re → (z ∉ (Gc P.F P.V k η).resolventSet ↔ z = γ) := by
  have hkb : 0 < kb := hka.trans_le hkab
  obtain ⟨ε1, M, hε1, hε12, hM, hcore⟩ := core hc hC kb hkb (d0 := d0 * ka) (by positivity)
  set ε2 := min ε (min ε1 (1 / 2)) with hε2
  have hε20 : 0 < ε2 := lt_min hε (lt_min hε1 (by norm_num))
  obtain ⟨η1, hη1, hloc⟩ := localise hc hC P hP hL hV hka hkab hd0 hε20
  obtain ⟨M2, hM2, hex⟩ := FKR_c hc hC kb hkb (d0 := d0 * ka) (by positivity) (ε := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨min η1 (min (ka ^ 4 / M) (ka ^ 4 / M2)), lt_min hη1 (lt_min (by positivity) (by positivity)),
    fun k η hka' hkb' hη hη0 hD => ?_⟩
  have hk : 0 < k := hka.trans_le hka'
  have hk4 : ka ^ 4 ≤ k ^ 4 := by gcongr
  have m1 : M * η ≤ k ^ 4 := by
    have : η ≤ ka ^ 4 / M := hη0.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀' hM] at this; exact this.trans hk4
  have m2 : M2 * η ≤ k ^ 4 := by
    have : η ≤ ka ^ 4 / M2 := hη0.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀' hM2] at this; exact this.trans hk4
  have hD' : d0 * ka / k ≤ P.D k := by
    refine le_trans ?_ hD
    rw [div_le_iff₀ hk]; gcongr
  have hDp : 0 < P.D k := hd0.trans_le hD
  obtain ⟨triv, hcore⟩ := hcore P k η hk hkb' hη m1 hD'
  set s := gF P k η with hs
  have hs0 : 0 < s := gF_pos P hk hη hDp
  have hloc' : ∀ z : ℂ, 0 < z.re → z ∉ (Gc P.F P.V k η).resolventSet → ‖z - s‖ ≤ ε2 * s := fun z hz hzr =>
    hloc k η z hka' hkb' hη (hη0.trans (min_le_left _ _)) hz hD hzr
  have near1 : ∀ z : ℂ, ‖z - s‖ ≤ ε2 * s → ‖z - s‖ ≤ ε1 * s := fun z h => h.trans (by
    gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have nearm : ∀ z1 z2 : ℂ, ‖z1 - s‖ ≤ ε2 * s → ‖z2 - s‖ ≤ ε2 * s → ‖z1 + z2‖ ≤ 3 * s ∧ s ≤ (z1 + z2).re := by
    intro z1 z2 h1 h2
    have e : z1 + z2 = (z1 - s) + (z2 - s) + (2 * s : ℝ) := by push_cast; ring
    have h12 : ε2 * s ≤ 1 / 2 * s := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
    constructor
    · rw [e]
      refine norm_add₃_le.trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
      have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
      simp only [Complex.sub_re, Complex.ofReal_re] at h3 h4
      rw [Complex.add_re]; linarith
  -- normalised eigenvector
  have eigv : ∀ z : ℂ, 0 < z.re → z ∉ (Gc P.F P.V k η).resolventSet →
      ∃ U, HH.p0 U = 1 ∧ ∀ W, ⟪W, PcOp P k η z U⟫ = 0 := by
    intro z hz hzr
    have hn := hloc' z hz hzr
    rw [Gc_resolvent_iff P hk hη hz] at hzr
    push Not at hzr
    obtain ⟨U, hU, hU0⟩ := hzr
    have h0 : HH.p0 U ≠ 0 := fun h => hU0 (triv z (near1 z hn) U h hU)
    refine ⟨(HH.p0 U)⁻¹ • U, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h0], fun W => ?_⟩
    rw [map_smul, inner_smul_right, hU, mul_zero]
  have uniq : ∀ z1 z2 : ℂ, ‖z1 - s‖ ≤ ε2 * s → ‖z2 - s‖ ≤ ε2 * s → ∀ U W : HH, HH.p0 U = 1 → HH.p0 W = 1 →
      (∀ X, ⟪X, PcOp P k η z1 U⟫ = 0) → (∀ X, ⟪X, PcOp P k η z2 W⟫ = 0) → z1 = z2 ∧ U = W := by
    intro z1 z2 h1 h2 U W hU hW hUe hWe
    obtain ⟨n1, n2⟩ := nearm z1 z2 h1 h2
    obtain ⟨a1, a2⟩ := hcore z1 z2 (near1 _ h1) (near1 _ h2) U W (U - W) (z2 - z1) (z1 + z2) hU hW
      (by rw [map_sub, hU, hW, sub_self]) hUe hWe n1 n2 (fun X => by
        rw [map_sub, inner_sub_right, hWe, sub_zero, add_comm z1 z2, ← Pc_diff, hUe, sub_zero])
    exact ⟨(sub_eq_zero.1 a1).symm, sub_eq_zero.1 a2⟩
  -- existence
  obtain ⟨γ, hγ1, -, hγr, -⟩ := hex P k η hk hkb' hη m2 hD'
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ1
  have hγc : (γ:ℂ) ≠ 0 := by exact_mod_cast hγ0.ne'
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hγz : 0 < (γ:ℂ).re := hγ0
  have hγn := hloc' γ hγz hγr
  obtain ⟨U, hU, hUe⟩ := eigv γ hγz hγr
  refine ⟨γ, hγ0, ?_, ?_, fun z hz => ⟨fun hzr => ?_, fun h => h ▸ hγr⟩⟩
  · have : ‖((γ - s : ℝ) : ℂ)‖ ≤ ε2 * s := by push_cast; exact hγn
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact this.trans (by gcongr; exact min_le_left _ _)
  · set x : H1 × H10 := (HH.p1 U, (γ / k : ℂ) • HH.p2 U) with hx
    have ek : (k / γ * (γ / k) : ℂ) = 1 := by field_simp
    have ek' : (γ / k * (k / γ) : ℂ) = 1 := by field_simp
    have hxU : HH.mk x.1 ((k / γ : ℂ) • x.2) = U := by
      refine HH.ext' rfl ?_
      rw [HH.x_mk, hx, smul_smul, ek, one_smul]; rfl
    have hx0 : x ≠ 0 := by
      intro h
      have : U = 0 := by
        rw [← hxU, h]
        refine HH.ext' ?_ ?_ <;> simp
      rw [this, map_zero] at hU; exact zero_ne_one hU
    refine ⟨x, hx0, (gc_ker P hk hη hγc x).2 (by rw [hxU]; exact hUe), ?_⟩
    have K2 : ∀ y : H1 × H10, (y, (γ:ℂ) • y) ∈ GcG P.F P.V k η → ∃ a : ℂ, y = a • x := by
      intro y hy
      have h1 := (gc_ker P hk hη hγc y).1 hy
      set Y := HH.mk y.1 ((k / γ : ℂ) • y.2) with hY
      have h2 : Y - HH.p0 Y • U = 0 := triv γ (near1 _ hγn) _ (by rw [map_sub, map_smul, hU, smul_eq_mul, mul_one, sub_self])
        (fun X => by rw [map_sub, map_smul, inner_sub_right, inner_smul_right, h1, hUe]; ring)
      have h3 := sub_eq_zero.1 h2
      refine ⟨HH.p0 Y, Prod.ext ?_ ?_⟩
      · have := congrArg HH.p1 h3; rw [map_smul] at this; exact this
      · have := congrArg HH.p2 h3
        rw [map_smul] at this
        have h4 : (k / γ : ℂ) • y.2 = HH.p0 Y • HH.p2 U := this
        calc y.2 = (γ / k : ℂ) • (k / γ : ℂ) • y.2 := by rw [smul_smul, ek', one_smul]
          _ = _ := by rw [h4, smul_comm]; rfl
    have K3 : ∀ (y : H1 × H10) (a : ℂ), (y, (γ:ℂ) • y + a • x) ∈ GcG P.F P.V k η → a = 0 := by
      intro y a hy
      have h1 := gc_jordan P hk hη hγc U a y hy
      set Y := HH.mk y.1 ((k / γ : ℂ) • y.2 - (a / γ) • HH.p2 U) with hY
      obtain ⟨n1, n2⟩ := nearm γ γ hγn hγn
      obtain ⟨a1, -⟩ := hcore γ γ (near1 _ hγn) (near1 _ hγn) U U (Y - HH.p0 Y • U) (-a) (2 * γ) hU hU
        (by rw [map_sub, map_smul, hU, smul_eq_mul, mul_one, sub_self]) hUe hUe (by rw [two_mul]; exact n1)
        (by rw [two_mul]; exact n2) (fun X => by
          rw [map_sub, map_smul, inner_sub_right, inner_smul_right, h1, hUe]; ring)
      exact neg_eq_zero.1 a1
    intro n
    induction n with
    | zero => intro y hy; exact ⟨0, by rw [zero_smul]; exact hy⟩
    | succ n ih =>
      rintro y ⟨y', hy', hy⟩
      obtain ⟨a, rfl⟩ := ih y' hy'
      have := K3 y a hy
      rw [this, zero_smul, add_zero] at hy
      exact K2 y hy
  · obtain ⟨W, hW, hWe⟩ := eigv z hz hzr
    exact (uniq z γ (hloc' z hz hzr) hγn W U hW hU hWe hUe).1

end

end Tearing
