import Tearing.LWc4

/-! # The fastest mode is attained -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem attain {E : Type*} [AddCommGroup E] [Module ℂ E] {A : Type*} [NormedRing A] [CompleteSpace A] (G : ℝ → (E →ₗ.[ℂ] E)) (T : ℝ × ℂ → A)
    (hT : ∀ p : ℝ × ℂ, 0 < p.1 → ContinuousAt T p)
    (hiff : ∀ k > 0, ∀ z : ℂ, 0 < z.re → (z ∉ (G k).resolventSet ↔ ¬ IsUnit (T (k, z)))) {k1 k2 R : ℝ} (hk1 : 0 < k1)
    (hbd : ∀ k ∈ Icc k1 k2, ∀ z : ℂ, 0 < z.re → z ∉ (G k).resolventSet → ‖z‖ ≤ R)
    (hpos : ∃ k ∈ Icc k1 k2, 0 < growth (G k)) :
    ∃ k0 ∈ Icc k1 k2, 0 < growth (G k0) ∧ ∀ k ∈ Icc k1 k2, growth (G k) ≤ growth (G k0) := by
  obtain ⟨k', hk', hg⟩ := hpos
  set a := growth (G k') / 2 with ha
  have ha0 : 0 < a := by positivity
  set S : Set (ℝ × ℂ) := Icc k1 k2 ×ˢ (Metric.closedBall (0:ℂ) R ∩ {z | a ≤ z.re}) with hS
  have hSc : IsCompact S := isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_re))
  have hTS : ContinuousOn T S := fun p hp => (hT p (hk1.trans_le hp.1.1)).continuousWithinAt
  set Sg : Set (ℝ × ℂ) := S ∩ T ⁻¹' {x | IsUnit x}ᶜ with hSg
  have hSgc : IsCompact Sg := hSc.of_isClosed_subset (hTS.preimage_isClosed_of_isClosed hSc.isClosed (Units.isOpen).isClosed_compl) inter_subset_left
  have mem : ∀ k ∈ Icc k1 k2, ∀ z : ℂ, a ≤ z.re → z ∉ (G k).resolventSet → (k, z) ∈ Sg := fun k hk z hz hz2 => by
    have hz0 : 0 < z.re := ha0.trans_le hz
    exact ⟨⟨hk, by simpa using hbd k hk z hz0 hz2, hz⟩, (hiff k (hk1.trans_le hk.1) z hz0).1 hz2⟩
  have hne : Sg.Nonempty := by
    have : a < growth (G k') := by linarith
    have hne' : {a | ∃ z : ℂ, z ∉ (G k').resolventSet ∧ 0 < z.re ∧ z.re = a}.Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h
      unfold growth at hg; rw [h, Real.sSup_empty] at hg; exact lt_irrefl _ hg
    obtain ⟨x, ⟨z, hz, hz0, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hne' this
    exact ⟨_, mem k' hk' z hx.le hz⟩
  obtain ⟨⟨k0, z0⟩, h0, hmax⟩ := hSgc.exists_isMaxOn hne (Complex.continuous_re.comp continuous_snd).continuousOn
  have hz0 : 0 < z0.re := ha0.trans_le h0.1.2.2
  have hz02 : z0 ∉ (G k0).resolventSet := (hiff k0 (hk1.trans_le h0.1.1.1) z0 hz0).2 h0.2
  have hge : z0.re ≤ growth (G k0) := by
    refine le_csSup ⟨R, ?_⟩ ⟨z0, hz02, hz0, rfl⟩
    rintro x ⟨z, hz, hz1, rfl⟩
    exact (Complex.re_le_norm z).trans (hbd k0 h0.1.1 z hz1 hz)
  refine ⟨k0, h0.1.1, hz0.trans_le hge, fun k hk => le_trans (Real.sSup_le ?_ hz0.le) hge⟩
  rintro x ⟨z, hz, hz1, rfl⟩
  rcases le_or_gt a z.re with h | h
  · exact hmax (mem k hk z h hz)
  · exact h.le.trans h0.1.2.2

theorem cont_gen {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (X0 X1 : E →L[ℂ] E) (A1 A2 : F →L[ℂ] E) (B1 B2 : E →L[ℂ] F) (L0 : F →L[ℂ] F) {f : ℝ × ℂ → (F →L[ℂ] F)} {g h : ℝ × ℂ → ℂ} {p : ℝ × ℂ}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) (hh : ContinuousAt h p) :
    ContinuousAt (fun p => X0 + A1.comp ((f p - L0).comp B1) + g p • X1 + h p • A2.comp ((f p).comp B2)) p := by
  refine ((continuousAt_const.add ?_).add (hg.smul continuousAt_const)).add (hh.smul ?_)
  · exact continuousAt_const.clm_comp ((hf.sub continuousAt_const).clm_comp continuousAt_const)
  · exact continuousAt_const.clm_comp (hf.clm_comp continuousAt_const)

theorem hquad (p : ℝ × ℂ) (hp : 0 < p.1) : ContinuousAt (fun p : ℝ × ℂ => p.2 ^ 2 / (p.1 : ℂ) ^ 2) p := by
  have h1 : ContinuousAt (fun p : ℝ × ℂ => p.2 ^ 2) p := (continuous_snd.pow 2).continuousAt
  have h2 : ContinuousAt (fun p : ℝ × ℂ => (p.1 : ℂ) ^ 2) p := ((Complex.continuous_ofReal.comp continuous_fst).pow 2).continuousAt
  have h3 : (p.1 : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hp.ne')
  exact h1.div₀ h2 h3
theorem hlin (η : ℝ) (p : ℝ × ℂ) : ContinuousAt (fun p : ℝ × ℂ => p.2 / (η:ℂ)) p := by fun_prop

theorem LapOp_cont : Continuous fun p : ℝ × ℂ => LapOp p.1 := by
  unfold LapOp; fun_prop

theorem Pc_contAt (P : Prof c C) (η : ℝ) (p : ℝ × ℂ) (hp : 0 < p.1) : ContinuousAt (fun p : ℝ × ℂ => PcOp P p.1 η p.2) p := by
  have e : (fun p : ℝ × ℂ => PcOp P p.1 η p.2) = fun p : ℝ × ℂ => penOp P 0 0 (mulL P.V) 0 +
      (HH.p1).adjoint.comp ((LapOp p.1 - LapOp 0).comp HH.p1) +
      (p.2 / η) • (wL P).adjoint.comp (wL P) +
      (p.2 ^ 2 / p.1 ^ 2) • (HH.x).adjoint.comp ((LapOp p.1).comp HH.x) := by
    funext p
    apply ContinuousLinearMap.ext; intro U
    apply ext_inner_left ℂ; intro W
    rw [PcOp, inner_penOp]
    simp only [add_apply, smul_apply, inner_add_right, inner_penOp, inner_smul_right, sub_apply, inner_sub_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_LapOp, zero_apply,
      inner_zero_right, zero_mul, Qs]
    have h1 : (1 : L2 →L[ℂ] L2) (wL P U) = wL P U := rfl
    rw [h1]; ring
  rw [e]
  have h1 : ContinuousAt (fun p : ℝ × ℂ => LapOp p.1) p := LapOp_cont.continuousAt
  have h2 := hquad p hp
  have h3 := hlin η p
  exact cont_gen _ _ _ _ _ _ _ h1 h3 h2

theorem Pt_contAt (P : Prof c C) (η : ℝ) (p : ℝ × ℂ) (hp : 0 < p.1) : ContinuousAt (fun p : ℝ × ℂ => PtOp P p.1 η p.2) p := by
  have e : (fun p : ℝ × ℂ => PtOp P p.1 η p.2) = fun p : ℝ × ℂ => penOp P 0 (mulL P.V) 0 0 +
      (HH.p1).adjoint.comp ((LapOp p.1 - LapOp 0).comp HH.p1) +
      (p.2 / η) • (wL P).adjoint.comp ((mulL P.r).comp (wL P)) +
      (p.2 ^ 2 / p.1 ^ 2) • (HH.x).adjoint.comp ((LapOp p.1).comp HH.x) := by
    funext p
    apply ContinuousLinearMap.ext; intro U
    apply ext_inner_left ℂ; intro W
    rw [PtOp, inner_penOp]
    simp only [add_apply, smul_apply, inner_add_right, inner_penOp, inner_smul_right, sub_apply, inner_sub_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_LapOp, zero_apply,
      inner_zero_right, zero_mul, Qs]
    ring
  rw [e]
  have h1 : ContinuousAt (fun p : ℝ × ℂ => LapOp p.1) p := LapOp_cont.continuousAt
  have h2 := hquad p hp
  have h3 := hlin η p
  exact cont_gen _ _ _ _ _ _ _ h1 h3 h2

theorem unit_iff {T : HH →L[ℂ] HH} (h : Function.Injective T → Function.Bijective T) :
    IsUnit T ↔ ∀ U, (∀ W, ⟪W, T U⟫ = 0) → U = 0 := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · intro h1 U hU
    have : T U = T 0 := by rw [map_zero]; exact ext_inner_left ℂ fun W => by rw [hU W, inner_zero_right]
    exact h1.1 this
  · intro h1
    exact h ((injective_iff_ker _).2 h1)

theorem Gc_unit (P : Prof c C) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) :
    z ∉ (Gc P.F P.V k η).resolventSet ↔ ¬ IsUnit (PcOp P k η z) := by
  rw [Gc_resolvent_iff P hk hη hz, unit_iff (PcOp_bij P hk hη hz)]

theorem Gt_unit (P : Prof c C) (hP : P.Mono) {k η : ℝ} (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) :
    z ∉ (Gt P.F P.V P.r k η).resolventSet ↔ ¬ IsUnit (PtOp P k η z) := by
  rw [Gt_resolvent_iff P hP hk hη hz, unit_iff (PtOp_bij P hk hz)]

/-- `γ ≤ K(k+η)` for all `k, η` -/
theorem growth_t_le (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 0 < K ∧ ∀ (P : Prof c C), P.Mono → ∀ k η : ℝ, 0 < k → 0 < η →
    growth (Gt P.F P.V P.r k η) ≤ K * (k + η) := by
  obtain ⟨K, q0, hK, hq0, h⟩ := lw_low hc hC
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  set β := c / C with hβ
  have hβ0 : 0 < β := by positivity
  set L := 1 / q0 + 2 * K / β + 1 + 2 * (C ^ 2 / c + K) / β with hL
  have p1 : 0 < 1 / q0 := by positivity
  have p2 : 0 < 2 * K / β := by positivity
  have p3 : 0 < 2 * (C ^ 2 / c + K) / β := by positivity
  have hL0 : 0 < L := by positivity
  refine ⟨L, hL0, fun P hP k η hk hη => ?_⟩
  rcases le_or_gt (P.D k) 0 with hD | hD
  · rw [(growth_t P hP hk hη).1 hD]; positivity
  obtain ⟨U, hU, hE⟩ := growth_t_state P hP hk hη hD
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = growth (Gt P.F P.V P.r k η) := ⟨_, rfl⟩
  rw [← hγd] at hE ⊢
  by_contra hcon
  push Not at hcon
  have hγ : 0 < γ := lt_trans (by positivity) hcon
  have g1 : L * k ≤ γ := (by gcongr; linarith : L * k ≤ L * (k + η)).trans hcon.le
  have g2 : L * η ≤ γ := (by gcongr; linarith : L * η ≤ L * (k + η)).trans hcon.le
  have q : ∀ a, 0 < a → a ≤ L → a * (k / γ) ≤ 1 := fun a ha haL => by
    rw [← mul_div_assoc, div_le_one hγ]; exact le_trans (by gcongr) g1
  have q1 : k / γ ≤ q0 := by have := q (1 / q0) p1 (by linarith); rwa [one_div, inv_mul_le_iff₀ hq0, mul_one] at this
  have q3 : K * (k / γ) ≤ β / 2 := by
    have := q (2 * K / β) p2 (by linarith)
    have e : 2 * K / β * (k / γ) = 2 * (K * (k / γ)) / β := by ring
    rw [e, div_le_one hβ0] at this; linarith
  have q4 : k / γ ≤ 1 := by have := q 1 one_pos (by linarith); rwa [one_mul] at this
  have hqp : 0 < k / γ := by positivity
  have h1 := h P hP k η γ hk hη hγ q1 U hU hE.le
  have b1 : β ≤ P.B / P.b := by rw [hβ]; gcongr; exacts [P.B_pos.le, P.b_pos, P.B_ge, P.b_le]
  have b2 : L ≤ γ / η := by rw [le_div_iff₀ hη]; exact g2
  have b3 : β / 2 ≤ P.B / P.b - K * (k / γ) := by linarith
  have b4 : L * (β / 2) ≤ γ / η * (P.B / P.b - K * (k / γ)) := by gcongr
  have b5 : (k / γ) ^ 2 * (P.I2 + K * (k / γ)) ≤ 1 ^ 2 * (C ^ 2 / c + K * 1) := by
    have := P.I2_nonneg
    gcongr; exact P.I2_le
  have b6 : (C ^ 2 / c + K) < L * (β / 2) := by
    have : 2 * (C ^ 2 / c + K) / β * (β / 2) = C ^ 2 / c + K := by field_simp
    calc _ = 2 * (C ^ 2 / c + K) / β * (β / 2) := this.symm
      _ < _ := by gcongr; linarith
  linarith

/-- the growth rate attains its maximum over compact wavenumber intervals on which it is not identically zero -/
theorem attain_c (P : Prof c C) {η : ℝ} (hη : 0 < η) {k1 k2 : ℝ} (hk1 : 0 < k1)
    (hpos : ∃ k ∈ Icc k1 k2, 0 < growth (Gc P.F P.V k η)) :
    ∃ k0 ∈ Icc k1 k2, 0 < growth (Gc P.F P.V k0 η) ∧ ∀ k ∈ Icc k1 k2, growth (Gc P.F P.V k η) ≤ growth (Gc P.F P.V k0 η) := by
  have := P.c_pos; have := P.C_pos
  refine attain (fun k => Gc P.F P.V k η) (fun p => PcOp P p.1 η p.2) (Pc_contAt P η) (fun k hk z hz => Gc_unit P hk hη hz) (R := 4 * C ^ 2 / c * k2) hk1 ?_ hpos
  intro k hk z hz hz2
  refine (z_le_k P (hk1.trans_le hk.1) hη hz hz2).trans ?_
  gcongr; exact hk.2

theorem attain_t (hc : 0 < c) (hC : 1 ≤ C) (P : Prof c C) (hP : P.Mono) {η : ℝ} (hη : 0 < η) {k1 k2 : ℝ} (hk1 : 0 < k1)
    (hpos : ∃ k ∈ Icc k1 k2, 0 < growth (Gt P.F P.V P.r k η)) :
    ∃ k0 ∈ Icc k1 k2, 0 < growth (Gt P.F P.V P.r k0 η) ∧ ∀ k ∈ Icc k1 k2, growth (Gt P.F P.V P.r k η) ≤ growth (Gt P.F P.V P.r k0 η) := by
  obtain ⟨K, hK, h⟩ := growth_t_le hc hC
  refine attain (fun k => Gt P.F P.V P.r k η) (fun p => PtOp P p.1 η p.2) (Pt_contAt P η) (fun k hk z hz => Gt_unit P hP hk hη hz) (R := K * (k2 + η)) hk1 ?_ hpos
  intro k hk z hz hz2
  have hk0 := hk1.trans_le hk.1
  obtain ⟨b1, b2⟩ := barston P hP hk0 hη
  have hD : 0 < P.D k := by
    by_contra hcon
    push Not at hcon
    exact hz2 (b1 hcon z hz)
  obtain ⟨γ, hγ, -, -, hsp⟩ := b2 hD
  have e1 := (hsp z hz).1 hz2
  have e2 := (growth_t P hP hk0 hη).2 hD
  have e3 := (hsp (growth (Gt P.F P.V P.r k η)) (by simpa using e2.1)).1 e2.2.2
  rw [e1, ← e3, Complex.norm_real, Real.norm_eq_abs, abs_of_pos e2.1]
  exact (h P hP k η hk0 hη).trans (by gcongr; exact hk.2)

end

end Tearing
