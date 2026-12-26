import Tearing.Curve

/-! # Barston's criterion for an abstract quadratic family `T(z) = Q + z D₁ + z² D₂` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Bar (Q D1 D2 : H →L[ℂ] H) (ι : H →L[ℂ] ℂ) : Prop where
  sQ : ∀ u v, ⟪u, Q v⟫ = conj ⟪v, Q u⟫
  s1 : ∀ u v, ⟪u, D1 v⟫ = conj ⟪v, D1 u⟫
  s2 : ∀ u v, ⟪u, D2 v⟫ = conj ⟪v, D2 u⟫
  p1 : ∀ u, 0 ≤ (⟪u, D1 u⟫).re
  p2 : ∀ u, 0 ≤ (⟪u, D2 u⟫).re
  dp : ∀ u, u ≠ 0 → 0 < (⟪u, D1 u⟫).re ∨ 0 < (⟪u, D2 u⟫).re
  un : ∃ u, ι u = 1
  co : ∀ s : ℝ, 0 < s → ∃ d > 0, ∀ u, ι u = 0 → d * ‖u‖ ^ 2 ≤ (⟪u, Q u⟫).re + s * (⟪u, D1 u⟫).re + s ^ 2 * (⟪u, D2 u⟫).re

/-- the family -/
def BT (Q D1 D2 : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H := Q + z • D1 + z ^ 2 • D2
theorem BT_cont (Q D1 D2 : H →L[ℂ] H) : Continuous (BT Q D1 D2) := by
  have h1 : Continuous fun z : ℂ => z • D1 := continuous_id.smul continuous_const
  have h2 : Continuous fun z : ℂ => z ^ 2 • D2 := (continuous_pow 2).smul continuous_const
  exact (continuous_const.add h1).add h2
/-- the energy -/
def BE (Q D1 D2 : H →L[ℂ] H) (s : ℝ) (u : H) : ℝ := (⟪u, Q u⟫).re + s * (⟪u, D1 u⟫).re + s ^ 2 * (⟪u, D2 u⟫).re

theorem real_of_symm {T : H →L[ℂ] H} (h : ∀ u v, ⟪u, T v⟫ = conj ⟪v, T u⟫) (u : H) : ⟪u, T u⟫ = ((⟪u, T u⟫).re : ℂ) :=
  (Complex.conj_eq_iff_re.1 (h u u).symm).symm

namespace Bar

variable {Q D1 D2 : H →L[ℂ] H} {ι : H →L[ℂ] ℂ} (B : Bar Q D1 D2 ι)
include B

theorem T_self (z : ℂ) (u : H) : ⟪u, BT Q D1 D2 z u⟫ = ((⟪u, Q u⟫).re : ℂ) + z * (⟪u, D1 u⟫).re + z ^ 2 * (⟪u, D2 u⟫).re := by
  unfold BT
  simp only [add_apply, smul_apply, inner_add_right, inner_smul_right]
  rw [real_of_symm B.sQ u, real_of_symm B.s1 u, real_of_symm B.s2 u]; simp

theorem T_real (s : ℝ) (u : H) : ⟪u, BT Q D1 D2 s u⟫ = (BE Q D1 D2 s u : ℂ) := by
  rw [B.T_self]; unfold BE; push_cast; ring

theorem T_symm (s : ℝ) (u v : H) : ⟪u, BT Q D1 D2 s v⟫ = conj ⟪v, BT Q D1 D2 s u⟫ := by
  unfold BT
  simp only [add_apply, smul_apply, inner_add_right, inner_smul_right, map_add, map_mul, map_pow, Complex.conj_ofReal]
  rw [B.sQ u v, B.s1 u v, B.s2 u v]

theorem ker_real {z : ℂ} (hz : 0 < z.re) {u : H} (hu : u ≠ 0) (h : ⟪u, BT Q D1 D2 z u⟫ = 0) : z.im = 0 := by
  rw [B.T_self] at h
  have h1 := congrArg Complex.im h
  have e1 : (((⟪u, Q u⟫).re : ℂ) + z * (⟪u, D1 u⟫).re + z ^ 2 * (⟪u, D2 u⟫).re).im = z.im * ((⟪u, D1 u⟫).re + 2 * z.re * (⟪u, D2 u⟫).re) := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, sq, Complex.mul_re]; ring
  rw [e1, Complex.zero_im] at h1
  refine (mul_eq_zero.1 h1).resolve_right (ne_of_gt ?_)
  have a1 := B.p1 u; have a2 := B.p2 u
  have a3 := mul_nonneg hz.le a2
  rcases B.dp u hu with h | h
  · linarith
  · have := mul_pos hz h; linarith

theorem exists_min {s : ℝ} (hs : 0 < s) : ∃ Us : H, ι Us = 1 ∧ (∀ W, ι W = 0 → ⟪W, BT Q D1 D2 s Us⟫ = 0) ∧
    (∀ U, ‖ι U‖ ^ 2 * BE Q D1 D2 s Us ≤ BE Q D1 D2 s U) ∧
    ∀ U, (∀ W, ι W = 0 → ⟪W, BT Q D1 D2 s U⟫ = 0) → U = ι U • Us := by
  obtain ⟨d, hd, hco⟩ := B.co s hs
  obtain ⟨ua, hua⟩ := B.un
  have coer : ∀ u, ι u = 0 → d * ‖u‖ ^ 2 ≤ (⟪u, BT Q D1 D2 s u⟫).re := fun u hu => by
    rw [B.T_real, Complex.ofReal_re]; exact hco u hu
  obtain ⟨D, h1, h2, -⟩ := constrained_solution (BT Q D1 D2 s) ι (fun u => ‖u‖) (fun u => norm_nonneg u) one_pos
    (fun u => by rw [one_mul]) hd (fun u hu => (coer u hu).trans (Complex.re_le_norm _)) (Ua := ua)
  have h3 : ι (ua + D) = 1 := by rw [map_add, hua, h1, add_zero]
  refine ⟨ua + D, h3, h2, fun U => ?_, fun U hU => ?_⟩
  · have := form_lower_bound (BT Q D1 D2 s) (B.T_symm s) ι (fun u => ‖u‖) (fun u => norm_nonneg u) hd coer (Ua := ua + D) (r := 0)
      (fun W hW => by rw [h2 W hW]; simp) (fun a u => norm_smul _ _) h3 U
    rw [B.T_real, B.T_real, Complex.ofReal_re, Complex.ofReal_re] at this
    have h5 : 0 ≤ d / 2 * ‖U - ι U • (ua + D)‖ ^ 2 := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, sub_zero] at this
    linarith
  · exact constrained_unique (BT Q D1 D2 s) ι hd (fun u hu => (coer u hu).trans (Complex.re_le_norm _))
      (by rw [map_smul, h3]; simp) hU (fun W hW => by rw [map_smul, inner_smul_right, h2 W hW, mul_zero])

omit B in
variable (Q D1 D2 ι) in
/-- the minimum `𝔪(s)` -/
def m (s : ℝ) : ℝ := sInf (BE Q D1 D2 s '' {U | ι U = 1})

theorem m_isLeast {s : ℝ} (hs : 0 < s) : IsLeast (BE Q D1 D2 s '' {U | ι U = 1}) (m Q D1 D2 ι s) := by
  obtain ⟨Us, h1, -, h3, -⟩ := B.exists_min hs
  have : IsLeast (BE Q D1 D2 s '' {U | ι U = 1}) (BE Q D1 D2 s Us) := by
    refine ⟨⟨Us, h1, rfl⟩, ?_⟩
    rintro _ ⟨U, hU, rfl⟩
    have := h3 U
    rw [show ι U = 1 from hU] at this; simpa using this
  rw [m, this.csInf_eq]; exact this

theorem m_strictMono : StrictMonoOn (m Q D1 D2 ι) (Ioi 0) := by
  intro s hs s' hs' h
  obtain ⟨⟨U, hU, e⟩, -⟩ := B.m_isLeast hs'
  refine lt_of_le_of_lt ((B.m_isLeast hs).2 ⟨U, hU, rfl⟩) ?_
  rw [← e]
  have hs0 : 0 < s := hs
  have hU0 : U ≠ 0 := fun h0 => by rw [h0, mem_setOf_eq, map_zero] at hU; exact zero_ne_one hU
  have a1 := B.p1 U; have a2 := B.p2 U
  have h2 : 0 < s' ^ 2 - s ^ 2 := by nlinarith
  have b1 := mul_nonneg (sub_nonneg.2 h.le) a1
  have b2 := mul_nonneg h2.le a2
  unfold BE
  rcases B.dp U hU0 with h' | h'
  · have := mul_pos (sub_pos.2 h) h'; linarith
  · have := mul_pos h2 h'; linarith

theorem m_cont : ContinuousOn (m Q D1 D2 ι) (Ioi 0) := by
  obtain ⟨ua, hua⟩ := B.un
  obtain ⟨U, h1, h2⟩ := solution_curve (fun s : ℝ => BT Q D1 D2 s) (Ioi 0) ((BT_cont Q D1 D2).comp Complex.continuous_ofReal).continuousOn ι hua (fun s hs => by
    obtain ⟨d, hd, h⟩ := B.co s hs
    exact ⟨d, hd, fun u hu => by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [B.T_real, Complex.ofReal_re]; exact h u hu⟩)
  refine (Complex.continuous_re.comp_continuousOn h2).congr fun s hs => ?_
  obtain ⟨a1, a2⟩ := h1 s hs
  obtain ⟨Us, b1, b2, b3, b4⟩ := B.exists_min hs
  have e := b4 (U s) a2
  rw [a1, one_smul] at e
  obtain ⟨⟨W, hW, e2⟩, h5⟩ := B.m_isLeast hs
  simp only [Function.comp]
  rw [e, B.T_real, Complex.ofReal_re]
  apply le_antisymm (h5 ⟨Us, b1, rfl⟩)
  have := b3 W
  rw [show ι W = 1 from hW] at this
  rw [← e2]; simpa using this

theorem ker_iff {s : ℝ} (hs : 0 < s) : (∃ U : H, U ≠ 0 ∧ ∀ W, ⟪W, BT Q D1 D2 s U⟫ = 0) ↔ m Q D1 D2 ι s = 0 := by
  obtain ⟨Us, b1, b2, b3, b4⟩ := B.exists_min hs
  obtain ⟨d, hd, h⟩ := B.co s hs
  have h1 := kernel_iff (BT Q D1 D2 s) ι hd (fun u hu => by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [B.T_real, Complex.ofReal_re]; exact h u hu) b1 b2
  rw [h1, B.T_real]
  have hm : m Q D1 D2 ι s = BE Q D1 D2 s Us := by
    obtain ⟨⟨W, hW, e2⟩, h5⟩ := B.m_isLeast hs
    apply le_antisymm (h5 ⟨Us, b1, rfl⟩)
    have := b3 W
    rw [show ι W = 1 from hW] at this
    rw [← e2]; simpa using this
  rw [hm]; norm_cast

theorem ker_dim {s : ℝ} (hs : 0 < s) {U U' : H} (hU : U ≠ 0) (h : ∀ W, ⟪W, BT Q D1 D2 s U⟫ = 0) (h' : ∀ W, ⟪W, BT Q D1 D2 s U'⟫ = 0) :
    ∃ a : ℂ, U' = a • U := by
  obtain ⟨Us, h1, h2, h3, h4⟩ := B.exists_min hs
  have h5 := h4 U fun W _ => h W
  have h6 := h4 U' fun W _ => h' W
  have h7 : ι U ≠ 0 := fun h0 => hU (by rw [h5, h0, zero_smul])
  refine ⟨ι U' / ι U, ?_⟩
  nth_rewrite 2 [h5]
  rw [smul_smul, div_mul_cancel₀ _ h7]; exact h6

/-- kernels in the right half-plane -/
theorem ker_char {z : ℂ} (hz : 0 < z.re) : (∃ U : H, U ≠ 0 ∧ ∀ W, ⟪W, BT Q D1 D2 z U⟫ = 0) ↔ ∃ s : ℝ, 0 < s ∧ z = s ∧ m Q D1 D2 ι s = 0 := by
  constructor
  · rintro ⟨U, hU, h⟩
    have him := B.ker_real hz hU (h U)
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    refine ⟨z.re, hz, e, (B.ker_iff hz).1 ⟨U, hU, ?_⟩⟩
    rwa [e] at h
  · rintro ⟨s, hs, rfl, h⟩; exact (B.ker_iff hs).2 h

/-- existence and uniqueness of the zero of `𝔪` -/
theorem zero_unique {s1 s2 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (h1' : m Q D1 D2 ι s1 < 0) (h2' : 0 < m Q D1 D2 ι s2) :
    ∃ γ, s1 < γ ∧ γ < s2 ∧ m Q D1 D2 ι γ = 0 ∧ ∀ s, 0 < s → m Q D1 D2 ι s = 0 → s = γ := by
  have h12 : s1 ≤ s2 := by
    by_contra h; push Not at h
    have := B.m_strictMono h2 h1 h; linarith
  obtain ⟨γ, hγ, e⟩ := intermediate_value_Icc h12 (B.m_cont.mono fun x hx => h1.trans_le hx.1) ⟨h1'.le, h2'.le⟩
  refine ⟨γ, lt_of_le_of_ne hγ.1 fun h => by rw [← h] at e; linarith, lt_of_le_of_ne hγ.2 fun h => by rw [h] at e; linarith, e, fun s hs h => ?_⟩
  exact B.m_strictMono.injOn hs (h1.trans_le hγ.1) (h.trans e.symm)

end Bar

end

end Tearing
