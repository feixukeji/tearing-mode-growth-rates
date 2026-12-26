import Tearing.Vtt
import Tearing.ThmDbc2

/-! # Theorem E: `γ ~ (Δ'/I_v)(kb)^{1/3} η^{5/6} ν^{-1/6}`, transported resistivity -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C)

/-- the visco-resistive layer width `δ_v = (ην/(kb)²)^{1/6}` -/
def dV (k η ν : ℝ) : ℝ := (η * ν / (k * P.b) ^ 2) ^ (1/6 : ℝ)
/-- `γ_V = (Δ'/I_v)(kb)^{1/3} η^{5/6} ν^{-1/6}`, `Δ' = 2D` -/
def gV (k η ν : ℝ) : ℝ := 2 * P.D k / Iv * (k * P.b) ^ (1/3 : ℝ) * η ^ (5/6 : ℝ) * ν ^ (-(1/6) : ℝ)

variable {k η ν : ℝ} (hk : 0 < k) (hη : 0 < η) (hν : 0 < ν)
include hk hη hν

theorem dV_pos : 0 < dV P k η ν := by have := P.b_pos; unfold dV; positivity
theorem dV_pow : dV P k η ν ^ 6 = η * ν / (k * P.b) ^ 2 := by
  have := P.b_pos
  unfold dV
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem gV_eq : gV P k η ν = P.D k / Cv * η / dV P k η ν := by
  have hb := P.b_pos
  have hkb : 0 < k * P.b := by positivity
  have h1 : dV P k η ν = η ^ (1/6:ℝ) * ν ^ (1/6:ℝ) * (k * P.b) ^ (-(1/3):ℝ) := by
    unfold dV
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hη.le hν.le, div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_mul hkb.le, ← Real.rpow_neg hkb.le]
    norm_num
  have h2 : η / η ^ (1/6:ℝ) = η ^ (5/6:ℝ) := by
    nth_rewrite 1 [← Real.rpow_one η]; rw [← Real.rpow_sub hη]; norm_num
  have hCv : P.D k / Cv = 2 * P.D k / Iv := by unfold Cv; rw [div_div_eq_mul_div]; ring
  rw [h1, hCv, gV, Real.rpow_neg hν.le, Real.rpow_neg hkb.le, ← h2]
  have a1 : 0 < η ^ (1/6:ℝ) := by positivity
  have a2 : 0 < ν ^ (1/6:ℝ) := by positivity
  have a3 : 0 < (k * P.b) ^ (1/3:ℝ) := by positivity
  field_simp

theorem gV_pos (hD : 0 < P.D k) : 0 < gV P k η ν := by
  rw [gV_eq P hk hη hν]; have := Cv_pos; have := dV_pos P hk hη hν; positivity

/-- parameters of the energy at `s = R η/δ_v` -/
theorem par_V (R : ℝ) : (R * η / dV P k η ν) / η = R / dV P k η ν ∧
    (R * η / dV P k η ν) ^ 2 / k ^ 2 = (R / dV P k η ν) ^ 2 * P.b ^ 2 * dV P k η ν ^ 5 * (η * dV P k η ν / ν) ∧
    ν * (R * η / dV P k η ν) / k ^ 2 = R / dV P k η ν * (P.b ^ 2 * dV P k η ν ^ 6) := by
  have hb := P.b_pos
  have hd := dV_pos P hk hη hν
  have h6 := dV_pow P hk hη hν
  set d := dV P k η ν with hdd
  refine ⟨by field_simp, ?_, ?_⟩
  · have e : (R / d) ^ 2 * P.b ^ 2 * d ^ 5 * (η * d / ν) = R ^ 2 / d ^ 2 * P.b ^ 2 * η / ν * d ^ 6 := by field_simp
    rw [e, h6]; field_simp
  · rw [h6]; field_simp

omit hk hη hν in
theorem Wt_t (hP : P.Mono) : ∃ A, 0 ≤ A ∧ Wt P.r P.V A := by
  have hC := P.C_pos; have hc := P.c_pos; have hb := P.b_pos
  set A0 := C ^ 2 / c with hA0
  have hA00 : 0 < A0 := by positivity
  have h1 : ∀ x > 0, |P.r x - 1| ≤ A0 * x ^ 2 := fun x hx => by
    have h3 : P.r x - 1 = (P.F1 x - P.b) / P.b := by unfold Prof.r; field_simp
    rw [h3, abs_div, abs_of_pos hb]
    calc _ ≤ C ^ 2 * x ^ 2 / c := by gcongr; exacts [P.F1_sub_le (le_of_lt hx), P.b_ge]
      _ = _ := by rw [hA0]; ring
  refine ⟨C + (2 * A0 + 1), by positivity, P.bddr, P.bddV, fun x hx => (div_pos (hP.F1_pos x (le_of_lt hx)) hb).le, fun x hx => hP.V_nonneg x (le_of_lt hx),
    fun x hx => ((le_abs_self _).trans (P.V_le (le_of_lt hx))).trans (by linarith), fun x hx => (h1 x hx).trans (by gcongr; linarith), fun x hx => ?_⟩
  have hx0 : 0 < x := hx
  set A := C + (2 * A0 + 1) with hA
  have hAp : 0 < A := by positivity
  rcases le_total 1 (A * x) with h | h
  · linarith [Real.sqrt_nonneg (2 * P.r x)]
  · have h2 : A0 * x ^ 2 ≤ 1 / 2 := by
      have h3 : (2 * A0 + 1) * x ≤ 1 := le_trans (by gcongr; linarith) h
      nlinarith [mul_pos hA00 hx0]
    have h4 := (abs_le.1 (h1 x hx)).1
    have : 1 ≤ √(2 * P.r x) := Real.one_le_sqrt.2 (by linarith)
    have : 0 ≤ A * x := by positivity
    linarith

theorem EVv_eq (hP : P.Mono) (s : ℝ) (U : HV) : EVv P k η ν s U =
    (⟪U, EmV P k (fun x => s / η * P.r x + P.V x) (s ^ 2 / k ^ 2) (ν * s / k ^ 2) U⟫).re := by
  obtain ⟨A, -, hW⟩ := Wt_t P hP
  rw [EmV_self P k (hW.bm _), Complex.ofReal_re, hW.wq_eq, EVv, EE]; ring

omit hη hν in
/-- the minimum of the viscous energy near `s ~ η/δ_v` -/
theorem mV_asym (hP : P.Mono) {R1 : ℝ} (hR1 : 0 < R1) : ∃ K, 0 < K ∧ ∀ (η ν R : ℝ), 0 < η → 0 < ν → 0 < R → R ≤ R1 → dV P k η ν ≤ 1 →
    |mV P k η ν (R * η / dV P k η ν) - (-P.D k + R * Cv)| ≤ K * (dV P k η ν + η * dV P k η ν / ν) := by
  obtain ⟨A, hA, hW⟩ := Wt_t P hP
  obtain ⟨K, hK, h⟩ := vis_main P hk hA hR1
  refine ⟨K, hK, fun η ν R hη hν hR hR' hd1 => ?_⟩
  have hd := dV_pos P hk hη hν
  obtain ⟨q1, q2, q3⟩ := par_V P hk hη hν R
  set d := dV P k η ν with hdd
  have hs : 0 < R * η / d := by positivity
  obtain ⟨a1, -, a3⟩ := h P.r P.V hW d hd hd1 (η * d / ν) R (by positivity) hR hR' _ _ _ rfl rfl rfl
  rw [← q2, ← q3, ← q1] at a1
  rw [← q2, ← q3, ← q1] at a3
  rw [← EVv_eq P hk hη hν hP] at a1
  obtain ⟨⟨U, hU, e⟩, hmin⟩ := mV_isLeast P hP hk hη hν hs
  have b1 := a3 U
  have b2 := hmin ⟨UV P hk hd hd1, UV_p0 P hk hd hd1, rfl⟩
  rw [← EVv_eq P hk hη hν hP, e, show HV.p0 U = 1 from hU, norm_one, one_pow, one_mul] at b1
  have b3 : ∀ y : ℝ, 0 ≤ 1 / 2 * y ^ 2 := fun y => by positivity
  have b4 := b3 (NVv P k (fun x => R * η / d / η * P.r x + P.V x) ((R * η / d) ^ 2 / k ^ 2) (ν * (R * η / d) / k ^ 2) (U - (1:ℂ) • UV P hk hd hd1))
  rw [abs_le]
  constructor
  · linarith
  · linarith [(abs_le.1 a1).2]

omit hη hν in
/-- **Theorem E**, transported resistivity. -/
theorem ThmE_t (hP : P.Mono) (hD : 0 < P.D k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ d0 > 0, ∀ (η ν : ℝ), 0 < η → 0 < ν →
    dV P k η ν ≤ d0 → η * dV P k η ν / ν ≤ d0 →
      (1 - ε) * gV P k η ν ≤ growth (GtV P.F P.V P.r k η ν) ∧ growth (GtV P.F P.V P.r k η ν) ≤ (1 + ε) * gV P k η ν := by
  have hCv := Cv_pos
  set R0 := P.D k / Cv with hR0
  have hR00 : 0 < R0 := by positivity
  obtain ⟨K, hK, h⟩ := mV_asym P hk hP (R1 := 2 * R0) (by positivity)
  refine ⟨min 1 (P.D k * ε / (4 * K)), lt_min one_pos (by positivity), fun η ν hη hν h1 h2 => ?_⟩
  have hd := dV_pos P hk hη hν
  have hd1 := h1.trans (min_le_left _ _)
  have h1' := h1.trans (min_le_right _ _)
  have h2' := h2.trans (min_le_right _ _)
  have herr : K * (dV P k η ν + η * dV P k η ν / ν) ≤ P.D k * ε / 2 := by
    calc _ ≤ K * (P.D k * ε / (4 * K) + P.D k * ε / (4 * K)) := by gcongr
      _ = _ := by field_simp; ring
  have hg := gV_pos P hk hη hν hD
  have eg : ∀ Λ : ℝ, Λ * gV P k η ν = Λ * R0 * η / dV P k η ν := fun Λ => by rw [gV_eq P hk hη hν, ← hR0]; ring
  have key : ∀ Λ : ℝ, 0 < Λ → Λ ≤ 2 → |mV P k η ν (Λ * gV P k η ν) - P.D k * (Λ - 1)| ≤ P.D k * ε / 2 := fun Λ hΛ hΛ2 => by
    have := (h η ν (Λ * R0) hη hν (by positivity) (by gcongr) hd1).trans herr
    rw [← eg] at this
    have e : -P.D k + Λ * R0 * Cv = P.D k * (Λ - 1) := by rw [hR0]; field_simp; ring
    rwa [e] at this
  obtain ⟨γ, hγ, h0, -, hspec⟩ := (barstonV P hP hk hη hν).2 hD
  have hgr : growth (GtV P.F P.V P.r k η ν) = γ :=
    growth_eq _ hγ ((hspec γ (by simpa using hγ)).2 rfl) (fun z hz hz2 => by rw [(hspec z hz).1 hz2]; simp)
  rw [hgr]
  have hmon := (barV P hP hk hη hν).m_strictMono
  constructor
  · by_contra hcon
    push Not at hcon
    have h5 : mV P k η ν γ < mV P k η ν ((1 - ε) * gV P k η ν) := hmon hγ (show (1 - ε) * gV P k η ν ∈ Ioi 0 from mul_pos (by linarith : (0:ℝ) < 1 - ε) hg) hcon
    have h6 := (abs_le.1 (key (1 - ε) (by linarith) (by linarith))).2
    rw [h0] at h5
    nlinarith [mul_pos hD hε]
  · by_contra hcon
    push Not at hcon
    have h5 : mV P k η ν ((1 + ε) * gV P k η ν) < mV P k η ν γ := hmon (show (1 + ε) * gV P k η ν ∈ Ioi 0 from mul_pos (by linarith : (0:ℝ) < 1 + ε) hg) hγ hcon
    have h6 := (abs_le.1 (key (1 + ε) (by linarith) (by linarith))).1
    rw [h0] at h5
    nlinarith [mul_pos hD hε]

end

end Tearing
