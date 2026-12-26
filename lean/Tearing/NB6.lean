import Tearing.NB5
import Tearing.NA4
import Tearing.Evol2

/-! # Heat multipliers on `L²(ℝ × ℤ)` and differentiability of mild solutions -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace Tearing

noncomputable section

variable {k : ℝ}

/-- a real multiplier, as a complex one -/
abbrev rc (m : ℝ × ℤ → ℝ) (p : ℝ × ℤ) : ℂ := ((m p : ℝ) : ℂ)

theorem rc_BM {m : ℝ × ℤ → ℝ} {C : ℝ} (h1 : Measurable m) (h2 : ∀ p, |m p| ≤ C) : BM (rc m) C :=
  ⟨Complex.measurable_ofReal.comp h1, fun p => by rw [Complex.norm_real]; exact h2 p⟩

variable (k) in
/-- heat multiplier -/
def he (ν t : ℝ) (p : ℝ × ℤ) : ℝ := Real.exp (-(ν * t * (La k p - 1)))

theorem he_meas (ν t : ℝ) : Measurable (he k ν t) := by unfold he; have := La_meas k; fun_prop
theorem he_pos (ν t : ℝ) (p : ℝ × ℤ) : 0 < he k ν t p := Real.exp_pos _
theorem he_le {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (p : ℝ × ℤ) : he k ν t p ≤ 1 := by
  unfold he; rw [Real.exp_le_one_iff]
  have := La_one k p
  have : 0 ≤ ν * t * (La k p - 1) := by have : 0 ≤ La k p - 1 := by linarith
                                        positivity
  linarith
theorem he_BM {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) : BM (rc (he k ν t)) 1 := rc_BM (he_meas ν t) fun p => by
  rw [abs_of_pos (he_pos ν t p)]; exact he_le hν ht p
theorem he_add (ν t s : ℝ) (p : ℝ × ℤ) : he k ν (t + s) p = he k ν t p * he k ν s p := by unfold he; rw [← Real.exp_add]; congr 1; ring
theorem he_zero (ν : ℝ) (p : ℝ × ℤ) : he k ν 0 p = 1 := by unfold he; simp

/-- cut-off factor keeping the bound `t^{-3/4}` for all times -/
def rho (t : ℝ) : ℝ := min 1 (t ^ (-(3/4) : ℝ))

variable (k) in
/-- the smoothing kernel `Λ^{3/2} e^{νtΔ}` -/
def kh (ν t : ℝ) (p : ℝ × ℤ) : ℝ := La k p ^ (3/4 : ℝ) * he k ν t p * rho t

theorem kh_meas (ν t : ℝ) : Measurable (kh k ν t) := by
  unfold kh; exact ((La_rpow_meas k _).mul (he_meas ν t)).mul_const _

theorem kh_bound {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : 0 < t) (p : ℝ × ℤ) : |kh k ν t p| ≤ (1 + 1 / ν) * Real.exp ν * t ^ (-(3/4) : ℝ) := by
  have hL := La_one k p
  have hL0 := La_pos k p
  have hr : 0 ≤ rho t := le_min zero_le_one (by positivity)
  have hr1 : rho t ≤ 1 := min_le_left _ _
  have hr2 : rho t ≤ t ^ (-(3/4) : ℝ) := min_le_right _ _
  have key : ∀ s, 0 ≤ s → s ^ (3/4:ℝ) * Real.exp (-(ν * s)) ≤ 1 + 1 / ν := fun s hs => by
    have h1 : s ^ (3/4:ℝ) ≤ 1 + s := by
      calc s ^ (3/4:ℝ) ≤ (1 + s) ^ (3/4:ℝ) := by gcongr; linarith
        _ ≤ (1 + s) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = _ := Real.rpow_one _
    have h2 : Real.exp (-(ν * s)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h3 : s * Real.exp (-(ν * s)) ≤ 1 / ν := by
      rw [le_div_iff₀ hν, Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_one (Real.exp_pos _)]
      have := Real.add_one_le_exp (ν * s); linarith
    calc _ ≤ (1 + s) * Real.exp (-(ν * s)) := by gcongr
      _ = Real.exp (-(ν * s)) + s * Real.exp (-(ν * s)) := by ring
      _ ≤ _ := add_le_add h2 h3
  have habs : |kh k ν t p| = La k p ^ (3/4 : ℝ) * he k ν t p * rho t := abs_of_nonneg (by have := (he_pos (k := k) ν t p).le; unfold kh; positivity)
  rw [habs]
  rcases le_total t 1 with h | h
  · have e1 : La k p ^ (3/4 : ℝ) = t ^ (-(3/4) : ℝ) * (t * La k p) ^ (3/4:ℝ) := by
      rw [Real.mul_rpow ht.le hL0.le, ← mul_assoc, ← Real.rpow_add ht]; norm_num
    have e2 : he k ν t p ≤ Real.exp (-(ν * (t * La k p))) * Real.exp ν := by
      unfold he; rw [← Real.exp_add]; gcongr; nlinarith
    calc _ ≤ La k p ^ (3/4 : ℝ) * (Real.exp (-(ν * (t * La k p))) * Real.exp ν) * 1 := by gcongr
      _ = t ^ (-(3/4) : ℝ) * ((t * La k p) ^ (3/4:ℝ) * Real.exp (-(ν * (t * La k p)))) * Real.exp ν := by rw [e1]; ring
      _ ≤ t ^ (-(3/4) : ℝ) * (1 + 1 / ν) * Real.exp ν := by gcongr; exact key _ (by positivity)
      _ = _ := by ring
  · have e2 : he k ν t p ≤ Real.exp (-(ν * La k p)) * Real.exp ν := by
      unfold he; rw [← Real.exp_add]; gcongr
      nlinarith [mul_nonneg (mul_nonneg hν.le (by linarith : (0:ℝ) ≤ t - 1)) (by linarith : (0:ℝ) ≤ La k p - 1)]
    calc _ ≤ La k p ^ (3/4 : ℝ) * (Real.exp (-(ν * La k p)) * Real.exp ν) * t ^ (-(3/4) : ℝ) := by gcongr
      _ = (La k p ^ (3/4:ℝ) * Real.exp (-(ν * La k p))) * Real.exp ν * t ^ (-(3/4) : ℝ) := by ring
      _ ≤ _ := by gcongr; exact key _ hL0.le

theorem kh_BM {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : 0 < t) : BM (rc (kh k ν t)) ((1 + 1 / ν) * Real.exp ν * t ^ (-(3/4) : ℝ)) := rc_BM (kh_meas ν t) (kh_bound hν ht)

theorem rho_cont : ContinuousOn rho (Ioi 0) := by
  unfold rho
  exact ContinuousOn.inf continuousOn_const (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (ne_of_gt ht))
theorem rho_one {t : ℝ} (ht : 0 < t) (h : t ≤ 1) : rho t = 1 := min_eq_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht h (by norm_num))

/-- strong continuity of the heat multipliers -/
theorem he_scont {ν : ℝ} (hν : 0 ≤ ν) (f : LG) : ContinuousOn (fun t => mG μZ (rc (he k ν t)) f) (Ici 0) :=
  mG_cont zero_le_one (fun t ht => he_BM hν ht) (fun p => (Complex.continuous_ofReal.comp (show Continuous fun t => he k ν t p by unfold he; fun_prop)).continuousOn) f

theorem kh_scont {ν : ℝ} (hν : 0 < ν) (f : LG) : ContinuousOn (fun t => mG μZ (rc (kh k ν t)) f) (Ioi 0) := by
  intro t0 ht0
  have ht0' : 0 < t0 := ht0
  have h1 : ContinuousOn (fun t => mG μZ (rc (kh k ν t)) f) (Ioi (t0 / 2)) := by
    refine mG_cont (C := (1 + 1 / ν) * Real.exp ν * (t0 / 2) ^ (-(3/4) : ℝ)) (by positivity) (fun t ht => ?_) (fun p => ?_) f
    · have ht' : t0 / 2 < t := ht
      refine (kh_BM hν (by linarith)).mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_rpow_of_nonpos (by positivity) ht'.le (by norm_num)
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      have e : Continuous fun t => La k p ^ (3/4:ℝ) * he k ν t p := by unfold he; fun_prop
      refine e.continuousOn.mul (rho_cont.mono fun t ht => ?_)
      have ht' : t0 / 2 < t := ht
      exact lt_trans (by positivity) ht'
  exact (h1.continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

/-! ### differentiability of mild solutions -/

variable (k) in
/-- heat multiplier restricted to `Λ² ≤ R`, for all real times -/
def hc (R ν t : ℝ) (p : ℝ × ℤ) : ℝ := if La k p ≤ R then he k ν t p else 0
variable (k) in
/-- its generator -/
def hc' (R ν t : ℝ) (p : ℝ × ℤ) : ℝ := if La k p ≤ R then -(ν * (La k p - 1)) * he k ν t p else 0

theorem setR (R : ℝ) : MeasurableSet {p : ℝ × ℤ | La k p ≤ R} := measurableSet_le (La_meas k) measurable_const

theorem he_leR {R ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) {p : ℝ × ℤ} (hp : La k p ≤ R) : he k ν t p ≤ Real.exp (ν * |t| * R) := by
  unfold he; gcongr
  have h1 := La_one k p
  have h2 : 0 ≤ La k p - 1 := by linarith
  calc -(ν * t * (La k p - 1)) = ν * (-t) * (La k p - 1) := by ring
    _ ≤ ν * |t| * (La k p - 1) := by gcongr; exact neg_le_abs t
    _ ≤ ν * |t| * R := by gcongr; linarith

theorem hc_BM {R ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) : BM (rc (hc k R ν t)) (Real.exp (ν * |t| * R)) := by
  refine rc_BM (Measurable.ite (setR R) (he_meas ν t) measurable_const) fun p => ?_
  unfold hc; split_ifs with h
  · rw [abs_of_pos (he_pos ν t p)]; exact he_leR hν t h
  · simp [Real.exp_nonneg]

theorem hc'_BM {R ν : ℝ} (hR : 0 ≤ R) (hν : 0 ≤ ν) (t : ℝ) : BM (rc (hc' k R ν t)) (ν * R * Real.exp (ν * |t| * R)) := by
  refine rc_BM (Measurable.ite (setR R) (by have := La_meas k; have := he_meas (k := k) ν t; fun_prop) measurable_const) fun p => ?_
  unfold hc'; split_ifs with h
  · have h1 := La_one k p
    have h2 : 0 ≤ La k p - 1 := by linarith
    rw [abs_mul, abs_neg, abs_of_pos (he_pos ν t p), abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hν) (he_leR hν t h) (he_pos ν t p).le (by positivity)
  · rw [abs_zero]; positivity

theorem hc_deriv {R ν : ℝ} (hR : 0 < R) (hν : 0 < ν) (t0 : ℝ) : HasDerivAt (fun t => mG μZ (rc (hc k R ν t))) (mG μZ (rc (hc' k R ν t0))) t0 := by
  set M := Real.exp (ν * (|t0| + 1 / (ν * R)) * R) with hM
  have hM1 : ∀ t, |t| ≤ |t0| + 1 / (ν * R) → Real.exp (ν * |t| * R) ≤ M := fun t ht => by rw [hM]; gcongr
  have hδ : 0 < 1 / (ν * R) := by positivity
  refine mG_deriv (μ := μZ) (m := fun t => rc (hc k R ν t)) (m' := fun t => rc (hc' k R ν t)) (C := max M (ν * R * M)) (K := M * (ν * R) ^ 2) (δ := 1 / (ν * R)) t0 (le_max_of_le_left (Real.exp_pos _).le) (by positivity) hδ (fun t ht => ?_) ?_ fun t ht p => ?_
  · refine (hc_BM hν.le t).mono ((hM1 t ?_).trans (le_max_left _ _))
    have := abs_sub_abs_le_abs_sub t t0; linarith
  · refine (hc'_BM hR.le hν.le t0).mono (le_trans ?_ (le_max_right _ _))
    gcongr; exact hM1 t0 (by linarith)
  · unfold rc hc hc'
    split_ifs with h
    · set x := -(ν * (t - t0) * (La k p - 1)) with hx
      have h1 := La_one k p
      have e1 : he k ν t p = he k ν t0 p * Real.exp x := by unfold he; rw [← Real.exp_add]; congr 1; rw [hx]; ring
      have hxa : |x| ≤ ν * R * |t - t0| := by
        rw [hx, abs_neg, abs_mul, abs_mul, abs_of_pos hν, abs_of_nonneg (by linarith : 0 ≤ La k p - 1)]
        calc _ ≤ ν * |t - t0| * R := by gcongr; linarith
          _ = _ := by ring
      have hx1 : |x| ≤ 1 := hxa.trans (by
        calc _ ≤ ν * R * (1 / (ν * R)) := by gcongr
          _ = 1 := by field_simp)
      have h2 := Real.abs_exp_sub_one_sub_id_le hx1
      have e2 : he k ν t p - he k ν t0 p - (t - t0) * (-(ν * (La k p - 1)) * he k ν t0 p) = he k ν t0 p * (Real.exp x - 1 - x) := by rw [e1, hx]; ring
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, e2, abs_mul, abs_of_pos (he_pos ν t0 p)]
      calc _ ≤ M * (ν * R * |t - t0|) ^ 2 := by
            gcongr
            · exact (he_leR hν.le t0 h).trans (hM1 t0 (by linarith))
            · refine h2.trans ?_
              rw [← sq_abs x]; gcongr
        _ = _ := by rw [mul_pow, sq_abs]; ring
    · simp; positivity

theorem set_lim {f : LG} (hf : ∀ R > 0, mG μZ (rc (hc k R 1 0)) f = 0) : f = 0 := by
  apply Lp.ext
  have h1 : ∀ n : ℕ, ∀ᵐ p ∂μZ, rc (hc k (n + 1) 1 0) p * f p = 0 := fun n => by
    filter_upwards [mG_ae (Real.exp_pos _).le (hc_BM (k := k) (R := n + 1) zero_le_one 0) f, Lp.coeFn_zero ℂ 2 μZ] with p a1 a2
    rw [← a1, hf _ (by positivity), a2]; rfl
  filter_upwards [ae_all_iff.2 h1, Lp.coeFn_zero ℂ 2 μZ] with p hp hp0
  rw [hp0]
  obtain ⟨n, hn⟩ := exists_nat_ge (La k p)
  have h2 := hp n
  have h3 : hc k (n + 1) 1 0 p = 1 := by unfold hc; rw [if_pos (by linarith), he_zero]
  unfold rc at h2; rw [h3] at h2; simpa using h2

variable (k) in
/-- `-ν(Λ²-1)Λ⁻²` -/
def dm (ν : ℝ) (p : ℝ × ℤ) : ℝ := -(ν * (La k p - 1)) * La k p ^ (-1:ℝ)
theorem dm_BM {ν : ℝ} (hν : 0 ≤ ν) : BM (rc (dm k ν)) ν := by
  refine rc_BM (by unfold dm; have := La_meas k; have := La_rpow_meas k (-1); fun_prop) fun p => ?_
  have h1 := La_one k p
  have h0 := La_pos k p
  unfold dm
  rw [La_inv, abs_mul, abs_neg, abs_of_nonneg (by have : 0 ≤ La k p - 1 := by linarith
                                                  positivity), abs_of_pos (by positivity), ← div_eq_mul_inv, div_le_iff₀ h0]
  gcongr; linarith

theorem La_neg_BM {s : ℝ} (hs : s ≤ 0) : BM (rc fun p => La k p ^ s) 1 := rc_BM (La_rpow_meas k s) fun p => by
  have h0 := La_pos k p
  rw [abs_of_pos (by positivity)]; exact Real.rpow_le_one_of_one_le_of_nonpos (La_one k p) hs

/-- bounded measurable multiplier, bound existentially quantified -/
def Bd (m : ℝ × ℤ → ℂ) : Prop := ∃ C, 0 ≤ C ∧ BM m C
theorem Bd.mul {m m' : ℝ × ℤ → ℂ} (h : Bd m) (h' : Bd m') : Bd fun p => m p * m' p := by
  obtain ⟨C, hC, h1⟩ := h; obtain ⟨C', hC', h2⟩ := h'; exact ⟨_, mul_nonneg hC hC', h1.mul h2⟩

theorem mG_comp {a b c : ℝ × ℤ → ℂ} (ha : Bd a) (hb : Bd b) (h : ∀ p, a p * b p = c p) (f : LG) : mG μZ a (mG μZ b f) = mG μZ c f := by
  obtain ⟨C, hC, h1⟩ := ha; obtain ⟨C', hC', h2⟩ := hb
  rw [mG_mul hC h1 hC' h2, mG_congr h]

theorem mG_comp' {a b : ℝ × ℤ → ℂ} (ha : Bd a) (hb : Bd b) (f : LG) : mG μZ a (mG μZ b f) = mG μZ (fun p => a p * b p) f := mG_comp ha hb (fun _ => rfl) f
theorem mG_cong {a b : ℝ × ℤ → ℂ} (h : ∀ p, a p = b p) (f : LG) : mG μZ a f = mG μZ b f := by rw [mG_congr h]

theorem hc_Bd {R ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) : Bd (rc (hc k R ν t)) := ⟨_, (Real.exp_pos _).le, hc_BM hν t⟩
theorem hc'_Bd {R ν : ℝ} (hR : 0 ≤ R) (hν : 0 ≤ ν) (t : ℝ) : Bd (rc (hc' k R ν t)) := ⟨_, by positivity, hc'_BM hR hν t⟩
theorem he_Bd {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) : Bd (rc (he k ν t)) := ⟨_, zero_le_one, he_BM hν ht⟩
theorem kh_Bd {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) : Bd (rc (kh k ν t)) := ⟨_, by positivity, kh_BM hν ht⟩
theorem La_Bd {s : ℝ} (hs : s ≤ 0) : Bd (rc fun p => La k p ^ s) := ⟨_, zero_le_one, La_neg_BM hs⟩
theorem dm_Bd {ν : ℝ} (hν : 0 ≤ ν) : Bd (rc (dm k ν)) := ⟨_, hν, dm_BM hν⟩

theorem md_l1 {R ν r : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ r) (f : LG) : mG μZ (rc (hc k R 1 0)) (mG μZ (rc fun p => La k p ^ (-1:ℝ)) (mG μZ (rc (he k ν r)) f)) =
    mG μZ (rc (hc k R ν r)) (mG μZ (rc fun p => La k p ^ (-1:ℝ)) f) := by
  have hL := La_Bd (k := k) (s := -1) (by norm_num)
  rw [mG_comp' hL (he_Bd hν hr), mG_comp' (hc_Bd zero_le_one 0) (hL.mul (he_Bd hν hr)), mG_comp' (hc_Bd hν r) hL]
  refine mG_cong (fun p => ?_) f
  simp only [rc, hc, he_zero]
  split_ifs <;> push_cast <;> ring

theorem md_l2 {R ν r s : ℝ} (hν : 0 < ν) (h1 : 0 < r - s) (h2 : r - s ≤ 1) (f : LG) :
    mG μZ (rc (hc k R 1 0)) (mG μZ (rc fun p => La k p ^ (-1:ℝ)) (mG μZ (rc (kh k ν (r - s))) f)) =
    mG μZ (rc (hc k R ν r)) (mG μZ (rc (hc k R ν (-s))) (mG μZ (rc fun p => La k p ^ (-(1/4):ℝ)) f)) := by
  have hL := La_Bd (k := k) (s := -1) (by norm_num)
  have hL4 := La_Bd (k := k) (s := -(1/4)) (by norm_num)
  have hK := kh_Bd (k := k) hν h1
  rw [mG_comp' hL hK, mG_comp' (hc_Bd zero_le_one 0) (hL.mul hK), mG_comp' (hc_Bd hν.le (-s)) hL4,
    mG_comp' (hc_Bd hν.le r) ((hc_Bd hν.le (-s)).mul hL4)]
  refine mG_cong (fun p => ?_) f
  have hL := La_pos k p
  have q1 : La k p ^ (-1:ℝ) * La k p ^ (3/4:ℝ) = La k p ^ (-(1/4):ℝ) := by rw [← Real.rpow_add hL]; norm_num
  have q2 : he k ν (r - s) p = he k ν r p * he k ν (-s) p := by rw [← he_add]; congr 1
  simp only [rc, hc, he_zero, kh, rho_one h1 h2, mul_one]
  split_ifs
  · rw [q2, ← q1]; push_cast; ring
  · push_cast; ring

theorem md_l3 {R ν r : ℝ} (hR : 0 ≤ R) (hν : 0 ≤ ν) (f : LG) : mG μZ (rc (hc' k R ν r)) f = mG μZ (rc (hc' k R ν 0)) (mG μZ (rc (hc k R ν r)) f) := by
  rw [mG_comp' (hc'_Bd hR hν 0) (hc_Bd hν r)]
  refine mG_cong (fun p => ?_) f
  simp only [rc, hc, hc', he_zero]
  split_ifs <;> push_cast <;> ring

theorem md_l4 {R ν : ℝ} (hR : 0 ≤ R) (hν : 0 ≤ ν) (f : LG) : mG μZ (rc (hc' k R ν 0)) (mG μZ (rc (hc k R 1 0)) (mG μZ (rc fun p => La k p ^ (-1:ℝ)) f)) =
    mG μZ (rc (hc k R 1 0)) (mG μZ (rc (dm k ν)) f) := by
  have hL := La_Bd (k := k) (s := -1) (by norm_num)
  rw [mG_comp' (hc_Bd zero_le_one 0) hL, mG_comp' (hc'_Bd hR hν 0) ((hc_Bd zero_le_one 0).mul hL),
    mG_comp' (hc_Bd zero_le_one 0) (dm_Bd hν)]
  refine mG_cong (fun p => ?_) f
  simp only [rc, hc, hc', he_zero, dm]
  split_ifs <;> push_cast <;> ring

theorem md_l5 {R ν r : ℝ} (hν : 0 ≤ ν) (f : LG) : mG μZ (rc (hc k R ν r)) (mG μZ (rc (hc k R ν (-r))) f) = mG μZ (rc (hc k R 1 0)) f := by
  refine mG_comp (hc_Bd hν r) (hc_Bd hν (-r)) (fun p => ?_) f
  have q : he k ν r p * he k ν (-r) p = 1 := by rw [← he_add, add_neg_cancel, he_zero]
  simp only [rc, hc, he_zero]
  split_ifs
  · rw [← Complex.ofReal_mul, q]
  · push_cast; ring

/-- a mild solution with values in `X`, multiplied by `Λ⁻²`, is a classical solution in `L²` -/
theorem mild_deriv {ν : ℝ} (hν : 0 < ν) {τ : ℝ} (hτ1 : τ ≤ 1) (a : LG) {G W : ℝ → LG} (hG : Continuous G) (hW : Continuous W)
    (hi : ∀ t ∈ Icc 0 τ, IntervalIntegrable (fun s => mG μZ (rc (kh k ν (t - s))) (G s)) volume 0 t)
    (h : ∀ t ∈ Icc 0 τ, W t = mG μZ (rc (he k ν t)) a + ∫ s in (0:ℝ)..t, mG μZ (rc (kh k ν (t - s))) (G s)) :
    ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun t => mG μZ (rc fun p => La k p ^ (-1:ℝ)) (W t))
      (mG μZ (rc (dm k ν)) (W t) + mG μZ (rc fun p => La k p ^ (-(1/4):ℝ)) (G t)) (Icc 0 τ) t := by
  set Λ := mG μZ (rc fun p => La k p ^ (-1:ℝ)) with hΛ
  set Kq := mG μZ (rc fun p => La k p ^ (-(1/4):ℝ)) with hKq
  set A := mG μZ (rc (dm k ν)) with hA
  set Y : ℝ → LG := fun t => A (W t) + Kq (G t) with hY
  have hYc : Continuous Y := (A.continuous.comp hW).add (Kq.continuous.comp hG)
  -- it is enough to show the integrated equation
  suffices key : ∀ t ∈ Icc 0 τ, Λ (W t) = Λ (W 0) + ∫ s in (0:ℝ)..t, Y s by
    intro t ht
    have h1 : HasDerivAt (fun t => Λ (W 0) + ∫ s in (0:ℝ)..t, Y s) (Y t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hYc.intervalIntegrable _ _) (hYc.stronglyMeasurableAtFilter _ _) hYc.continuousAt).const_add _
    exact h1.hasDerivWithinAt.congr (fun s hs => key s hs) (key t ht)
  intro t ht
  rw [← sub_eq_zero]
  refine set_lim (k := k) fun R hR => ?_
  -- cut-off quantities
  set S : ℝ → LG →L[ℂ] LG := fun t => mG μZ (rc (hc k R ν t)) with hS
  set S' : ℝ → LG →L[ℂ] LG := fun t => mG μZ (rc (hc' k R ν t)) with hS'
  set Pc0 := mG μZ (rc (hc k R 1 0)) with hPc
  have cS : ∀ t, HasDerivAt S (S' t) t := fun t => hc_deriv hR hν t
  have cS1 : Continuous S := continuous_iff_continuousAt.2 fun t => (cS t).continuousAt
  -- `z = Pc0 Λ W`
  set g : ℝ → LG := fun s => S (-s) (Kq (G s)) with hg
  have hgc : Continuous g := (cS1.comp continuous_neg).clm_apply (Kq.continuous.comp hG)
  have form : ∀ r ∈ Icc 0 τ, Pc0 (Λ (W r)) = S r (Λ a + ∫ s in (0:ℝ)..r, g s) := by
    intro r hr
    have l1 : ∀ f, Pc0 (Λ (mG μZ (rc (he k ν r)) f)) = S r (Λ f) := fun f => md_l1 hν.le hr.1 f
    have l2 : ∀ s ∈ Ioo 0 r, ∀ f, Pc0 (Λ (mG μZ (rc (kh k ν (r - s))) f)) = S r (S (-s) (Kq f)) := fun s hs f =>
      md_l2 hν (by linarith [hs.2]) (by linarith [hs.1, hr.2]) f
    rw [h r hr, map_add, map_add, l1, map_add]
    congr 1
    have e1 := ((Pc0.comp Λ).intervalIntegral_comp_comm (hi r hr)).symm
    have e2 := ((S r).intervalIntegral_comp_comm (hgc.intervalIntegrable (μ := volume) 0 r)).symm
    rw [e2]
    refine e1.trans ?_
    rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs => l2 s hs _
  set z : ℝ → LG := fun r => S r (Λ a + ∫ s in (0:ℝ)..r, g s) with hz
  have dz : ∀ r, HasDerivAt z (S' r (Λ a + ∫ s in (0:ℝ)..r, g s) + S r (g r)) r := fun r => by
    have h1 : HasDerivAt (fun r => Λ a + ∫ s in (0:ℝ)..r, g s) (g r) r :=
      (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _) (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).const_add _
    exact hd_clm (cS r) h1
  have dz' : ∀ r ∈ Icc 0 τ, S' r (Λ a + ∫ s in (0:ℝ)..r, g s) + S r (g r) = Pc0 (Y r) := by
    intro r hr
    have f1 := form r hr
    set X := Λ a + ∫ s in (0:ℝ)..r, g s with hX
    have h1 : S' r X = mG μZ (rc (hc' k R ν 0)) (S r X) := md_l3 hR.le hν.le X
    have h2 : mG μZ (rc (hc' k R ν 0)) (S r X) = Pc0 (A (W r)) := by rw [← f1]; exact md_l4 hR.le hν.le (W r)
    have h3 : S r (g r) = Pc0 (Kq (G r)) := md_l5 hν.le _
    rw [h1, h2, h3, ← map_add]
  have h0 : (0:ℝ) ∈ Icc 0 τ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsub : uIcc 0 t ⊆ Icc 0 τ := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := z) (f' := fun r => Pc0 (Y r)) (a := 0) (b := t) (fun r hr => by
    have := dz r; rw [dz' r (hsub hr)] at this; exact this) ((Pc0.continuous.comp hYc).intervalIntegrable _ _)
  have h5 := Pc0.intervalIntegral_comp_comm (hYc.intervalIntegrable (μ := volume) 0 t)
  rw [h5] at h4
  rw [map_sub, map_add, h4, form t ht, form 0 h0]
  simp only [hz]; abel

end

end Tearing
