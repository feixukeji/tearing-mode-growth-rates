import Tearing.LW2

/-! # Theorem D (c), transported resistivity: the asymptotic law `(bB⁻¹∫F'²)^{1/3}(k²η)^{1/3}` -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

variable {c C : ℝ}

theorem ek_mem {k : ℝ} (hk : 0 < k) (a : ℝ) : MemLp (fun x => ((a * Real.exp (-(k * x)) : ℝ) : ℂ)) 2 μp :=
  (memLp_exp2 (B2 := 0) (a2 := 1) (B1 := |a|) (by fun_prop) hk one_pos (abs_nonneg _) le_rfl
    fun x hx => by rw [zero_mul, add_zero, abs_mul, Real.abs_exp]).1

theorem hexp (k x : ℝ) : HasDerivAt (fun x => Real.exp (-(k * x))) (-k * Real.exp (-(k * x))) x := by
  have h1 : HasDerivAt (fun x => -(k * x)) (-(k * 1)) x := ((hasDerivAt_id x).const_mul k).fun_neg
  convert h1.exp using 1; ring

/-- `e^{-kx}` -/
def ekH {k : ℝ} (hk : 0 < k) : H1 := H1.ofR (fun x => 1 * Real.exp (-(k * x))) (fun x => -k * Real.exp (-(k * x))) (by fun_prop)
  (fun x _ => by
    have := (hexp k x).const_mul 1
    convert this using 1; ring) (ek_mem hk 1) (ek_mem hk (-k))

theorem ek_bd (P : Prof c C) {k m x : ℝ} (hk : 0 < k) (hm : 0 ≤ m) (hx : 0 ≤ x) : |m * P.F x * Real.exp (-(k * x))| ≤ m * C * Real.exp (-(k * x)) := by
  rw [abs_mul, abs_mul, Real.abs_exp, abs_of_nonneg hm, abs_of_nonneg (P.F_nonneg hx)]
  gcongr; exact P.F_le x hx

theorem ek_bd' (P : Prof c C) {k m x : ℝ} (hk : 0 < k) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    |m * (P.F1 x - k * P.F x) * Real.exp (-(k * x))| ≤ m * (C + k * C) * Real.exp (-(k * x)) := by
  rw [abs_mul, abs_mul, Real.abs_exp, abs_of_nonneg hm]
  gcongr
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hk, abs_of_nonneg (P.F_nonneg hx)]
  gcongr
  · exact P.F1_le hx
  · exact P.F_le x hx

/-- `m F e^{-kx}` -/
def fkH (P : Prof c C) {k m : ℝ} (hk : 0 < k) (hm : 0 ≤ m) : H1 :=
  H1.ofR (fun x => m * P.F x * Real.exp (-(k * x))) (fun x => m * (P.F1 x - k * P.F x) * Real.exp (-(k * x)))
  (by have := P.F_cont; fun_prop)
  (fun x hx => by
    have := ((P.hF x hx).const_mul m).fun_mul (hexp k x)
    convert this using 1; ring)
  (memLp_exp2 (B2 := 0) (a2 := 1) (by have := P.F_cont; fun_prop) hk one_pos (show 0 ≤ m * C by have := P.C_pos; positivity) le_rfl
    fun x hx => by rw [zero_mul, add_zero]; exact ek_bd P hk hm hx.le).1
  (memLp_exp2 (B2 := 0) (a2 := 1) (by have := P.F_cont; have := P.F1_cont; fun_prop) hk one_pos
    (show 0 ≤ m * (C + k * C) by have := P.C_pos; positivity) le_rfl
    fun x hx => by rw [zero_mul, add_zero]; exact ek_bd' P hk hm hx.le).1

theorem ekH_d {k : ℝ} (hk : 0 < k) : (H1.d (ekH hk) : ℝ → ℂ) =ᵐ[μp] fun x => ((-k * Real.exp (-(k * x)) : ℝ) : ℂ) := H1.ofR_d
theorem fkH_d (P : Prof c C) {k m : ℝ} (hk : 0 < k) (hm : 0 ≤ m) : (H1.d (fkH P hk hm) : ℝ → ℂ) =ᵐ[μp]
    fun x => ((m * (P.F1 x - k * P.F x) * Real.exp (-(k * x)) : ℝ) : ℂ) := H1.ofR_d

theorem fkH_zero (P : Prof c C) {k m : ℝ} (hk : 0 < k) (hm : 0 ≤ m) : H1.f (fkH P hk hm) 0 = 0 := by
  unfold fkH; rw [H1.ofR_f le_rfl, P.F0]; simp

/-- the trial state -/
def Ulw (P : Prof c C) {k m : ℝ} (hk : 0 < k) (hm : 0 ≤ m) : HH := HH.mk (ekH hk) ⟨fkH P hk hm, fkH_zero P hk hm⟩

theorem norm_sq_of_ae {g : L2} {h : ℝ → ℝ} (e : (g : ℝ → ℂ) =ᵐ[μp] fun x => (h x : ℂ)) : ‖g‖ ^ 2 = ∫ x in Ioi (0:ℝ), h x ^ 2 := by
  rw [L2.norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [e] with x hx; rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem e2k {k : ℝ} (hk : 0 < k) : IntegrableOn (fun x => Real.exp (-(k * x)) ^ 2) (Ioi 0) ∧ ∫ x in Ioi (0:ℝ), Real.exp (-(k * x)) ^ 2 = 1 / (2 * k) := by
  have h := exp_int (2 * k) (by positivity) 0
  have e : ∀ x, Real.exp (-(k * x)) ^ 2 = Real.exp (-(2 * k * x)) := fun x => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp only [e]
  exact ⟨h.1, by rw [h.2]; simp⟩

theorem trial_lw (hc : 0 < c) (hC : 1 ≤ C) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C), P.Mono → ∀ (k η s : ℝ) (hk : 0 < k) (_ : 0 < η) (_ : 0 < s)
    (hm : 0 ≤ (k / s) ^ 2), (k / s) ^ 2 ≤ 1 / K →
    EE P k η s (Ulw P hk hm) ≤ k + s / η * (P.B / P.b) - (k / s) ^ 2 * P.I2 + K * (k / s) ^ 2 * (k + (k / s) ^ 2) := by
  obtain ⟨J, hJ, iJ, lJ⟩ := mom hc
  have hC0 : 0 < C := by linarith
  refine ⟨C ^ 2 + 4 * C ^ 3 * J + C ^ 5 * J, by nlinarith [show 0 < 4 * C ^ 3 * J by positivity, show 0 < C ^ 5 * J by positivity],
    fun P hP k η s hk hη hs hm hm1 => ?_⟩
  set K := C ^ 2 + 4 * C ^ 3 * J + C ^ 5 * J with hK
  have hK0 : 0 < K := by positivity
  set m := (k / s) ^ 2 with hmd
  have hmp : 0 < m := by positivity
  have hmC : m * C ^ 2 ≤ 1 := by
    calc _ ≤ 1 / K * C ^ 2 := by gcongr
      _ = C ^ 2 / K := by ring
      _ ≤ 1 := by rw [div_le_one hK0, hK]; have : 0 < 4 * C ^ 3 * J := by positivity
                  have : 0 < C ^ 5 * J := by positivity
                  linarith
  have hb := P.b_pos
  obtain ⟨i2, e2⟩ := e2k hk
  -- facts on the weights
  have hE1 : ∀ x, 0 ≤ x → Real.exp (-(k * x)) ≤ 1 := fun x hx => Real.exp_le_one_iff.2 (by nlinarith)
  -- (1)
  have t1 : nk2 k (ekH hk) = k := by
    unfold nk2
    have a1 : ‖H1.toL2 (ekH hk)‖ ^ 2 = 1 / (2 * k) := by
      rw [H1.norm_toL2_sq, ← e2]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      change ‖H1.f (ekH hk) x‖ ^ 2 = _
      unfold ekH; rw [H1.ofR_f (le_of_lt hx), Complex.norm_real, Real.norm_eq_abs, sq_abs, one_mul]
    have a2 : ‖H1.d (ekH hk)‖ ^ 2 = k ^ 2 * (1 / (2 * k)) := by
      rw [norm_sq_of_ae (ekH_d hk), ← e2, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      ring
    rw [a1, a2]; field_simp; norm_num
  -- the state
  have hw : ∀ᵐ x ∂μp, wL P (Ulw P hk hm) x = ((Real.exp (-(k * x)) * (1 - m * P.F x ^ 2) : ℝ) : ℂ) := by
    filter_upwards [wL_ae P (Ulw P hk hm), ae_μp_pos] with x h1 hx
    rw [h1]; unfold Ulw; rw [HH.p1_mk, HH.x_mk]
    change H1.f (ekH hk) x - _ * H1.f (fkH P hk hm) x = _
    unfold ekH fkH; rw [H1.ofR_f hx.le, H1.ofR_f hx.le]; push_cast; ring
  have hF : ∀ x, 0 ≤ x → 0 ≤ 1 - m * P.F x ^ 2 ∧ 1 - m * P.F x ^ 2 ≤ 1 := fun x hx => by
    have h1 := P.F_le x hx; have h2 := P.F_nonneg hx
    have : m * P.F x ^ 2 ≤ m * C ^ 2 := by gcongr
    constructor
    · linarith
    · have : 0 ≤ m * P.F x ^ 2 := by positivity
      linarith
  -- (2)
  have t2 : wq P.r (wL P (Ulw P hk hm)) ≤ P.B / P.b := by
    have e0 : ∫ x in Ioi (0:ℝ), P.r x = P.B / P.b := by
      unfold Prof.r; rw [integral_div, P.F1_integral]
    rw [wq, ← e0]
    refine integral_mono_ae (wq_int P.bddr _) (P.F1_int.div_const _) ?_
    filter_upwards [hw, ae_μp_pos] with x h1 hx
    have hr : 0 ≤ P.r x := (div_pos (hP.F1_pos x hx.le) hb).le
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    obtain ⟨a1, a2⟩ := hF x hx.le
    have : (Real.exp (-(k * x)) * (1 - m * P.F x ^ 2)) ^ 2 ≤ 1 := by
      apply pow_le_one₀ (by positivity)
      exact mul_le_one₀ (hE1 x hx.le) a1 a2
    calc _ ≤ P.r x * 1 := by gcongr
      _ = _ := mul_one _
  -- (3)
  have t3 : wq P.V (wL P (Ulw P hk hm)) - wq P.V (H1.toL2 (ekH hk)) ≤ -2 * m * P.I2 + (4 * C ^ 3 * k + C ^ 5 * m) * m * J := by
    have iw := wq_int P.bddV (wL P (Ulw P hk hm))
    have iψ := wq_int P.bddV (H1.toL2 (ekH hk))
    rw [wq, wq, ← integral_sub iw iψ, ← P.VFF_integral]
    have iR : Integrable (fun x => -2 * m * (P.V x * P.F x ^ 2) + (4 * C ^ 3 * k + C ^ 5 * m) * m * ((1 + x) ^ 2 * Real.exp (-(c * x)))) μp :=
      (P.VFF_int.const_mul _).add (iJ.const_mul _)
    have key : ∀ᵐ x ∂μp, P.V x * ‖wL P (Ulw P hk hm) x‖ ^ 2 - P.V x * ‖H1.toL2 (ekH hk) x‖ ^ 2 ≤
        -2 * m * (P.V x * P.F x ^ 2) + (4 * C ^ 3 * k + C ^ 5 * m) * m * ((1 + x) ^ 2 * Real.exp (-(c * x))) := by
      filter_upwards [hw, H1.ae_eq (ekH hk), ae_μp_pos] with x h1 h2 hx
      have h2' : H1.f (ekH hk) x = ((1 * Real.exp (-(k * x)) : ℝ) : ℂ) := by unfold ekH; rw [H1.ofR_f hx.le]
      rw [h1, h2, h2', Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, one_mul]
      have hV := hP.V_nonneg x hx.le
      have v1 := P.V_dec x hx.le
      rw [abs_of_nonneg hV] at v1
      have hF0 := P.F_nonneg hx.le
      have hF1 := P.F_le x hx.le
      set e := Real.exp (-(k * x)) with he
      have he0 : 0 < e := Real.exp_pos _
      have he1 : 1 - 2 * k * x ≤ e ^ 2 := by
        rw [he, ← Real.exp_nat_mul]
        have := Real.add_one_le_exp ((2:ℕ) * (-(k * x)))
        push_cast at this ⊢; linarith
      have he2 : e ^ 2 ≤ 1 := pow_le_one₀ he0.le (hE1 x hx.le)
      have w1 : 0 ≤ m * (P.V x * P.F x ^ 2) := by positivity
      have w2 : m * (P.V x * P.F x ^ 2) * (1 - e ^ 2) ≤ m * (C * Real.exp (-(c * x)) * C ^ 2) * (2 * k * (1 + x) ^ 2) := by
        have : 1 - e ^ 2 ≤ 2 * k * (1 + x) ^ 2 := by nlinarith
        have h0 : 0 ≤ 1 - e ^ 2 := by linarith
        gcongr
      have w3 : e ^ 2 * (m ^ 2 * (P.V x * P.F x ^ 4)) ≤ 1 * (m ^ 2 * (C * Real.exp (-(c * x)) * C ^ 4)) := by gcongr
      have w4 : 1 * (m ^ 2 * (C * Real.exp (-(c * x)) * C ^ 4)) ≤ m ^ 2 * (C * Real.exp (-(c * x)) * C ^ 4) * (1 + x) ^ 2 := by
        have : 0 ≤ m ^ 2 * (C * Real.exp (-(c * x)) * C ^ 4) := by positivity
        rw [one_mul]; exact le_mul_of_one_le_right this (by nlinarith)
      calc P.V x * (e * (1 - m * P.F x ^ 2)) ^ 2 - P.V x * e ^ 2
          = -2 * m * (P.V x * P.F x ^ 2) + 2 * (m * (P.V x * P.F x ^ 2) * (1 - e ^ 2)) + e ^ 2 * (m ^ 2 * (P.V x * P.F x ^ 4)) := by ring
        _ ≤ -2 * m * (P.V x * P.F x ^ 2) + 2 * (m * (C * Real.exp (-(c * x)) * C ^ 2) * (2 * k * (1 + x) ^ 2)) +
            m ^ 2 * (C * Real.exp (-(c * x)) * C ^ 4) * (1 + x) ^ 2 := by linarith
        _ = _ := by ring
    refine (integral_mono_ae (iw.sub iψ) iR key).trans ?_
    rw [integral_add (P.VFF_int.const_mul _) (iJ.const_mul _), integral_const_mul, integral_const_mul]
    gcongr
  -- (4)
  have t4 : nk2 k (fkH P hk hm) ≤ m ^ 2 * (P.I2 + C ^ 2 * k) := by
    unfold nk2
    have a1 : ‖H1.toL2 (fkH P hk hm)‖ ^ 2 ≤ m ^ 2 * C ^ 2 * (1 / (2 * k)) := by
      rw [H1.norm_toL2_sq, ← e2, ← integral_const_mul]
      refine setIntegral_mono_on (H1.f_memLp _).norm.integrable_sq (i2.const_mul _) measurableSet_Ioi fun x hx => ?_
      unfold fkH; rw [H1.ofR_f (le_of_lt hx), Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (m * C * Real.exp (-(k * x))) ^ 2 := by gcongr; exact ek_bd P hk hm (le_of_lt hx)
        _ = _ := by ring
    have a2 : ‖H1.d (fkH P hk hm)‖ ^ 2 ≤ m ^ 2 * P.I2 + m ^ 2 * (k ^ 2 * C ^ 2) * (1 / (2 * k)) := by
      have ei : Integrable (fun x => (m * (P.F1 x - k * P.F x) * Real.exp (-(k * x))) ^ 2) μp := by
        refine ((L2.memLp (H1.d (fkH P hk hm))).norm.integrable_sq).congr ?_
        filter_upwards [fkH_d P hk hm] with x hx
        rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [norm_sq_of_ae (fkH_d P hk hm), ← e2]
      unfold Prof.I2
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (P.F1_sq_int.const_mul _) (i2.const_mul _)]
      refine setIntegral_mono_on ei ((P.F1_sq_int.const_mul _).add (i2.const_mul _)) measurableSet_Ioi fun x hx => ?_
      have hx := le_of_lt (mem_Ioi.1 hx)
      have f1 := hP.F1_pos x hx; have f2 := P.F_nonneg hx; have f3 := P.F_le x hx
      set e := Real.exp (-(k * x)) with he
      have he0 : 0 < e := Real.exp_pos _
      have he2 : e ^ 2 ≤ 1 := pow_le_one₀ he0.le (hE1 x hx)
      have g1 : (P.F1 x - k * P.F x) ^ 2 ≤ P.F1 x ^ 2 + k ^ 2 * C ^ 2 := by
        have : k ^ 2 * P.F x ^ 2 ≤ k ^ 2 * C ^ 2 := by gcongr
        have : 0 ≤ P.F1 x * (k * P.F x) := by positivity
        nlinarith
      calc (m * (P.F1 x - k * P.F x) * e) ^ 2 = m ^ 2 * e ^ 2 * (P.F1 x - k * P.F x) ^ 2 := by ring
        _ ≤ m ^ 2 * e ^ 2 * (P.F1 x ^ 2 + k ^ 2 * C ^ 2) := by gcongr
        _ = m ^ 2 * (e ^ 2 * P.F1 x ^ 2) + m ^ 2 * (k ^ 2 * C ^ 2) * e ^ 2 := by ring
        _ ≤ m ^ 2 * (1 * P.F1 x ^ 2) + m ^ 2 * (k ^ 2 * C ^ 2) * e ^ 2 := by gcongr
        _ = _ := by ring
    calc _ ≤ m ^ 2 * P.I2 + m ^ 2 * (k ^ 2 * C ^ 2) * (1 / (2 * k)) + k ^ 2 * (m ^ 2 * C ^ 2 * (1 / (2 * k))) := by gcongr
      _ = _ := by field_simp; ring
  have hx : HH.x (Ulw P hk hm) = fkH P hk hm := rfl
  have hp : HH.p1 (Ulw P hk hm) = ekH hk := rfl
  have e5 : s ^ 2 / k ^ 2 = 1 / m := by rw [hmd]; field_simp
  unfold EE
  rw [hx, hp, Qr_int, t1, e5]
  have q1 : s / η * wq P.r (wL P (Ulw P hk hm)) ≤ s / η * (P.B / P.b) := by gcongr
  have q2 : 1 / m * nk2 k (fkH P hk hm) ≤ m * (P.I2 + C ^ 2 * k) := by
    calc _ ≤ 1 / m * (m ^ 2 * (P.I2 + C ^ 2 * k)) := by gcongr
      _ = _ := by field_simp
  have q3 : m * (C ^ 2 * k) + (4 * C ^ 3 * k + C ^ 5 * m) * m * J ≤ K * m * (k + m) := by
    have z1 : 0 ≤ C ^ 2 * m * m := by positivity
    have z2 : 0 ≤ 4 * C ^ 3 * J * m * m := by positivity
    have z3 : 0 ≤ C ^ 5 * J * m * k := by positivity
    rw [hK]; linarith
  linarith

end

end Tearing
