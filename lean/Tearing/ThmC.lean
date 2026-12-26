import Tearing.EvMeas
import Tearing.EvMode

/-! # Theorem C (diffusing background), for the classes (H) and of Proposition 11.2 -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

/-- the physical norm `(∫ |ψ'|² + k²|ψ|² + |φ'|² + k²|φ|²)^{1/2}` -/
def phN (k : ℝ) (U : H1 × H10) : ℝ := √(ph2 k U.1 U.2)

theorem ipk_le' (k : ℝ) (u v : H1) : ‖ipk k u v‖ ≤ nk k u * nk k v := ipk_le k u v

theorem ph2_nonneg (k : ℝ) (y : H1) (z : H10) : 0 ≤ ph2 k y z := add_nonneg (nk2_nonneg _ _) (nk2_nonneg _ _)

theorem ph2_smul (k : ℝ) (a : ℂ) (y : H1) (z : H10) : ph2 k (a • y) (a • z) = ‖a‖ ^ 2 * ph2 k y z := by
  unfold ph2 nk2; simp only [map_smul, Submodule.coe_smul, norm_smul]; ring

/-- perturbation of the physical energy -/
theorem ph2_pert (k : ℝ) (y y' : H1) (z z' : H10) : |ph2 k (y + y') (z + z') - ph2 k y z| ≤ 2 * √(ph2 k y z) * √(ph2 k y' z') + ph2 k y' z' := by
  have e1 : ∀ u v : H1, nk2 k (u + v) = nk2 k u + 2 * (ipk k v u).re + nk2 k v := fun u v => by
    have h : ipk k (u + v) (u + v) = ipk k u u + (ipk k v u + conj (ipk k v u)) + ipk k v v := by
      rw [ipk_conj]; simp only [ipk, map_add, inner_add_left, inner_add_right]; ring
    rw [ipk_self, ipk_self, ipk_self, Complex.add_conj] at h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re] at this; linarith
  have h1 := (Complex.abs_re_le_norm _).trans (ipk_le' k y' y)
  have h2 := (Complex.abs_re_le_norm _).trans (ipk_le' k (z':H1) (z:H1))
  have hs1 := nk_sq k y; have hs2 := nk_sq k y'; have hs3 := nk_sq k (z:H1); have hs4 := nk_sq k (z':H1)
  have a1 := nk_nonneg k y; have a2 := nk_nonneg k y'; have a3 := nk_nonneg k (z:H1); have a4 := nk_nonneg k (z':H1)
  have h3 : nk k y' * nk k y + nk k (z':H1) * nk k (z:H1) ≤ √(ph2 k y z) * √(ph2 k y' z') := by
    rw [← Real.sqrt_mul (ph2_nonneg _ _ _)]
    refine Real.le_sqrt_of_sq_le ?_
    unfold ph2; rw [← hs1, ← hs2, ← hs3, ← hs4]
    nlinarith [sq_nonneg (nk k y * nk k (z':H1) - nk k (z:H1) * nk k y')]
  have e2 : ph2 k (y + y') (z + z') - ph2 k y z = 2 * ((ipk k y' y).re + (ipk k (z':H1) (z:H1)).re) + ph2 k y' z' := by
    unfold ph2; rw [Submodule.coe_add, e1, e1]; ring
  have h5 := ph2_nonneg k y' z'
  rw [e2]
  have h6 := abs_le.1 h1; have h7 := abs_le.1 h2
  rw [abs_le]; constructor <;> nlinarith

/-- `|log √(1+δ)| ≤ |δ|` for `|δ| ≤ 1/2` -/
theorem log_near {x δ : ℝ} (hδ : δ ≤ 1 / 2) (h : |x - 1| ≤ δ) : 0 < x ∧ |Real.log x| ≤ 2 * δ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hx : 1 / 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  refine ⟨hx0, abs_le.2 ⟨?_, ?_⟩⟩
  · have := Real.one_sub_inv_le_log_of_pos hx0
    have h3 : 1 - x⁻¹ = (x - 1) / x := by field_simp
    rw [h3] at this
    have h4 : -(2 * δ) ≤ (x - 1) / x := by
      rw [le_div_iff₀ hx0]; nlinarith
    linarith
  · have := Real.log_le_sub_one_of_pos hx0; linarith

/-- the limit used for the length of the time window -/
theorem window_small (A : ℝ) {c : ℝ} (hc : 0 < c) : ∃ e0 > 0, e0 < 1 ∧ ∀ e, 0 < e → e ≤ e0 → √e * (1 + |Real.log e|) * Real.exp (A * √|Real.log e|) ≤ c := by
  -- with `L = |log e|`: `e^{-L/2}(1+L)e^{A√L} ≤ C_A e^{-L/4}`
  have t1 : Tendsto (fun L : ℝ => (1 + L) * Real.exp (2 * A ^ 2 - 1 / 4 * L)) atTop (𝓝 0) := by
    have t2 : Tendsto (fun L : ℝ => L ^ 1 * Real.exp (-(1 / 4) * L)) atTop (𝓝 0) := by
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 4) (by norm_num)
      simpa using this
    have t3 : Tendsto (fun L : ℝ => Real.exp (-(1 / 4) * L)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have t4 := (t3.add t2).const_mul (Real.exp (2 * A ^ 2))
    rw [add_zero, mul_zero] at t4
    refine t4.congr fun L => ?_
    rw [show 2 * A ^ 2 - 1 / 4 * L = 2 * A ^ 2 + -(1 / 4) * L by ring, Real.exp_add]; ring
  obtain ⟨L0, hL0⟩ := (t1.eventually_le_const hc).exists_forall_of_atTop
  refine ⟨Real.exp (-(max L0 1)), Real.exp_pos _, lt_of_lt_of_eq (Real.exp_lt_exp.2 (by have := le_max_right L0 1; linarith)) Real.exp_zero, fun e he he0 => ?_⟩
  have hl : Real.log e ≤ -(max L0 1) := by rw [← Real.log_exp (-(max L0 1))]; exact Real.log_le_log he he0
  have hlm : 1 ≤ max L0 1 := le_max_right _ _
  set L := |Real.log e| with hL
  have hLe : L = -Real.log e := abs_of_nonpos (by linarith)
  have hLL : L0 ≤ L := by rw [hLe]; linarith [le_max_left L0 1]
  have hLp : 0 ≤ L := abs_nonneg _
  have h1 := hL0 L hLL
  refine le_trans ?_ h1
  have h2 : √e = Real.exp (-(1 / 2) * L) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos he, hLe]; congr 1; ring
  rw [h2, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
  have hsL := Real.sq_sqrt hLp
  nlinarith [sq_nonneg (2 * A - √L), sq_nonneg (A)]

namespace HypN
variable {F : ℝ → ℝ} {B : ℝ} (h : HypN F B)
include h

/-- growth rates of the frozen operators at `k = κ_* ε`, `η = ε⁴`, uniformly for small `σ` -/
theorem frozen {ε : ℝ} (hε : 0 < ε) : ∃ e0 > 0, ∃ s1 > 0, ∀ e, 0 < e → e ≤ e0 → ∀ σ, 0 ≤ σ → σ ≤ s1 →
    |growth (Gc (heat σ F) (Vof (heat σ F)) (kapS (deriv F 0) B * e) (e ^ 4)) - cS (deriv F 0) B * e ^ 2| ≤ ε * e ^ 2 := by
  obtain ⟨c, C, s0, hc, hC, hs0, hs01, hP⟩ := h.heat_prof
  have hb := h.b_pos
  set b := deriv F 0 with hbd
  set κ := kapS b B with hκd
  have hκ : 0 < κ := kapS_pos hb h.B_pos
  -- continuity in `b`
  have cont : ContinuousAt (fun b' => Gam b' B κ) b := by
    unfold Gam
    have h1 : ContinuousAt (fun b' : ℝ => B ^ 2 * b' ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ)) b := (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hb.ne'))).mul continuousAt_const
    have hp : 0 < B ^ 2 * b ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ) := by have := h.B_pos; positivity
    have h2 : ContinuousAt lam (B ^ 2 * b ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ)) := lam_cont.continuousAt (Ici_mem_nhds hp)
    have h3 : ContinuousAt (fun b' : ℝ => (b' * κ) ^ (2/3:ℝ)) b := (by fun_prop : ContinuousAt (fun b' : ℝ => b' * κ) b).rpow_const (Or.inl (by positivity))
    exact h3.mul (ContinuousAt.comp (f := fun b' : ℝ => B ^ 2 * b' ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ)) h2 h1)
  obtain ⟨r, hr, hG⟩ := Metric.continuousAt_iff.1 cont (ε / 2) (half_pos hε)
  have hGk : Gam b B κ = cS b B := Gam_kapS hb h.B_pos
  set M := (2 * b * κ) ^ (2/3:ℝ) with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨d0, hd0, hD⟩ := Da_const hc hC (C1 := κ ^ 4) (by positivity) (ε := ε / (2 * M)) (by positivity)
  set r' := min r b with hr'
  have hr'0 : 0 < r' := lt_min hr hb
  have hC0 : 0 < C := by linarith
  refine ⟨min 1 (d0 * κ), lt_min one_pos (by positivity), min s0 (r' / (2 * C)), lt_min hs0 (by positivity), fun e he he0 σ hσ hσ1 => ?_⟩
  obtain ⟨P, p1, p2, p3, p4, p5, -, -⟩ := hP σ hσ (hσ1.trans (min_le_left _ _))
  have hbσ : |P.b - b| < r' := by
    refine p5.trans_lt ?_
    calc C * σ ≤ C * (r' / (2 * C)) := by gcongr; exact hσ1.trans (min_le_right _ _)
      _ = r' / 2 := by field_simp
      _ < r' := by linarith
  have hbσ1 : P.b ≤ 2 * b := by have := (abs_lt.1 hbσ).2; have := min_le_right r b; linarith
  have hk : 0 < κ * e := by positivity
  have hη : 0 < e ^ 4 := by positivity
  have he1 : e ≤ 1 := he0.trans (min_le_left _ _)
  have h1 := hD P (κ * e) (e ^ 4) hk hη (le_of_eq (by ring)) (by
    calc e ^ 4 = e ^ 2 * e * e := by ring
      _ ≤ 1 * (d0 * κ) * e := by gcongr; exacts [pow_le_one₀ he.le he1, he0.trans (min_le_right _ _)]
      _ = _ := by ring)
  have e1 : muD P (κ * e) (e ^ 4) = B ^ 2 * P.b ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ) := by unfold muD; rw [p4]; exact scale_mu P.b_pos hκ he
  have e2 : lam (B ^ 2 * P.b ^ (-(5/3):ℝ) * κ ^ (4/3:ℝ)) * ((P.b * κ) ^ (2/3:ℝ) * e ^ 2) = Gam P.b B κ * e ^ 2 := by unfold Gam; ring
  rw [scale_g P.b_pos hκ he, e1, e2, p1, p3] at h1
  have h2 : ε / (2 * M) * ((P.b * κ) ^ (2/3:ℝ) * e ^ 2) ≤ ε / 2 * e ^ 2 := by
    have : (P.b * κ) ^ (2/3:ℝ) ≤ M := by rw [hM]; have := P.b_pos; gcongr
    calc _ ≤ ε / (2 * M) * (M * e ^ 2) := by gcongr
      _ = _ := by field_simp
  have h3 := hG (show dist P.b b < r by rw [Real.dist_eq]; exact hbσ.trans_le (min_le_left _ _))
  rw [Real.dist_eq, hGk] at h3
  have h4 : |Gam P.b B κ * e ^ 2 - cS b B * e ^ 2| ≤ ε / 2 * e ^ 2 := by
    rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < e ^ 2)]; gcongr
  have := abs_sub_le (growth (Gc (heat σ F) (Vof (heat σ F)) (κ * e) (e ^ 4))) (Gam P.b B κ * e ^ 2) (cS b B * e ^ 2)
  linarith

set_option maxHeartbeats 1000000 in
/-- **Theorem C.** `k = κ_* η^{1/4}`, `T_η = η^{-1/2} |log η^{1/4}|^{1/2}`, `g(t)` the growth rate of the operator frozen at
`F_{ηt} = e^{ηt∂²}F`. Then `g = (c_*+o(1)) η^{1/2}` uniformly on `[0,T_η]`, and the linearized equations about `F_{ηt}` have a nonzero
classical solution `U` with `log (‖U(t)‖/‖U(0)‖) = ∫₀ᵗ g + o(η^{1/2} t)` uniformly on `[0,T_η]`. -/
theorem ThmC {ε : ℝ} (hε : 0 < ε) : ∃ η0 > 0, ∀ η, 0 < η → η ≤ η0 →
    let k := kapS (deriv F 0) B * η ^ (1/4:ℝ)
    let T := η ^ (-(1/2):ℝ) * |Real.log (η ^ (1/4:ℝ))| ^ (1/2:ℝ)
    let g := fun t => growth (Gc (heat (η * t) F) (Vof (heat (η * t) F)) k η)
    (∀ t ∈ Icc 0 T, |g t - cS (deriv F 0) B * η ^ (1/2:ℝ)| ≤ ε * η ^ (1/2:ℝ)) ∧ IntervalIntegrable g volume 0 T ∧
    ∃ U W : ℝ → H1 × H10, ContinuousOn W (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (U t, W t) ∈ GcG (heat (η * t) F) (Vof (heat (η * t) F)) k η ∧ HasDerivWithinAt U (W t) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, 0 < phN k (U t) ∧ |Real.log (phN k (U t) / phN k (U 0)) - ∫ s in (0:ℝ)..t, g s| ≤ ε * η ^ (1/2:ℝ) * t := by
  have hb := h.b_pos
  set b := deriv F 0 with hbd
  set κ := kapS b B with hκd
  have hκ : 0 < κ := kapS_pos hb h.B_pos
  obtain ⟨c', C', s0, hc', hC', hs0, hs01, hP⟩ := h.heat_prof
  set M := (b * κ) ^ (2/3:ℝ) with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨K, s2, d0, hK, hs2, hd0, hmode⟩ := h.mode_ex (C1 := κ ^ 4) (C2 := (κ ^ 4)⁻¹) (ε := ε / (8 * M)) (by positivity) (by positivity) (by positivity)
  obtain ⟨e1, he1, s1, hs1, hfr⟩ := h.frozen (show 0 < ε / 8 by linarith)
  set A := K * κ ^ 2 / 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set q := √(K * κ ^ 7) with hq
  have hq0 : 0 < q := by positivity
  set cw := min (min s0 (min s1 s2)) (min (1 / (√κ * κ ^ 2)) (min (1 / (6 * q)) (ε / (6 * q)))) with hcw
  have hcw0 : 0 < cw := lt_min (lt_min hs0 (lt_min hs1 hs2)) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨e2, he2, he21, hw⟩ := window_small A hcw0
  set em := min (min e1 e2) (min (1 / κ) (d0 * κ)) with hem
  have hem0 : 0 < em := lt_min (lt_min he1 he2) (lt_min (by positivity) (by positivity))
  refine ⟨em ^ 4, by positivity, fun η hη hη0 => ?_⟩
  -- the small parameter
  obtain ⟨e, he, heη⟩ : ∃ e, 0 < e ∧ η = e ^ 4 := ⟨η ^ (1/4:ℝ), by positivity, by rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num⟩
  have r1 : η ^ (1/4:ℝ) = e := by rw [heη, ← Real.rpow_natCast, ← Real.rpow_mul he.le]; norm_num
  have r2 : η ^ (1/2:ℝ) = e ^ 2 := by rw [heη, ← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_natCast]; norm_num
  have r3 : η ^ (-(1/2):ℝ) = (e ^ 2)⁻¹ := by rw [Real.rpow_neg hη.le, r2]
  intro k T g
  have hkd : k = κ * e := by simp only [k, r1]
  have hTd : T = (e ^ 2)⁻¹ * √|Real.log e| := by simp only [T, r1, r3]; rw [Real.sqrt_eq_rpow]
  rw [r2]
  have hem1 : e ≤ em := by
    rw [heη] at hη0; exact (pow_le_pow_iff_left₀ he.le hem0.le (by norm_num)).1 hη0
  have q1 : e ≤ e1 := hem1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have q2 : e ≤ e2 := hem1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have q3 : e ≤ 1 / κ := hem1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have q4 : e ≤ d0 * κ := hem1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have q5 : e < 1 := q2.trans_lt he21
  set L := |Real.log e| with hL
  have hL0 : 0 ≤ L := abs_nonneg _
  have hw := hw e he q2
  have hsL : 0 ≤ √L := Real.sqrt_nonneg _
  have hsL2 : √L ^ 2 = L := Real.sq_sqrt hL0
  have hsL1 : √L ≤ 1 + L := by nlinarith [sq_nonneg (√L - 1)]
  have hse : 0 < √e := Real.sqrt_pos.2 he
  have hse2 : √e ^ 2 = e := Real.sq_sqrt he.le
  have hse1 : √e ≤ 1 := Real.sqrt_le_one.2 q5.le
  have hexp1 : 1 ≤ Real.exp (A * √L) := Real.one_le_exp (by positivity)
  have w1 : √e * √L ≤ cw := by
    refine le_trans ?_ hw
    calc √e * √L ≤ √e * (1 + L) * 1 := by rw [mul_one]; gcongr
      _ ≤ _ := by gcongr
  have hk : 0 < k := by rw [hkd]; positivity
  have hT : 0 ≤ T := by rw [hTd]; positivity
  have hT2 : e ^ 2 * T = √L := by rw [hTd]; field_simp
  have hηT : η * T ≤ cw := by
    calc η * T = e ^ 2 * √L := by rw [heη, ← hT2]; ring
      _ ≤ √e * √L := by
        gcongr
        calc e ^ 2 = √e * (√e ^ 3) := by nth_rw 1 [← hse2]; ring
          _ ≤ √e * 1 := by gcongr; exact pow_le_one₀ hse.le hse1
          _ = _ := mul_one _
      _ ≤ _ := w1
  have cw1 : cw ≤ s0 := (min_le_left _ _).trans (min_le_left _ _)
  have cw2 : cw ≤ s1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have cw3 : cw ≤ s2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have cw4 : cw ≤ 1 / (√κ * κ ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have cw5 : cw ≤ 1 / (6 * q) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have cw6 : cw ≤ ε / (6 * q) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hst : ∀ t ∈ Icc 0 T, 0 ≤ η * t ∧ η * t ≤ cw := fun t ht => ⟨mul_nonneg hη.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hη.le).trans hηT⟩
  -- frozen growth rates
  have hg : ∀ t ∈ Icc 0 T, |g t - cS b B * e ^ 2| ≤ ε / 8 * e ^ 2 := fun t ht => by
    have := hfr e he q1 (η * t) (hst t ht).1 ((hst t ht).2.trans cw2)
    simp only [g]; rw [hkd]; nth_rw 3 [heη]; exact this
  have hgi : IntervalIntegrable g volume 0 T := h.growth_int (fun σ h1 h2 => by
    obtain ⟨P, p1, p2, p3, -⟩ := hP σ h1 h2; exact ⟨P, p1, p2, p3⟩) hk hη hT (hηT.trans cw1)
  refine ⟨fun t ht => (hg t ht).trans (by gcongr; linarith), hgi, ?_⟩
  -- the solution
  obtain ⟨γ, y, w, z, g0, g1, m3, m4, m5, m6, m7, m8, m9⟩ := hmode k η T hk (by rw [hkd]; calc κ * e ≤ κ * (1 / κ) := by gcongr
                                                                                       _ = 1 := by field_simp) hη (le_of_eq (by rw [hkd, heη]; ring))
    (le_of_eq (by rw [hkd, heη]; field_simp)) (by
      rw [hkd, heη]
      calc e ^ 4 = e ^ 2 * e * e := by ring
        _ ≤ 1 * (d0 * κ) * e := by gcongr; exact pow_le_one₀ he.le q5.le
        _ = _ := by ring) hT (hηT.trans cw3) (by
      rw [hkd, Real.sqrt_mul hκ.le]
      calc √κ * √e * (κ * e) ^ 2 * T = √κ * κ ^ 2 * (√e * (e ^ 2 * T)) := by ring
        _ ≤ √κ * κ ^ 2 * (1 / (√κ * κ ^ 2)) := by rw [hT2]; gcongr; exact w1.trans cw4
        _ = 1 := by field_simp)
  have hγ : |γ - cS b B * e ^ 2| ≤ ε / 4 * e ^ 2 := by
    have a1 : (k * b) ^ (2/3:ℝ) * η ^ (1/3:ℝ) = M * e ^ 2 := by rw [hkd, heη]; exact scale_g hb hκ he
    rw [a1] at g1
    have a2 := hg 0 ⟨le_rfl, hT⟩
    have a3 : g 0 = growth (Gc F (Vof F) k η) := by
      simp only [g, mul_zero]; rw [show heat 0 F = F from funext fun x => heat_np le_rfl F x]
    rw [a3] at a2
    have a4 : ε / (8 * M) * (M * e ^ 2) = ε / 8 * e ^ 2 := by field_simp
    rw [a4] at g1
    have := abs_sub_le γ (growth (Gc F (Vof F) k η)) (cS b B * e ^ 2)
    linarith
  refine ⟨fun t => (y t, z t), fun t => (-((η:ℂ) • w t) + AO k (heat (η * t) F) (heat (η * t) (deriv F)) (z t), BO k (heat (η * t) F) (heat (η * t) (deriv F)) (y t)),
    m7.mono fun t ht => ht.1, fun t ht => ⟨?_, ((m5 t ht.1).prodMk (m6 t ht.1)).mono fun s hs => hs.1⟩, fun t ht => ?_⟩
  · obtain ⟨P, p1, p2, p3, -⟩ := hP (η * t) (hst t ht).1 ((hst t ht).2.trans cw1)
    have := GcG_mem P (η := η) hk (w t) (z t)
    rw [p3, p2, p1, ← m3 t ht.1] at this; exact this
  · have t0 := ht.1
    have m9 := m9 t ht
    set E := Real.exp (γ * t) with hE
    have hE0 : 0 < E := Real.exp_pos _
    set p0 := ph2 k (y 0) (z 0) with hp0
    set R := √(K * k ^ 7 * t ^ 3 * Real.exp (K * k ^ 2 * t)) with hR
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have hR2 : R ^ 2 = K * k ^ 7 * t ^ 3 * Real.exp (K * k ^ 2 * t) := Real.sq_sqrt (by positivity)
    rw [← hR2] at m9
    -- size of `R`
    have het : e ^ 2 * t ≤ √L := by rw [← hT2]; have := ht.2; gcongr
    have hEE : Real.exp (K * k ^ 2 * t) ≤ Real.exp (A * √L) ^ 2 := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
      calc K * k ^ 2 * t = K * κ ^ 2 * (e ^ 2 * t) := by rw [hkd]; ring
        _ ≤ K * κ ^ 2 * √L := by gcongr
        _ = _ := by rw [hA]; push_cast; ring
    have hq2 : q ^ 2 = K * κ ^ 7 := Real.sq_sqrt (by positivity)
    have Rgen : ∀ x, 0 ≤ x → (e ^ 2 * t) ^ 3 ≤ x ^ 2 * (1 + L) ^ 2 → R ≤ q * x * cw := fun x hx hxx => by
      have : R ≤ q * x * (√e * (1 + L) * Real.exp (A * √L)) := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        calc R ^ 2 = K * κ ^ 7 * e * (e ^ 2 * t) ^ 3 * Real.exp (K * k ^ 2 * t) := by rw [hR2, hkd]; ring
          _ ≤ K * κ ^ 7 * e * (x ^ 2 * (1 + L) ^ 2) * Real.exp (A * √L) ^ 2 := by gcongr
          _ = _ := by rw [mul_pow, mul_pow, mul_pow, mul_pow, hq2, hse2]; ring
      exact this.trans (by gcongr)
    have R1 : R ≤ 1 / 6 := by
      have := Rgen 1 zero_le_one (by
        calc (e ^ 2 * t) ^ 3 ≤ √L ^ 3 := by gcongr
          _ = √L * L := by rw [pow_succ, hsL2]; ring
          _ ≤ (1 + L) * (1 + L) := by gcongr; linarith
          _ = _ := by ring)
      calc R ≤ q * 1 * (1 / (6 * q)) := this.trans (by gcongr)
        _ = _ := by field_simp
    have R2 : R ≤ ε / 6 * (e ^ 2 * t) := by
      have := Rgen (e ^ 2 * t) (by positivity) (by
        calc (e ^ 2 * t) ^ 3 = (e ^ 2 * t) ^ 2 * (e ^ 2 * t) := by ring
          _ ≤ (e ^ 2 * t) ^ 2 * (1 + L) ^ 2 := by gcongr; nlinarith)
      calc R ≤ q * (e ^ 2 * t) * (ε / (6 * q)) := this.trans (by gcongr)
        _ = _ := by field_simp
    -- the ratio
    have hyz : ph2 k (y t) (z t) = ph2 k ((E:ℂ) • y 0 + (y t - (E:ℂ) • y 0)) ((E:ℂ) • z 0 + (z t - (E:ℂ) • z 0)) := by rw [add_sub_cancel, add_sub_cancel]
    have pp := ph2_pert k ((E:ℂ) • y 0) (y t - (E:ℂ) • y 0) ((E:ℂ) • z 0) (z t - (E:ℂ) • z 0)
    rw [← hyz, ph2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← hp0] at pp
    have hD : 0 < E ^ 2 * p0 := by positivity
    have hs9 : √(ph2 k (y t - (E:ℂ) • y 0) (z t - (E:ℂ) • z 0)) ≤ R * √(E ^ 2 * p0) := by
      rw [← Real.sqrt_sq hR0, ← Real.sqrt_mul (sq_nonneg _)]; exact Real.sqrt_le_sqrt (m9.trans (le_of_eq (by ring)))
    have hsD := Real.sq_sqrt hD.le
    set x := ph2 k (y t) (z t) / (E ^ 2 * p0) with hx
    have hx1 : |x - 1| ≤ 3 * R := by
      rw [hx, div_sub_one hD.ne', abs_div, abs_of_pos hD, div_le_iff₀ hD]
      refine pp.trans ?_
      calc _ ≤ 2 * √(E ^ 2 * p0) * (R * √(E ^ 2 * p0)) + R ^ 2 * E ^ 2 * p0 := by gcongr
        _ = 2 * R * (√(E ^ 2 * p0) ^ 2) + R * R * (E ^ 2 * p0) := by ring
        _ ≤ 2 * R * (E ^ 2 * p0) + 1 * R * (E ^ 2 * p0) := by rw [hsD]; gcongr; linarith
        _ = _ := by ring
    obtain ⟨hx0, hlx⟩ := log_near (by linarith) hx1
    have hph : ph2 k (y t) (z t) = x * (E ^ 2 * p0) := by rw [hx]; field_simp
    have hpt : 0 < ph2 k (y t) (z t) := by rw [hph]; positivity
    refine ⟨Real.sqrt_pos.2 hpt, ?_⟩
    have hlog : Real.log (phN k (y t, z t) / phN k (y 0, z 0)) = γ * t + Real.log x / 2 := by
      have a1 : phN k (y t, z t) / phN k (y 0, z 0) = √(x * E ^ 2) := by
        unfold phN; simp only; rw [← Real.sqrt_div hpt.le, hph, ← hp0]; congr 1; field_simp
      rw [a1, Real.log_sqrt (by positivity), Real.log_mul hx0.ne' (by positivity), Real.log_pow, hE, Real.log_exp]; push_cast; ring
    rw [hlog]
    have hint : |γ * t - ∫ s in (0:ℝ)..t, g s| ≤ 3 * ε / 8 * e ^ 2 * t := by
      have a1 : IntervalIntegrable g volume 0 t := hgi.mono_set (by rw [uIcc_of_le t0, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
      have a2 : γ * t - ∫ s in (0:ℝ)..t, g s = ∫ s in (0:ℝ)..t, (γ - g s) := by
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) a1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      rw [a2]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := fun s => γ - g s) (C := 3 * ε / 8 * e ^ 2) fun s hs => by
        rw [uIoc_of_le t0] at hs
        have b1 := hg s ⟨hs.1.le, hs.2.trans ht.2⟩
        have := abs_sub_le γ (cS b B * e ^ 2) (g s)
        rw [abs_sub_comm (cS b B * e ^ 2)] at this
        rw [Real.norm_eq_abs]; linarith
      rwa [sub_zero, abs_of_nonneg t0] at this
    have hl2 : |Real.log x / 2| ≤ ε / 2 * e ^ 2 * t := by
      rw [abs_div, abs_two]; linarith
    calc _ = |(γ * t - ∫ s in (0:ℝ)..t, g s) + Real.log x / 2| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 3 * ε / 8 * e ^ 2 * t + ε / 2 * e ^ 2 * t := add_le_add hint hl2
      _ ≤ _ := by have : 0 ≤ ε * e ^ 2 * t := by positivity
                  linarith

end HypN

end

end Tearing
