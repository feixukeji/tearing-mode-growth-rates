import Tearing.VA6

/-! # Energy in the varying-flux regime: trial value and coercivity -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- the energy `E(U) = Q(ψ) + ∫ m|w|² + κ‖ξ‖²` -/
def EV (P : Prof c C) (k : ℝ) (m : ℝ → ℝ) (κ : ℝ) (U : HH) : ℝ :=
  Qr P k (HH.p1 U) + wq m (wL P U) + κ * nk2 k (HH.x U)

theorem EV_eq (P : Prof c C) (k : ℝ) {m : ℝ → ℝ} (hm : BddM m) (κ : ℝ) (U : HH) :
    ⟪U, Em P k m κ U⟫ = (EV P k m κ U : ℂ) := Em_self P k hm κ U

theorem quad_bd {q a b K : ℝ} (hq : 0 ≤ q) (hK : 0 ≤ K) (ha : 0 ≤ a) (h : q ^ 2 ≤ K * (a * q + a ^ 2)) : q ≤ (K + 1) * a := by
  by_contra hc
  push Not at hc
  have h1 : 0 < q := lt_of_le_of_lt (by positivity) hc
  have h3 : a ≤ q := by nlinarith
  have h4 : K * (a * q + a ^ 2) ≤ K * a * q + K * a * a := by nlinarith
  nlinarith [mul_pos h1 h1, mul_nonneg hK ha]

theorem Em_sum_ge (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : √(a + b + c) ≤ √a + √b + √c := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt ha; have h2 := Real.sq_sqrt hb; have h3 := Real.sq_sqrt hc
  have := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  have := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg c)
  have := mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)
  nlinarith

theorem UA_wq (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 M0 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hM0 : 0 ≤ M0) : ∃ K, 0 ≤ K ∧
    ∀ (P : Prof c C) (d1 k δ l σ κ : ℝ) (m : ℝ → ℝ) (h : TP P Ko Ki l0 l1 k δ l), VP P l0 l1 M0 d1 k δ l σ κ m →
      wq m (wL P (UA h)) ≤ K * δ := by
  obtain ⟨J0, hJ0, w0⟩ := wintδ (p := 0) (n := 1) (by norm_num) (by norm_num)
  obtain ⟨J1, hJ1, w1⟩ := wintδ (p := 3/4) (n := 1) (by norm_num) (by norm_num)
  have hl1 : 0 < l1 := hl0.trans_le hl01
  have hKi0 : 0 < Ki := by linarith
  set Aw := Ki ^ 2 * ((l1 + M0) * J0 + M0 * l1 * J1) with hAw
  refine ⟨Aw, by positivity, fun P d1 k δ l σ κ m h hv => ?_⟩
  have hδ := h.hδ; have hδ1 := h.hδ1; have hl := h.l_pos; have hb := P.b_pos; have hbc := P.b_ge; have hbC := P.b_le
  have hk := h.hk; have hk1 := h.hk1
  have hσ0 : 0 < σ := by rw [hv.hσ]; positivity
  have hκ0 : 0 < κ := by rw [hv.hκ]; positivity
  -- dissipation
  have hwq : wq m (wL P (UA h)) ≤ Aw * δ := by
    obtain ⟨i0, e0⟩ := w0 δ hδ
    obtain ⟨i1, e1⟩ := w1 δ hδ
    obtain ⟨i3, e3⟩ := I3 i0 i1 i0 (δ ^ 2 * Ki ^ 2 * M0) σ (δ ^ 2 * Ki ^ 2 * σ)
    unfold wq
    refine (integral_mono_ae (wq_int hv.hm _) i3 ?_).trans ?_
    · filter_upwards [wUA h, ae_μp_pos] with x a hx
      have hx : 0 < x := hx
      rw [a, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hX : 0 ≤ x / δ := by positivity
      have b1 := h.hI.w_le _ hX
      have b2 : wi l (x / δ) ^ 2 ≤ Ki ^ 2 / (1 + (x / δ) ^ 2) ^ 1 := by
        have q1 : |wi l (x / δ)| ≤ Ki / (1 + (x / δ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          refine le_trans ?_ b1
          rw [mul_comm]; gcongr; nlinarith [sq_nonneg (x / δ)]
        have q2 : Ki / (1 + (x / δ) ^ 2) ≤ Ki := div_le_self hKi0.le (by nlinarith [sq_nonneg (x / δ)])
        rw [← sq_abs, pow_one]
        calc _ = |wi l (x / δ)| * |wi l (x / δ)| := by ring
          _ ≤ Ki * (Ki / (1 + (x / δ) ^ 2)) := by gcongr; exact q1.trans q2
          _ = _ := by ring
      have b3 : m x ≤ σ + M0 * (1 + σ * x ^ (3/4:ℝ)) := by have := (abs_le.1 (hv.hms x hx)).2; linarith
      have b4 : Ec x ^ 2 ≤ 1 := pow_le_one₀ (Ec_nonneg hx.le) (Ec_le_one hx.le)
      have b5 := hv.hm0 x hx
      calc m x * (δ * Ec x * wi l (x / δ)) ^ 2 = m x * (δ ^ 2 * Ec x ^ 2 * wi l (x / δ) ^ 2) := by ring
        _ ≤ (σ + M0 * (1 + σ * x ^ (3/4:ℝ))) * (δ ^ 2 * 1 * (Ki ^ 2 / (1 + (x / δ) ^ 2) ^ 1)) := by gcongr
        _ = _ := by rw [Real.rpow_zero]; ring
    · rw [e3]
      have p1 : σ * δ ^ ((3/4:ℝ) + 1) ≤ l1 * δ ^ (-1:ℝ) := by
        have : σ * δ ^ ((3/4:ℝ) + 1) = l * δ ^ (-(1/4):ℝ) := by
          rw [hv.hσ, ← Real.rpow_two, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hδ]; norm_num
        rw [this]
        exact mul_le_mul h.hl1 (dpow hδ hδ1 (by norm_num)) (by positivity) hl1.le
      have p0 : δ ^ ((0:ℝ) + 1) = δ := by rw [zero_add, Real.rpow_one]
      rw [p0] at e0
      have p2 : δ ^ 2 * δ ^ (-1:ℝ) = δ := by rw [Real.rpow_neg_one]; field_simp
      have p3 : δ ^ 2 * σ ≤ l1 := by rw [hv.hσ]; field_simp; exact h.hl1
      calc _ ≤ δ ^ 2 * Ki ^ 2 * M0 * (J0 * δ + σ * (J1 * δ ^ ((3/4:ℝ) + 1))) + δ ^ 2 * Ki ^ 2 * σ * (J0 * δ) := by gcongr
        _ = δ ^ 2 * Ki ^ 2 * M0 * (J0 * δ + J1 * (σ * δ ^ ((3/4:ℝ) + 1))) + Ki ^ 2 * (δ ^ 2 * σ) * (J0 * δ) := by ring
        _ ≤ δ ^ 2 * Ki ^ 2 * M0 * (J0 * δ + J1 * (l1 * δ ^ (-1:ℝ))) + Ki ^ 2 * l1 * (J0 * δ) := by gcongr
        _ = Ki ^ 2 * M0 * J0 * (δ ^ 2 * δ) + Ki ^ 2 * M0 * J1 * l1 * (δ ^ 2 * δ ^ (-1:ℝ)) + Ki ^ 2 * l1 * (J0 * δ) := by ring
        _ ≤ Ki ^ 2 * M0 * J0 * (1 * δ) + Ki ^ 2 * M0 * J1 * l1 * δ + Ki ^ 2 * l1 * (J0 * δ) := by
            rw [p2]; gcongr; exact pow_le_one₀ hδ.le hδ1
        _ = _ := by rw [hAw]; ring
  exact hwq

theorem UA_kin (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 M0 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hM0 : 0 ≤ M0) : ∃ K, 0 ≤ K ∧
    ∀ (P : Prof c C) (d1 k δ l σ κ : ℝ) (m : ℝ → ℝ) (h : TP P Ko Ki l0 l1 k δ l), VP P l0 l1 M0 d1 k δ l σ κ m →
      κ * nk2 k (HH.x (UA h)) ≤ K * δ := by
  obtain ⟨K4, hK4, h4⟩ := RA_norm (l0 := l0) (l1 := l1) hc hC hKo hKi
  obtain ⟨J0, hJ0, w0⟩ := wintδ (p := 0) (n := 1) (by norm_num) (by norm_num)
  have hC0 : 0 < C := by linarith
  have hl1 : 0 < l1 := hl0.trans_le hl01
  have hKi0 : 0 < Ki := by linarith
  set Ax := (l1 * C) ^ 2 * (2 * (Ki ^ 2 * J0 / c ^ 2 + K4 ^ 2) + K4 ^ 2) with hAx
  refine ⟨Ax, by positivity, fun P d1 k δ l σ κ m h hv => ?_⟩
  have hδ := h.hδ; have hδ1 := h.hδ1; have hl := h.l_pos; have hb := P.b_pos; have hbc := P.b_ge; have hbC := P.b_le
  have hk := h.hk; have hk1 := h.hk1
  obtain ⟨r1, r2⟩ := h4 P k δ l h.toTQ
  have hkin : κ * nk2 k (HH.x (UA h)) ≤ Ax * δ := by
    obtain ⟨i0, e0⟩ := w0 δ hδ
    rw [zero_add, Real.rpow_one] at e0
    have hQ : ‖H1.toL2 (QB h.toTQ)‖ ^ 2 ≤ Ki ^ 2 * J0 / c ^ 2 / δ := by
      rw [L2.norm_sq]
      refine (integral_mono_ae ((memLp_two_iff_integrable_sq_norm (L2.memLp _).aestronglyMeasurable).1 (L2.memLp _))
        (i0.const_mul (Ki ^ 2 / (c * δ) ^ 2)) ?_).trans ?_
      · filter_upwards [H1.ae_eq (QB h.toTQ), ae_μp_pos] with x a hx
        have hx : 0 < x := hx
        rw [a, QB, H1.ofR_f hx.le, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hX : 0 ≤ x / δ := by positivity
        have b1 := h.hI.V1_le _ hX
        have b2 := (h.hI.crude hX).2.2.1
        have q1 : |V1 l (x / δ)| ≤ Ki / (1 + (x / δ) ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
        have b4 : Ec x ^ 2 ≤ 1 := pow_le_one₀ (Ec_nonneg hx.le) (Ec_le_one hx.le)
        unfold qA
        rw [div_pow, mul_pow, Real.rpow_zero, pow_one, ← sq_abs (V1 l (x / δ))]
        calc _ ≤ 1 * (Ki * (Ki / (1 + (x / δ) ^ 2))) / (δ * c) ^ 2 := by
              gcongr
              rw [sq]; gcongr
          _ = _ := by field_simp
      · rw [integral_const_mul]
        calc _ ≤ Ki ^ 2 / (c * δ) ^ 2 * (J0 * δ) := by gcongr
          _ = _ := by field_simp
    have hdx : ‖H1.d (HH.x (UA h))‖ ≤ ‖H1.toL2 (QB h.toTQ)‖ + K4 := by
      have e : H1.d (HH.x (UA h)) = H1.toL2 (QB h.toTQ) + (H1.d (ZA h.toTQ) - H1.toL2 (QB h.toTQ) + H1.d (YA h.toTQ)) := by
        change H1.d (ZA h.toTQ + YA h.toTQ) = _
        rw [map_add]; abel
      rw [e]; exact (norm_add_le _ _).trans (by gcongr)
    have hx2 : k * ‖H1.toL2 (HH.x (UA h))‖ ≤ K4 := r2
    have hnk : nk2 k (HH.x (UA h)) ≤ (2 * (Ki ^ 2 * J0 / c ^ 2 + K4 ^ 2) + K4 ^ 2) / δ := by
      unfold nk2
      have a1 : ‖H1.d (HH.x (UA h))‖ ^ 2 ≤ 2 * (Ki ^ 2 * J0 / c ^ 2 / δ + K4 ^ 2) := by
        calc _ ≤ (‖H1.toL2 (QB h.toTQ)‖ + K4) ^ 2 := by gcongr
          _ ≤ 2 * (‖H1.toL2 (QB h.toTQ)‖ ^ 2 + K4 ^ 2) := by nlinarith [sq_nonneg (‖H1.toL2 (QB h.toTQ)‖ - K4)]
          _ ≤ _ := by gcongr
      have a2 : k ^ 2 * ‖H1.toL2 (HH.x (UA h))‖ ^ 2 ≤ K4 ^ 2 := by rw [← mul_pow]; gcongr
      have a3 : K4 ^ 2 ≤ K4 ^ 2 / δ := le_div_self (by positivity) hδ hδ1
      have a4 : (2 * (Ki ^ 2 * J0 / c ^ 2 + K4 ^ 2) + K4 ^ 2) / δ = 2 * (Ki ^ 2 * J0 / c ^ 2 / δ + K4 ^ 2 / δ) + K4 ^ 2 / δ := by ring
      rw [a4]; linarith
    calc _ ≤ (l1 * C * δ) ^ 2 * ((2 * (Ki ^ 2 * J0 / c ^ 2 + K4 ^ 2) + K4 ^ 2) / δ) := by
          rw [hv.hκ]; have := h.hl1; have := nk2_nonneg k (HH.x (UA h)); gcongr
      _ = _ := by rw [hAx]; field_simp
  exact hkin

theorem UA_kl (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 M0 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hM0 : 0 ≤ M0) : ∃ Kl d2, 0 < Kl ∧ 0 < d2 ∧
    ∀ (P : Prof c C) (d1 k δ l σ κ : ℝ) (m : ℝ → ℝ) (h : TP P Ko Ki l0 l1 k δ l), VP P l0 l1 M0 d1 k δ l σ κ m → δ ≤ d2 →
      δ / Kl ≤ κ * nk2 k (HH.x (UA h)) := by
  obtain ⟨K5, hK5, h5⟩ := y1_bounds hc hC Ko hKo
  have hC0 : 0 < C := by linarith
  have hKi0 : 0 < Ki := by linarith
  have hKr : 0 < Kr c C := by unfold Kr; positivity
  set Kl := 128 * C ^ 2 * Ki / (l0 * c) ^ 2 with hKl
  refine ⟨Kl, min (1 / (8 * Ki * (Kr c C + 1))) (1 / (16 * Ki * K5 * C)), by positivity, lt_min (by positivity) (by positivity),
    fun P d1 k δ l σ κ m h hv s2 => ?_⟩
  have hδ := h.hδ; have hδ1 := h.hδ1; have hl := h.l_pos; have hb := P.b_pos; have hbc := P.b_ge; have hbC := P.b_le
  have hk := h.hk; have hk1 := h.hk1
  have s3 := s2.trans (min_le_left _ _)
  have s4 := s2.trans (min_le_right _ _)
  -- lower bound of the kinetic energy
  have hkl : δ / Kl ≤ κ * nk2 k (HH.x (UA h)) := by
    set x0 := 2 * Ki * δ with hx0
    have hx00 : 0 < x0 := by positivity
    have hx0K : x0 * (Kr c C + 1) ≤ 1 / 4 := by
      calc _ ≤ 2 * Ki * (1 / (8 * Ki * (Kr c C + 1))) * (Kr c C + 1) := by rw [hx0]; gcongr
        _ = _ := by field_simp; norm_num
    have hx01 : x0 ≤ 1 / 4 := by nlinarith
    have b1 : 1 / 2 ≤ Vi l (x0 / δ) := by
      have e : x0 / δ = 2 * Ki := by rw [hx0]; field_simp
      rw [e]
      have := h.hI.Vs_le (2 * Ki) (by positivity)
      have a1 : |Vi l (2 * Ki) - 1| ≤ 1 / 2 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      linarith [(abs_le.1 a1).1]
    have b2 : 3 / 4 ≤ P.rho x0 := by
      have := (abs_le.1 (P.rho_sub x0 hx00.le).2).1
      nlinarith
    have b3 : 3 / 4 ≤ Ec x0 := by
      unfold Ec
      have : 1 - x0 ≤ Real.exp (-x0) := by have := Real.add_one_le_exp (-x0); linarith
      nlinarith
    have b4 : 1 / (4 * C) ≤ zA P δ l x0 := by
      unfold zA
      calc 1 / (4 * C) ≤ (3 / 4 * (3 / 4) * (1 / 2)) / C := by
            rw [div_le_div_iff₀ (by positivity) hC0]; nlinarith
        _ ≤ _ := by gcongr
    have b5 : |y1 P k x0| ≤ 1 / (8 * C) := by
      refine ((h5 P k hk hk1 h.hO).1 x0 hx00.le).1.trans ?_
      calc _ ≤ K5 * (2 * Ki * (1 / (16 * Ki * K5 * C))) := by rw [hx0]; gcongr
        _ = _ := by field_simp; norm_num
    have b6 : 1 / (8 * C) ≤ ‖H1.f (HH.x (UA h)) x0‖ := by
      have e : H1.f (HH.x (UA h)) x0 = ((zA P δ l x0 + y1 P k x0 : ℝ) : ℂ) := by
        change H1.f (ZA h.toTQ + YA h.toTQ) x0 = _
        rw [H1.f_add, ZA, YA, H1.ofR_f hx00.le, H1.ofR_f hx00.le]; push_cast; rfl
      rw [e, Complex.norm_real]
      refine le_trans ?_ (le_abs_self _)
      have := (abs_le.1 b5).1
      have a : 1 / (4 * C) = 1 / (8 * C) + 1 / (8 * C) := by field_simp; norm_num
      linarith
    have b7 := H10_le_sqrt k ⟨HH.x (UA h), HH.x_mem _⟩ hx00.le
    have b8 : (1 / (8 * C)) ^ 2 ≤ x0 * nk2 k (HH.x (UA h)) := by
      have := pow_le_pow_left₀ (by positivity) (b6.trans b7) 2
      rw [mul_pow, Real.sq_sqrt hx00.le] at this
      rwa [← nk_sq]
    have b9 : 1 / (128 * C ^ 2 * Ki * δ) ≤ nk2 k (HH.x (UA h)) := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 / (8 * C)) ^ 2 = 1 / (64 * C ^ 2) := by field_simp; norm_num
      rw [this, div_le_iff₀ (by positivity)] at b8
      calc (1:ℝ) ≤ x0 * nk2 k (HH.x (UA h)) * (64 * C ^ 2) := b8
        _ = _ := by rw [hx0]; ring
    calc δ / Kl = (l0 * c * δ) ^ 2 * (1 / (128 * C ^ 2 * Ki * δ)) := by rw [hKl]; field_simp
      _ ≤ _ := by rw [hv.hκ]; have := h.hl; gcongr
  exact hkl

theorem UA_amp (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 M0 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hM0 : 0 ≤ M0) : ∃ d2, 0 < d2 ∧
    ∀ (P : Prof c C) (k δ l : ℝ) (h : TP P Ko Ki l0 l1 k δ l), δ ≤ d2 →
      ‖HH.p0 (UA h)‖ ≤ Ki * δ ∧ 1 / (2 * Ko) ≤ ‖iA P (UA h)‖ ∧ ‖iA P (UA h)‖ ≤ 2 * Ko := by
  obtain ⟨K2, hK2, h2⟩ := e1_facts hc hC
  have hKi0 : 0 < Ki := by linarith
  refine ⟨1 / (2 * Ko * (Ki + Ki * K2)), by positivity, fun P k δ l h s1 => ?_⟩
  have hδ := h.hδ; have hδ1 := h.hδ1; have hl := h.l_pos; have hb := P.b_pos; have hbc := P.b_ge; have hbC := P.b_le
  have hk := h.hk; have hk1 := h.hk1
  -- flux at the neutral line
  have hp : ‖HH.p0 (UA h)‖ ≤ Ki * δ := by
    rw [p0UA h, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hδ, mul_comm]
    gcongr; exact (h.hI.crude le_rfl).1
  -- amplitude
  have hA0 : iA P (UA h) = ((P.er k 1 / P.D k + gA δ l 1 : ℝ) : ℂ) - HH.p0 (UA h) * H1.f (P.e 1) 1 := by
    rw [iA_apply]
    change H1.f (HH.p1 (UA h) - HH.p0 (UA h) • P.e 1) 1 = _
    rw [H1.f_sub, H1.f_smul, UA, HH.p1_mk, psA, H1.f_add, H1.f_smul, GA, H1.ofR_f zero_le_one, P.f_e hk zero_le_one]
    push_cast; ring
  have hg1 : |gA δ l 1| ≤ Ki * δ := by
    unfold gA
    rw [abs_mul, abs_mul, abs_of_pos hδ, abs_of_nonneg (Ec_nonneg zero_le_one)]
    have a1 := (h.hI.crude (X := 1 / δ) (by positivity)).2.2.2.2.2
    have a2 := Ec_le_one (zero_le_one' ℝ)
    have a3 := Ec_nonneg (zero_le_one' ℝ)
    calc _ ≤ δ * Ki * 1 := by gcongr
      _ = _ := by ring
  have hdA : ‖iA P (UA h) - ((P.er k 1 / P.D k : ℝ) : ℂ)‖ ≤ 1 / (2 * Ko) := by
    rw [hA0]
    have e : ((P.er k 1 / P.D k + gA δ l 1 : ℝ) : ℂ) - HH.p0 (UA h) * H1.f (P.e 1) 1 - ((P.er k 1 / P.D k : ℝ) : ℂ) =
        ((gA δ l 1 : ℝ) : ℂ) - HH.p0 (UA h) * H1.f (P.e 1) 1 := by push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul]
    have a1 : ‖H1.f (P.e 1) 1‖ ≤ K2 := ((h2 P).1 1 zero_le_one).trans (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 (by norm_num)))
    calc _ ≤ Ki * δ + (Ki * δ) * K2 := by gcongr
      _ = (Ki + Ki * K2) * δ := by ring
      _ ≤ (Ki + Ki * K2) * (1 / (2 * Ko * (Ki + Ki * K2))) := by gcongr
      _ = _ := by field_simp
  have hKo0 : 0 < Ko := by linarith
  have he1 : ‖((P.er k 1 / P.D k : ℝ) : ℂ)‖ = P.er k 1 / P.D k := by
    rw [Complex.norm_real, Real.norm_of_nonneg]
    exact div_nonneg (P.er_pos hk zero_le_one).le h.hO.D_pos.le
  have hAl : 1 / (2 * Ko) ≤ ‖iA P (UA h)‖ := by
    have a1 := h.hO.e_one
    have a2 := norm_sub_norm_le ((P.er k 1 / P.D k : ℝ) : ℂ) (iA P (UA h))
    rw [norm_sub_rev, he1] at a2
    have a3 : 1 / Ko = 1 / (2 * Ko) + 1 / (2 * Ko) := by field_simp; norm_num
    linarith
  have hAu : ‖iA P (UA h)‖ ≤ 2 * Ko := by
    have a1 := h.hO.e_le 1 zero_le_one
    have a2 := norm_sub_norm_le (iA P (UA h)) ((P.er k 1 / P.D k : ℝ) : ℂ)
    rw [he1] at a2
    have a3 : P.er k 1 / P.D k ≤ Ko := (le_abs_self _).trans (a1.trans (mul_le_of_le_one_right hKo0.le (Real.exp_le_one_iff.2 (by linarith))))
    have a4 : 1 / (2 * Ko) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  exact ⟨hp, hAl, hAu⟩

theorem q_arith {s d4 q A p S K1 K3 Ki Am EVv Qψ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hd : 0 ≤ d4) (hd1 : d4 ≤ 1) (hq : 0 ≤ q)
    (hA : 0 ≤ A) (hAm : A ≤ Am) (hp : 0 ≤ p) (hpK : p ≤ Ki * s ^ 2) (hS : 0 ≤ S) (hK1 : 0 ≤ K1) (hK3 : 0 ≤ K3) (hKi : 0 ≤ Ki)
    (h1 : EVv ≤ K1 * (s * d4) * (q + S * s)) (h2 : -(K3 * (p * (q + A) + p ^ 2)) ≤ Qψ - q ^ 2) (h3 : Qψ ≤ EVv) :
    q ≤ (K1 * (1 + S) + K3 * (Ki * (1 + Am) + Ki ^ 2) + 1) * s := by
  have hAm0 : 0 ≤ Am := hA.trans hAm
  refine quad_bd (b := 0) (K := K1 * (1 + S) + K3 * (Ki * (1 + Am) + Ki ^ 2)) hq (by positivity) hs.le ?_
  have a4 : K1 * (s * d4) * (q + S * s) ≤ K1 * (s * 1) * (q + S * s) := by gcongr
  have a5 : p * (q + A) + p ^ 2 ≤ (Ki * s ^ 2) * (q + Am) + (Ki * s ^ 2) ^ 2 := by gcongr
  have e1 : s ^ 2 * q ≤ s * q := by
    have := mul_le_mul_of_nonneg_right hs1 (mul_nonneg hs.le hq)
    calc _ = s * (s * q) := by ring
      _ ≤ _ := by linarith
  have e2 : s ^ 2 * s ^ 2 ≤ s ^ 2 := mul_le_of_le_one_left (sq_nonneg s) (pow_le_one₀ hs.le hs1)
  have e3 : (Ki * s ^ 2) * (q + Am) + (Ki * s ^ 2) ^ 2 ≤ (Ki * (1 + Am) + Ki ^ 2) * (s * q + s ^ 2) := by
    have t1 : Ki * s ^ 2 * (q + Am) = Ki * (s ^ 2 * q) + Ki * Am * s ^ 2 := by ring
    have t2 : (Ki * s ^ 2) ^ 2 = Ki ^ 2 * (s ^ 2 * s ^ 2) := by ring
    have t3 : Ki * (s ^ 2 * q) ≤ Ki * (s * q) := by gcongr
    have t4 : Ki ^ 2 * (s ^ 2 * s ^ 2) ≤ Ki ^ 2 * s ^ 2 := by gcongr
    have t5 : 0 ≤ Ki * Am * (s * q) := by positivity
    have t6 : 0 ≤ Ki ^ 2 * (s * q) := by positivity
    have t7 : 0 ≤ Ki * s ^ 2 := by positivity
    rw [t1, t2]; linarith
  have a7 : K3 * (p * (q + A) + p ^ 2) ≤ K3 * ((Ki * (1 + Am) + Ki ^ 2) * (s * q + s ^ 2)) := by gcongr; exact a5.trans e3
  have a8 : K1 * (s * 1) * (q + S * s) ≤ K1 * (1 + S) * (s * q + s ^ 2) := by
    have t1 : 0 ≤ K1 * S * (s * q) := by positivity
    have t2 : 0 ≤ K1 * s ^ 2 := by positivity
    linarith
  rw [add_mul]
  linarith

set_option maxHeartbeats 1000000 in
/-- size of the trial pair -/
theorem UA_facts (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 M0 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hM0 : 0 ≤ M0) : ∃ K d1, 1 ≤ K ∧ 0 < d1 ∧ d1 ≤ 1 ∧
    ∀ (P : Prof c C) (k δ l σ κ : ℝ) (m : ℝ → ℝ) (h : TP P Ko Ki l0 l1 k δ l), VP P l0 l1 M0 d1 k δ l σ κ m →
      NT P k δ κ m (UA h) ≤ K * √δ ∧ ‖iA P (UA h)‖ ≤ K ∧ 1 / K ≤ ‖iA P (UA h)‖ ∧ δ / K ≤ κ * nk2 k (HH.x (UA h)) ∧
      |EV P k m κ (UA h)| ≤ K * (δ * δ ^ (1/4:ℝ)) := by
  obtain ⟨K1, d1, hK1, hd1, hd11, h1⟩ := residual hc hC hKo hKi hl0 hl01 hM0
  obtain ⟨K3, hK3, h3⟩ := Q_chi hc hC
  obtain ⟨Aw, hAw0, f1⟩ := UA_wq hc hC hKo hKi hl0 hl01 hM0
  obtain ⟨Ax, hAx0, f2⟩ := UA_kin hc hC hKo hKi hl0 hl01 hM0
  obtain ⟨Kl, d3, hKl0, hd3, f3⟩ := UA_kl hc hC hKo hKi hl0 hl01 hM0
  obtain ⟨d2, hd2, f4⟩ := UA_amp hc hC hKo hKi hl0 hl01 hM0
  have hKi0 : 0 < Ki := by linarith
  set Am := 2 * Ko with hAm
  set S := √Aw + √Ax + Am with hS
  have hS0 : 0 ≤ S := by have := Real.sqrt_nonneg Aw; have := Real.sqrt_nonneg Ax; linarith
  set Kq := K1 * (1 + S) + K3 * (Ki * (1 + Am) + Ki ^ 2) with hKq
  have hKq0 : 0 ≤ Kq := by positivity
  set KN := Kq + 1 + S with hKN
  refine ⟨KN + Am + Kl + K1 * KN ^ 2, min d1 (min d2 d3), ?_, lt_min hd1 (lt_min hd2 hd3), (min_le_left _ _).trans hd11, fun P k δ l σ κ m h hv => ?_⟩
  · have : 0 ≤ K1 * KN ^ 2 := by positivity
    have : 0 ≤ Am := by positivity
    linarith
  have hδ := h.hδ; have hδ1 := h.hδ1; have hl := h.l_pos; have hb := P.b_pos; have hbc := P.b_ge; have hbC := P.b_le
  have hk := h.hk; have hk1 := h.hk1
  have hσ0 : 0 < σ := by rw [hv.hσ]; positivity
  have hκ0 : 0 < κ := by rw [hv.hκ]; positivity
  have hv' : VP P l0 l1 M0 d1 k δ l σ κ m := { hv with hδ1 := hv.hδ1.trans (min_le_left _ _) }
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have hsδδ : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  have hsδ1 : √δ ≤ 1 := by rw [Real.sqrt_le_one]; exact hδ1
  obtain ⟨hp, hAl, hAu⟩ := f4 P k δ l h (hv.hδ1.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hkl := f3 P _ k δ l σ κ m h hv (hv.hδ1.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hwq := f1 P _ k δ l σ κ m h hv
  have hkin := f2 P _ k δ l σ κ m h hv
  set d4 := δ ^ (1/4:ℝ) with hd4
  have hd40 : 0 < d4 := by positivity
  have hd41 : d4 ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by norm_num)
  -- the norm
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := NV_parts (P := P) (κ := κ) hk hv.hm0 hκ0.le (UA h)
  have hwq0 := wq_nonneg hv.hm0 (wL P (UA h))
  have hkin0 := mul_nonneg hκ0.le (nk2_nonneg k (HH.x (UA h)))
  set q := √(Qr P k (chi P (UA h))) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q ^ 2 = Qr P k (chi P (UA h)) := Real.sq_sqrt n3
  have hNT : NT P k δ κ m (UA h) ≤ q + S * √δ := by
    unfold NT NV NV2
    have a1 := Em_sum_ge _ _ _ n3 hwq0 hkin0
    have a2 : √(wq m (wL P (UA h))) ≤ √Aw * √δ := by rw [← Real.sqrt_mul hAw0]; exact Real.sqrt_le_sqrt hwq
    have a3 : √(κ * nk2 k (HH.x (UA h))) ≤ √Ax * √δ := by rw [← Real.sqrt_mul hAx0]; exact Real.sqrt_le_sqrt hkin
    have a4 : √δ * ‖iA P (UA h)‖ ≤ Am * √δ := by rw [mul_comm]; gcongr
    rw [hS]; linarith
  have hNT0 : 0 ≤ NT P k δ κ m (UA h) := add_nonneg n0 (by positivity)
  have hres := h1 P k δ l σ κ m h hv' (UA h)
  rw [EV_eq P k hv.hm, Complex.norm_real, Real.norm_eq_abs] at hres
  have hq1 : q ≤ (Kq + 1) * √δ := by
    refine q_arith (EVv := EV P k m κ (UA h)) (Qψ := Qr P k (HH.p1 (UA h))) hsδ hsδ1 hd40.le hd41 hq0 (norm_nonneg _) hAu (norm_nonneg _)
      (by rw [Real.sq_sqrt hδ.le]; exact hp) hS0 (by linarith) (by linarith) hKi0.le ((abs_le.1 hres).2.trans (by gcongr)) ?_ ?_
    · rw [hqq]; exact (abs_le.1 (h3 P k (UA h) hk hk1)).1
    · unfold EV; linarith
  have hfin : NT P k δ κ m (UA h) ≤ KN * √δ := by rw [hKN]; linarith
  have hKN0 : 0 ≤ KN := by positivity
  have hKK : 0 ≤ K1 * KN ^ 2 := by positivity
  have hAm0 : 0 < Am := by positivity
  refine ⟨hfin.trans (by gcongr; linarith), hAu.trans (by linarith), le_trans ?_ hAl, le_trans ?_ hkl, hres.trans ?_⟩
  · gcongr; linarith
  · gcongr; linarith
  · calc _ ≤ K1 * (√δ * d4) * (KN * √δ) := by gcongr
      _ = K1 * KN * ((√δ * √δ) * d4) := by ring
      _ = K1 * KN * (δ * d4) := by rw [hsδδ]
      _ ≤ _ := by
          gcongr
          have : 1 ≤ KN := by linarith
          nlinarith

end

end Tearing
