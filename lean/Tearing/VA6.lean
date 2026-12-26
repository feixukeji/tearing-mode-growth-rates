import Tearing.VA5

/-! # Residual bound -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem dpow {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {p q : ℝ} (h : q ≤ p) : δ ^ p ≤ δ ^ q :=
  Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h

theorem I3 {f g h : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) (hh : IntegrableOn h (Ioi 0)) (A σ B : ℝ) :
    IntegrableOn (fun x => A * (f x + σ * g x) + B * h x) (Ioi 0) ∧ ∫ x in Ioi (0:ℝ), (A * (f x + σ * g x) + B * h x) =
      A * ((∫ x in Ioi (0:ℝ), f x) + σ * ∫ x in Ioi (0:ℝ), g x) + B * ∫ x in Ioi (0:ℝ), h x := by
  have i1 : IntegrableOn (fun x => f x + σ * g x) (Ioi 0) := hf.add (hg.const_mul σ)
  have i2 : IntegrableOn (fun x => A * (f x + σ * g x)) (Ioi 0) := i1.const_mul A
  have i3 : IntegrableOn (fun x => B * h x) (Ioi 0) := hh.const_mul B
  refine ⟨i2.add i3, ?_⟩
  rw [integral_add i2 i3, integral_const_mul, integral_const_mul, integral_add hf (hg.const_mul σ), integral_const_mul]

theorem I4 {f g h j : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) (hh : IntegrableOn h (Ioi 0))
    (hj : IntegrableOn j (Ioi 0)) (A σ B D : ℝ) :
    IntegrableOn (fun x => A * (f x + σ * g x) + B * h x + D * j x) (Ioi 0) ∧ ∫ x in Ioi (0:ℝ), (A * (f x + σ * g x) + B * h x + D * j x) =
      A * ((∫ x in Ioi (0:ℝ), f x) + σ * ∫ x in Ioi (0:ℝ), g x) + B * (∫ x in Ioi (0:ℝ), h x) + D * ∫ x in Ioi (0:ℝ), j x := by
  obtain ⟨i1, e1⟩ := I3 hf hg hh A σ B
  have i3 : IntegrableOn (fun x => D * j x) (Ioi 0) := hj.const_mul D
  refine ⟨i1.add i3, ?_⟩
  rw [integral_add i1 i3, e1, integral_const_mul]

set_option maxHeartbeats 1600000 in
/-- coefficient of `ψ_W` -/
theorem rs1_bound (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 M0 : ℝ} (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hM0 : 0 ≤ M0) : ∃ K, 1 ≤ K ∧
    ∀ (P : Prof c C) (k δ l σ : ℝ) (m : ℝ → ℝ), TQ P Ko Ki l0 l1 k δ l → σ = l / δ ^ 2 →
      (∀ x > 0, |m x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) → ∃ G : ℝ → ℝ, IntegrableOn G (Ioi 0) ∧
        ∫ x in Ioi (0:ℝ), G x ≤ K * δ ^ (1/4:ℝ) ∧ ∀ x > 0, (1 + x / δ) * |rs1 P k δ l σ m x| ≤ G x := by
  obtain ⟨J0, hJ0, w0⟩ := wintδ (p := 0) (n := 1) (by norm_num) (by norm_num)
  obtain ⟨J1, hJ1, w1⟩ := wintδ (p := 3/4) (n := 1) (by norm_num) (by norm_num)
  obtain ⟨J, hJ, iJ, lJ⟩ := exp_lin one_pos
  have hKi0 : 0 < Ki := by linarith
  have hl1 : 0 < l1 := hl0.trans_le hl01
  refine ⟨1 + 2 * M0 * Ki * (J0 + l1 * J1) + (5 + C) * Ki * J, by
    have : 0 ≤ 2 * M0 * Ki * (J0 + l1 * J1) := by positivity
    have : 0 ≤ (5 + C) * Ki * J := by positivity
    linarith, fun P k δ l σ m h hσ hms => ?_⟩
  have hδ := h.hδ; have hδ1 := h.hδ1; have hl := h.l_pos
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  obtain ⟨i0, e0⟩ := w0 δ hδ
  obtain ⟨i1, e1⟩ := w1 δ hδ
  refine ⟨fun x => 2 * M0 * Ki * δ * (x ^ (0:ℝ) / (1 + (x / δ) ^ 2) ^ 1 + σ * (x ^ (3/4:ℝ) / (1 + (x / δ) ^ 2) ^ 1)) +
    (5 + C) * Ki * δ * ((1 + x) ^ 2 * Real.exp (-(1 * x))), (I3 i0 i1 iJ _ _ _).1, ?_, fun x hx => ?_⟩
  · have e : ∫ x in Ioi (0:ℝ), (2 * M0 * Ki * δ * (x ^ (0:ℝ) / (1 + (x / δ) ^ 2) ^ 1 + σ * (x ^ (3/4:ℝ) / (1 + (x / δ) ^ 2) ^ 1)) +
      (5 + C) * Ki * δ * ((1 + x) ^ 2 * Real.exp (-(1 * x)))) = 2 * M0 * Ki * δ * ((∫ x in Ioi (0:ℝ), x ^ (0:ℝ) / (1 + (x / δ) ^ 2) ^ 1) +
        σ * ∫ x in Ioi (0:ℝ), x ^ (3/4:ℝ) / (1 + (x / δ) ^ 2) ^ 1) + (5 + C) * Ki * δ * ∫ x in Ioi (0:ℝ), (1 + x) ^ 2 * Real.exp (-(1 * x)) :=
      (I3 i0 i1 iJ _ _ _).2
    rw [e]
    have d0 : δ * δ ^ ((0:ℝ) + 1) ≤ δ ^ (1/4:ℝ) := by
      rw [← Real.rpow_one_add' hδ.le (by norm_num)]; exact dpow hδ hδ1 (by norm_num)
    have d1 : δ * (σ * δ ^ ((3/4:ℝ) + 1)) ≤ l1 * δ ^ (1/4:ℝ) := by
      have : δ * (σ * δ ^ ((3/4:ℝ) + 1)) = l * δ ^ (3/4:ℝ) := by
        rw [hσ, Real.rpow_add hδ, Real.rpow_one]; field_simp
      rw [this]
      exact mul_le_mul h.hl1 (dpow hδ hδ1 (by norm_num)) (by positivity) hl1.le
    have d2 : δ ≤ δ ^ (1/4:ℝ) := by
      nth_rewrite 1 [← Real.rpow_one δ]; exact dpow hδ hδ1 (by norm_num)
    have dp : 0 < δ ^ (1/4:ℝ) := by positivity
    calc _ ≤ 2 * M0 * Ki * δ * (J0 * δ ^ ((0:ℝ) + 1) + σ * (J1 * δ ^ ((3/4:ℝ) + 1))) + (5 + C) * Ki * δ * J := by gcongr
      _ = 2 * M0 * Ki * (J0 * (δ * δ ^ ((0:ℝ) + 1)) + J1 * (δ * (σ * δ ^ ((3/4:ℝ) + 1)))) + (5 + C) * Ki * J * δ := by ring
      _ ≤ 2 * M0 * Ki * (J0 * δ ^ (1/4:ℝ) + J1 * (l1 * δ ^ (1/4:ℝ))) + (5 + C) * Ki * J * δ ^ (1/4:ℝ) := by gcongr
      _ ≤ _ := by linarith
  · have hX : 0 ≤ x / δ := by positivity
    set X := x / δ with hXd
    have hxX : x = δ * X := by rw [hXd]; field_simp
    have hc1 := P.c_le
    have b1 := h.hI.w_le X hX; have b2 := h.hI.h_le X hX; have b3 := h.hI.g_le X hX
    have a1 := abs_nonneg (wi l X); have a2 := abs_nonneg (hi' l X); have a3 := abs_nonneg (gi l X)
    have hE := Ec_nonneg hx.le; have hE1 := Ec_le_one hx.le
    have he := Real.exp_pos (-x)
    set e := (1 + x) ^ 2 * Real.exp (-(1 * x)) with hed
    have ee : ∀ y, 0 ≤ y → y ≤ 1 + x → y * Real.exp (-x) ≤ e := by
      intro y hy hyx; rw [hed, one_mul]; gcongr; nlinarith
    have t1 : (1 + X) * |(m x - σ) * (δ * Ec x * wi l X)| ≤ 2 * M0 * Ki * δ * (x ^ (0:ℝ) / (1 + X ^ 2) ^ 1 + σ * (x ^ (3/4:ℝ) / (1 + X ^ 2) ^ 1)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hδ, abs_of_nonneg hE, Real.rpow_zero, pow_one]
      have c1 : (1 + X) * |wi l X| ≤ 2 * Ki / (1 + X ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have : (1 + X) * (1 + X ^ 2) ≤ 2 * (1 + X ^ 2) ^ 2 := by nlinarith [sq_nonneg (X - 1), sq_nonneg X]
        nlinarith
      calc _ = |m x - σ| * δ * Ec x * ((1 + X) * |wi l X|) := by ring
        _ ≤ (M0 * (1 + σ * x ^ (3/4:ℝ))) * δ * 1 * (2 * Ki / (1 + X ^ 2)) := by gcongr; exact hms x hx
        _ = _ := by ring
    have t2 : (1 + X) * |2 * hi' l X * Ec1 x| ≤ 2 * Ki * δ * e := by
      rw [abs_mul, abs_mul, abs_two]
      have c1 : |Ec1 x| = x * Real.exp (-x) := by unfold Ec1; rw [abs_mul, abs_neg, abs_of_pos hx, abs_of_pos he]
      have c2 : (1 + X) * |hi' l X| * X ≤ Ki := by
        calc _ ≤ (1 + X) * |hi' l X| * (1 + X) := by gcongr; linarith
          _ = (1 + X) ^ 2 * |hi' l X| := by ring
          _ ≤ _ := b2
      have c3 := ee 1 zero_le_one (by linarith)
      rw [c1]
      calc _ = 2 * (((1 + X) * |hi' l X| * X) * δ * (1 * Real.exp (-x))) := by nth_rewrite 1 [hxX]; ring
        _ ≤ 2 * (Ki * δ * e) := by gcongr
        _ = _ := by ring
    have t3 : (1 + X) * |δ * gi l X * Ec2 x| ≤ Ki * δ * e := by
      rw [abs_mul, abs_mul, abs_of_pos hδ]
      have c1 : |Ec2 x| ≤ e := by
        unfold Ec2; rw [abs_mul, abs_of_pos he]
        exact ee _ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)
      calc _ = ((1 + X) * |gi l X|) * δ * |Ec2 x| := by ring
        _ ≤ _ := by gcongr
    have t4 : (1 + X) * |(k ^ 2 - P.V x) * (δ * gi l X * Ec x)| ≤ (1 + C) * (Ki * δ * e) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hδ, abs_of_nonneg hE]
      have c1 : |k ^ 2 - P.V x| ≤ 1 + C := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg k)]
        have := P.V_le hx.le; have := h.hk; have := h.hk1; nlinarith
      have c2 : Ec x ≤ e := ee _ (by linarith) le_rfl
      calc _ = |k ^ 2 - P.V x| * (((1 + X) * |gi l X|) * δ * Ec x) := by ring
        _ ≤ _ := by gcongr
    have hs : (1 + X) * |rs1 P k δ l σ m x| ≤ (1 + X) * |(m x - σ) * (δ * Ec x * wi l X)| + (1 + X) * |2 * hi' l X * Ec1 x| +
        (1 + X) * |δ * gi l X * Ec2 x| + (1 + X) * |(k ^ 2 - P.V x) * (δ * gi l X * Ec x)| := by
      rw [← mul_add, ← mul_add, ← mul_add]
      gcongr
      unfold rs1
      refine (abs_add_le _ _).trans ?_
      gcongr
      refine (abs_sub _ _).trans ?_
      gcongr
      exact abs_sub _ _
    have h0 : 0 ≤ Ki * δ * e := by positivity
    simp only
    linarith

set_option maxHeartbeats 1600000 in
/-- coefficient of `ζ` -/
theorem rs2_bound (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 M0 : ℝ} (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hM0 : 0 ≤ M0) : ∃ K, 1 ≤ K ∧
    ∀ (P : Prof c C) (k δ l σ κ : ℝ) (m : ℝ → ℝ), TQ P Ko Ki l0 l1 k δ l → σ = l / δ ^ 2 → κ = (l * P.b * δ) ^ 2 →
      (∀ x > 0, |m x - σ| ≤ M0 * (1 + σ * x ^ (3/4:ℝ))) → ∃ G : ℝ → ℝ, IntegrableOn G (Ioi 0) ∧
        ∫ x in Ioi (0:ℝ), G x ≤ K * δ ^ 2 ∧ ∀ x > 0, √x * |rs2 P δ l σ κ m x| ≤ G x := by
  obtain ⟨J0, hJ0, w0⟩ := wintδ (p := 3/2) (n := 2) (by norm_num) (by norm_num)
  obtain ⟨J1, hJ1, w1⟩ := wintδ (p := 9/4) (n := 2) (by norm_num) (by norm_num)
  obtain ⟨J2, hJ2, w2⟩ := wintδ (p := 5/2) (n := 2) (by norm_num) (by norm_num)
  obtain ⟨J, hJ, iJ, lJ⟩ := exp_lin one_pos
  have hKi0 : 0 < Ki := by linarith
  have hC0 : 0 < C := by linarith
  have hl1 : 0 < l1 := hl0.trans_le hl01
  set K := C * M0 * Ki * (J0 + l1 * J1) + l1 * (C ^ 2 + 2 * C) * Ki * J2 + l1 ^ 2 * C * Ki * J with hK
  refine ⟨1 + K, by have : 0 ≤ K := by positivity
                    linarith, fun P k δ l σ κ m h hσ hκ hms => ?_⟩
  have hδ := h.hδ; have hδ1 := h.hδ1; have hl := h.l_pos; have hb := P.b_pos; have hbC := P.b_le
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  obtain ⟨i0, e0⟩ := w0 δ hδ
  obtain ⟨i1, e1⟩ := w1 δ hδ
  obtain ⟨i2, e2⟩ := w2 δ hδ
  refine ⟨fun x => (C * M0 * Ki * δ * (x ^ (3/2:ℝ) / (1 + (x / δ) ^ 2) ^ 2 + σ * (x ^ (9/4:ℝ) / (1 + (x / δ) ^ 2) ^ 2)) +
    l1 / δ * (C ^ 2 + 2 * C) * Ki * (x ^ (5/2:ℝ) / (1 + (x / δ) ^ 2) ^ 2)) + l1 ^ 2 * C * Ki * δ ^ 2 * ((1 + x) ^ 2 * Real.exp (-(1 * x))),
    (I4 i0 i1 i2 iJ _ _ _ _).1, ?_, fun x hx => ?_⟩
  · have e : ∫ x in Ioi (0:ℝ), ((C * M0 * Ki * δ * (x ^ (3/2:ℝ) / (1 + (x / δ) ^ 2) ^ 2 + σ * (x ^ (9/4:ℝ) / (1 + (x / δ) ^ 2) ^ 2)) +
      l1 / δ * (C ^ 2 + 2 * C) * Ki * (x ^ (5/2:ℝ) / (1 + (x / δ) ^ 2) ^ 2)) + l1 ^ 2 * C * Ki * δ ^ 2 * ((1 + x) ^ 2 * Real.exp (-(1 * x)))) =
        (C * M0 * Ki * δ * ((∫ x in Ioi (0:ℝ), x ^ (3/2:ℝ) / (1 + (x / δ) ^ 2) ^ 2) + σ * ∫ x in Ioi (0:ℝ), x ^ (9/4:ℝ) / (1 + (x / δ) ^ 2) ^ 2) +
        l1 / δ * (C ^ 2 + 2 * C) * Ki * ∫ x in Ioi (0:ℝ), x ^ (5/2:ℝ) / (1 + (x / δ) ^ 2) ^ 2) +
        l1 ^ 2 * C * Ki * δ ^ 2 * ∫ x in Ioi (0:ℝ), (1 + x) ^ 2 * Real.exp (-(1 * x)) :=
      (I4 i0 i1 i2 iJ _ _ _ _).2
    rw [e]
    have p2 : δ ^ 2 = δ ^ (2:ℝ) := (Real.rpow_two δ).symm
    have d0 : δ * δ ^ ((3/2:ℝ) + 1) ≤ δ ^ 2 := by
      rw [p2, ← Real.rpow_one_add' hδ.le (by norm_num)]; exact dpow hδ hδ1 (by norm_num)
    have d1 : δ * (σ * δ ^ ((9/4:ℝ) + 1)) ≤ l1 * δ ^ 2 := by
      have : δ * (σ * δ ^ ((9/4:ℝ) + 1)) = l * δ ^ (9/4:ℝ) := by
        rw [hσ, Real.rpow_add hδ, Real.rpow_one]; field_simp
      rw [this, p2]
      exact mul_le_mul h.hl1 (dpow hδ hδ1 (by norm_num)) (by positivity) hl1.le
    have d2 : 1 / δ * δ ^ ((5/2:ℝ) + 1) ≤ δ ^ 2 := by
      have : 1 / δ * δ ^ ((5/2:ℝ) + 1) = δ ^ (5/2:ℝ) := by rw [Real.rpow_add hδ, Real.rpow_one]; field_simp
      rw [this, p2]; exact dpow hδ hδ1 (by norm_num)
    calc _ ≤ (C * M0 * Ki * δ * (J0 * δ ^ ((3/2:ℝ) + 1) + σ * (J1 * δ ^ ((9/4:ℝ) + 1))) + l1 / δ * (C ^ 2 + 2 * C) * Ki * (J2 * δ ^ ((5/2:ℝ) + 1))) +
          l1 ^ 2 * C * Ki * δ ^ 2 * J := by gcongr
      _ = C * M0 * Ki * (J0 * (δ * δ ^ ((3/2:ℝ) + 1)) + J1 * (δ * (σ * δ ^ ((9/4:ℝ) + 1)))) + l1 * (C ^ 2 + 2 * C) * Ki * J2 * (1 / δ * δ ^ ((5/2:ℝ) + 1)) +
          l1 ^ 2 * C * Ki * J * δ ^ 2 := by ring
      _ ≤ C * M0 * Ki * (J0 * δ ^ 2 + J1 * (l1 * δ ^ 2)) + l1 * (C ^ 2 + 2 * C) * Ki * J2 * δ ^ 2 + l1 ^ 2 * C * Ki * J * δ ^ 2 := by gcongr
      _ = K * δ ^ 2 := by rw [hK]; ring
      _ ≤ _ := by gcongr; linarith
  · have hX : 0 ≤ x / δ := by positivity
    set X := x / δ with hXd
    have hxX : x = δ * X := by rw [hXd]; field_simp
    have b1 := h.hI.w_le X hX; have b2 := h.hI.V1_le X hX
    have a1 := abs_nonneg (wi l X); have a2 := abs_nonneg (V1 l X)
    have hE := Ec_nonneg hx.le; have hE1 := Ec_le_one hx.le
    have he := Real.exp_pos (-x)
    have hsx := Real.sqrt_nonneg x
    have c1 : |wi l X| ≤ Ki / (1 + X ^ 2) ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    have q1 : √x * x = x ^ (3/2:ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hx.ne']; norm_num
    have q2 : √x * x * x ^ (3/4:ℝ) = x ^ (9/4:ℝ) := by rw [q1, ← Real.rpow_add hx]; norm_num
    have q3 : √x * x ^ 2 = x ^ (5/2:ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_add hx]; norm_num
    have hF := P.F_nonneg hx.le
    have t1 : √x * |P.F x * (m x - σ) * (δ * Ec x * wi l X)| ≤
        C * M0 * Ki * δ * (x ^ (3/2:ℝ) / (1 + X ^ 2) ^ 2 + σ * (x ^ (9/4:ℝ) / (1 + X ^ 2) ^ 2)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hδ, abs_of_nonneg hE, abs_of_nonneg hF]
      calc _ ≤ √x * ((C * x) * (M0 * (1 + σ * x ^ (3/4:ℝ))) * (δ * 1 * (Ki / (1 + X ^ 2) ^ 2))) := by
            gcongr
            · exact P.F_le_mul hx.le
            · exact hms x hx
        _ = C * M0 * Ki * δ * ((√x * x) / (1 + X ^ 2) ^ 2 + σ * ((√x * x * x ^ (3/4:ℝ)) / (1 + X ^ 2) ^ 2)) := by ring
        _ = _ := by rw [q1, ← q1, q2]
    have t2 : √x * |l / δ * (P.b * x - P.F x) * Ec x * wi l X| ≤ l1 / δ * (C ^ 2 + 2 * C) * Ki * (x ^ (5/2:ℝ) / (1 + X ^ 2) ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hE, abs_of_pos (div_pos hl hδ)]
      have f1 : |P.b * x - P.F x| ≤ (C ^ 2 + 2 * C) * x ^ 2 := by
        rw [abs_sub_comm]
        rcases le_total x 1 with hx1 | hx1
        · have := P.F_sub_le hx.le
          have h3 : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one hx.le hx1 (by norm_num)
          calc _ ≤ C ^ 2 * x ^ 3 := this
            _ ≤ C ^ 2 * x ^ 2 := by gcongr
            _ ≤ _ := by gcongr; linarith
        · have := P.F_le_mul hx.le
          have h3 : |P.F x - P.b * x| ≤ 2 * C * x := by
            rw [abs_le]; constructor <;> nlinarith
          calc _ ≤ 2 * C * x := h3
            _ ≤ 2 * C * x ^ 2 := by gcongr; nlinarith
            _ ≤ _ := by gcongr; nlinarith [sq_nonneg C]
      calc _ ≤ √x * (l1 / δ * ((C ^ 2 + 2 * C) * x ^ 2) * 1 * (Ki / (1 + X ^ 2) ^ 2)) := by gcongr; exact h.hl1
        _ = l1 / δ * (C ^ 2 + 2 * C) * Ki * ((√x * x ^ 2) / (1 + X ^ 2) ^ 2) := by ring
        _ = _ := by rw [q3]
    have t3 : √x * |κ * (Ec1 x * V1 l X / (δ * P.b))| ≤ l1 ^ 2 * C * Ki * δ ^ 2 * ((1 + x) ^ 2 * Real.exp (-(1 * x))) := by
      have hκ0 : 0 < κ := by rw [hκ]; positivity
      have f1 : |Ec1 x| = x * Real.exp (-x) := by unfold Ec1; rw [abs_mul, abs_neg, abs_of_pos hx, abs_of_pos he]
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hκ0, abs_of_pos (mul_pos hδ hb), f1, one_mul]
      have f2 : X * |V1 l X| ≤ Ki := (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (X - 1)]) a2).trans b2
      have f3 : √x ≤ (1 + x) ^ 2 := (sqrt_le_one_add hx.le).trans (by nlinarith)
      have f4 : l ^ 2 ≤ l1 ^ 2 := by have := h.hl1; gcongr
      calc _ = l ^ 2 * P.b * (X * |V1 l X|) * δ ^ 2 * (√x * Real.exp (-x)) := by
            rw [hκ]; nth_rewrite 2 [hxX]; field_simp
        _ ≤ l1 ^ 2 * C * Ki * δ ^ 2 * ((1 + x) ^ 2 * Real.exp (-x)) := by gcongr
    have hs : √x * |rs2 P δ l σ κ m x| ≤ √x * |P.F x * (m x - σ) * (δ * Ec x * wi l X)| +
        √x * |l / δ * (P.b * x - P.F x) * Ec x * wi l X| + √x * |κ * (Ec1 x * V1 l X / (δ * P.b))| := by
      rw [← mul_add, ← mul_add]
      gcongr
      unfold rs2
      refine (abs_sub _ _).trans ?_
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
    simp only
    linarith

/-- the residual is `O(√δ δ^{1/4})` -/
theorem residual (hc : 0 < c) (hC : 1 ≤ C) {Ko Ki l0 l1 M0 : ℝ} (hKo : 1 ≤ Ko) (hKi : 1 ≤ Ki) (hl0 : 0 < l0) (hl01 : l0 ≤ l1)
    (hM0 : 0 ≤ M0) : ∃ K d1, 1 ≤ K ∧ 0 < d1 ∧ d1 ≤ 1 ∧
    ∀ (P : Prof c C) (k δ l σ κ : ℝ) (m : ℝ → ℝ) (h : TP P Ko Ki l0 l1 k δ l), VP P l0 l1 M0 d1 k δ l σ κ m → ∀ W : HH,
      ‖⟪W, Em P k m κ (UA h)⟫‖ ≤ K * (√δ * δ ^ (1/4:ℝ)) * NT P k δ κ m W := by
  obtain ⟨K1, d1, hK1, hd1, hd11, h1⟩ := test_bounds hc hC (l1 := l1) hl0 hM0
  obtain ⟨K2, hK2, h2⟩ := rs1_bound (Ko := Ko) hc hC hKi hl0 hl01 hM0
  obtain ⟨K3, hK3, h3⟩ := rs2_bound (Ko := Ko) hc hC hKi hl0 hl01 hM0
  obtain ⟨K4, hK4, h4⟩ := RA_norm (l0 := l0) (l1 := l1) hc hC hKo hKi
  have hC0 : 0 < C := by linarith
  have hl1 : 0 < l1 := hl0.trans_le hl01
  refine ⟨K1 * K2 + K1 * K3 + 2 * l1 * C * K4, d1, by have : 0 ≤ 2 * l1 * C * K4 := by positivity
                                                      nlinarith, hd1, hd11, fun P k δ l σ κ m h hv W => ?_⟩
  obtain ⟨t0, -, -, t1, t2, t3⟩ := h1 P k δ l σ κ m hv W
  set T := NT P k δ κ m W with hT
  have hδ := h.hδ; have hδ1 := h.hδ1; have hl := h.l_pos; have hb := P.b_pos
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have hκ0 : 0 < κ := by rw [hv.hκ]; positivity
  have hκs : √κ = l * P.b * δ := by rw [hv.hκ, Real.sqrt_sq (by positivity)]
  obtain ⟨G1, g1, g2, g3⟩ := h2 P k δ l σ m h.toTQ hv.hσ hv.hms
  obtain ⟨G2, f1, f2, f3⟩ := h3 P k δ l σ κ m h.toTQ hv.hσ hv.hκ hv.hms
  obtain ⟨r1, r2⟩ := h4 P k δ l h.toTQ
  rw [res_identity h hv.hσ hv.hκ hv.hm W]
  have hd14 : 0 < δ ^ (1/4:ℝ) := by positivity
  have hδs : δ ≤ √δ * δ ^ (1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hδ]
    nth_rewrite 1 [← Real.rpow_one δ]; exact dpow hδ hδ1 (by norm_num)
  have b1 : ‖∫ x in Ioi (0:ℝ), conj (H1.f (HH.p1 W) x) * (rs1 P k δ l σ m x : ℂ)‖ ≤ K1 * K2 * (√δ * δ ^ (1/4:ℝ)) * T := by
    refine int_bound (g := fun x => K1 * √δ * T * G1 x) (fun x hx => ?_) (g1.const_mul _) ?_
    · rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (K1 * √δ * (1 + x / δ) * T) * |rs1 P k δ l σ m x| := by gcongr; exact t1 x hx.le
        _ = K1 * √δ * T * ((1 + x / δ) * |rs1 P k δ l σ m x|) := by ring
        _ ≤ _ := by gcongr; exact g3 x hx
    · rw [integral_const_mul]
      calc _ ≤ K1 * √δ * T * (K2 * δ ^ (1/4:ℝ)) := by gcongr
        _ = _ := by ring
  have b2 : ‖∫ x in Ioi (0:ℝ), conj (H1.f (HH.x W) x) * (rs2 P δ l σ κ m x : ℂ)‖ ≤ K1 * K3 * (√δ * δ ^ (1/4:ℝ)) * T := by
    refine int_bound (g := fun x => K1 / δ * T * G2 x) (fun x hx => ?_) (f1.const_mul _) ?_
    · rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (K1 / δ * √x * T) * |rs2 P δ l σ κ m x| := by gcongr; exact t3 x hx.le
        _ = K1 / δ * T * (√x * |rs2 P δ l σ κ m x|) := by ring
        _ ≤ _ := by gcongr; exact f3 x hx
    · rw [integral_const_mul]
      calc _ ≤ K1 / δ * T * (K3 * δ ^ 2) := by gcongr
        _ = K1 * K3 * δ * T := by field_simp
        _ ≤ _ := by gcongr
  have hk := h.hk
  have b3 : ‖(κ:ℂ) * (⟪H1.d (HH.x W), H1.d (ZA h.toTQ) - H1.toL2 (QB h.toTQ) + H1.d (YA h.toTQ)⟫ + (k:ℂ) ^ 2 * ⟪H1.toL2 (HH.x W), H1.toL2 (ZA h.toTQ + YA h.toTQ)⟫)‖ ≤
      2 * l1 * C * K4 * (√δ * δ ^ (1/4:ℝ)) * T := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0.le]
    have c1 : ‖⟪H1.d (HH.x W), H1.d (ZA h.toTQ) - H1.toL2 (QB h.toTQ) + H1.d (YA h.toTQ)⟫‖ ≤ nk k (HH.x W) * K4 :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (d_le_nk k _) r1 (norm_nonneg _) (nk_nonneg _ _))
    have c2 : ‖(k:ℂ) ^ 2 * ⟪H1.toL2 (HH.x W), H1.toL2 (ZA h.toTQ + YA h.toTQ)⟫‖ ≤ nk k (HH.x W) * K4 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
      calc _ ≤ k ^ 2 * (‖H1.toL2 (HH.x W)‖ * ‖H1.toL2 (ZA h.toTQ + YA h.toTQ)‖) := by gcongr; exact norm_inner_le_norm _ _
        _ = (k * ‖H1.toL2 (HH.x W)‖) * (k * ‖H1.toL2 (ZA h.toTQ + YA h.toTQ)‖) := by ring
        _ ≤ _ := mul_le_mul (L2_le_nk hk _) r2 (by positivity) (nk_nonneg _ _)
    calc _ ≤ κ * (nk k (HH.x W) * K4 + nk k (HH.x W) * K4) := by gcongr; exact (norm_add_le _ _).trans (add_le_add c1 c2)
      _ = 2 * K4 * √κ * (√κ * nk k (HH.x W)) := by nth_rewrite 1 [← Real.mul_self_sqrt hκ0.le]; ring
      _ ≤ 2 * K4 * (l1 * C * δ) * T := by
          rw [hκs] at t2 ⊢
          have := nk_nonneg k (HH.x W)
          have := h.hl1; have := P.b_le
          gcongr
      _ = 2 * l1 * C * K4 * δ * T := by ring
      _ ≤ _ := by gcongr
  refine (norm_add₃_le).trans ?_
  calc _ ≤ K1 * K2 * (√δ * δ ^ (1/4:ℝ)) * T + K1 * K3 * (√δ * δ ^ (1/4:ℝ)) * T + 2 * l1 * C * K4 * (√δ * δ ^ (1/4:ℝ)) * T := by gcongr
    _ = _ := by ring

end

end Tearing
