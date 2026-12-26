import Tearing.VA2

/-! # The varying-flux trial pair: definition and basic identities -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

theorem hi'_cont {l : ℝ} (hl : 0 < l) : Continuous (hi' l) := continuous_iff_continuousAt.2 fun X => (hi'_deriv hl X).continuousAt
theorem gi_cont {l : ℝ} (hl : 0 < l) : Continuous (gi l) := continuous_iff_continuousAt.2 fun X => (gi_deriv hl X).continuousAt

/-- parameters of the trial pair -/
structure TQ (P : Prof c C) (Ko Ki l0 l1 k δ l : ℝ) : Prop where
  hk : 0 < k
  hk1 : k ≤ 1
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hl0 : 0 < l0
  hl : l0 ≤ l
  hl1 : l ≤ l1
  hKo : 1 ≤ Ko
  hKi : 1 ≤ Ki
  hO : OF P Ko k
  hI : IB Ki l
/-- parameters of the half-line trial pair: `H(λ) = 1/(Dδ)` -/
structure TP (P : Prof c C) (Ko Ki l0 l1 k δ l : ℝ) : Prop extends TQ P Ko Ki l0 l1 k δ l where
  hH : Hd l = 1 / (P.D k * δ)

variable {P : Prof c C} {Ko Ki l0 l1 k δ l : ℝ}

theorem TQ.l_pos (h : TQ P Ko Ki l0 l1 k δ l) : 0 < l := h.hl0.trans_le h.hl

/-- scaled composition -/
theorem scale_deriv {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (δ x : ℝ) :
    HasDerivAt (fun x => f (x / δ)) (f' (x / δ) / δ) x := by
  have := hd_comp (g := fun x => x / δ) (f := f) (h (x / δ)) ((hasDerivAt_id' x).div_const δ)
  refine this.congr_deriv ?_; ring

def gA (δ l x : ℝ) : ℝ := δ * gi l (x / δ) * Ec x
def gA1 (δ l x : ℝ) : ℝ := hi' l (x / δ) * Ec x + δ * gi l (x / δ) * Ec1 x
def gA2 (δ l x : ℝ) : ℝ := l * wi l (x / δ) / δ * Ec x + 2 * hi' l (x / δ) * Ec1 x + δ * gi l (x / δ) * Ec2 x
def zA (P : Prof c C) (δ l x : ℝ) : ℝ := P.rho x * Ec x * Vi l (x / δ) / P.b
def qA (P : Prof c C) (δ l x : ℝ) : ℝ := Ec x * V1 l (x / δ) / (δ * P.b)
def qA' (P : Prof c C) (δ l x : ℝ) : ℝ := Ec1 x * V1 l (x / δ) / (δ * P.b) -
  Ec x * (x / δ * wi l (x / δ)) / (l * δ ^ 2 * P.b)
/-- `y₂' - q` -/
def rA (P : Prof c C) (δ l x : ℝ) : ℝ := (P.rho' x * Ec x + P.rho x * Ec1 x) * Vi l (x / δ) / P.b +
  (P.rho x - 1) * Ec x * V1 l (x / δ) / (δ * P.b)

theorem gA_deriv (hδ : 0 < δ) (hl : 0 < l) (x : ℝ) : HasDerivAt (gA δ l) (gA1 δ l x) x := by
  refine (((scale_deriv (gi_deriv hl) δ x).const_mul δ).fun_mul (Ec_deriv x)).congr_deriv ?_
  unfold gA1; field_simp
theorem gA1_deriv (hδ : 0 < δ) (hl : 0 < l) (x : ℝ) : HasDerivAt (gA1 δ l) (gA2 δ l x) x := by
  refine (((scale_deriv (hi'_deriv hl) δ x).fun_mul (Ec_deriv x)).fun_add
    (((scale_deriv (gi_deriv hl) δ x).const_mul δ).fun_mul (Ec1_deriv x))).congr_deriv ?_
  unfold gA2; field_simp; ring
theorem zA_deriv (hδ : 0 < δ) (hl : 0 < l) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (zA P δ l) (qA P δ l x + rA P δ l x) x := by
  refine ((((P.rho_deriv hx).fun_mul (Ec_deriv x)).fun_mul (scale_deriv (Vi_deriv hl) δ x)).div_const _).congr_deriv ?_
  have := P.b_pos.ne'
  unfold qA rA; field_simp; ring
theorem qA_deriv (hδ : 0 < δ) (hl : 0 < l) (x : ℝ) : HasDerivAt (qA P δ l) (qA' P δ l x) x := by
  refine (((Ec_deriv x).fun_mul (scale_deriv (V1_deriv hl) δ x)).div_const _).congr_deriv ?_
  have := P.b_pos.ne'
  unfold qA'; field_simp; ring

theorem scale_cont {f : ℝ → ℝ} (h : Continuous f) (δ : ℝ) : Continuous fun x => f (x / δ) := h.comp (continuous_id.div_const δ)
theorem gA_cont (hl : 0 < l) (δ : ℝ) : Continuous (gA δ l) :=
  (continuous_const.mul (scale_cont (gi_cont hl) δ)).mul Ec_cont
theorem gA1_cont (hl : 0 < l) (δ : ℝ) : Continuous (gA1 δ l) :=
  ((scale_cont (hi'_cont hl) δ).mul Ec_cont).add ((continuous_const.mul (scale_cont (gi_cont hl) δ)).mul Ec1_cont)
theorem gA2_cont (hl : 0 < l) (δ : ℝ) : Continuous (gA2 δ l) :=
  ((((continuous_const.mul (scale_cont (wi_cont hl) δ)).div_const _).mul Ec_cont).add
    ((continuous_const.mul (scale_cont (hi'_cont hl) δ)).mul Ec1_cont)).add
    ((continuous_const.mul (scale_cont (gi_cont hl) δ)).mul Ec2_cont)
theorem zA_cont (hl : 0 < l) (δ : ℝ) : Continuous (zA P δ l) :=
  ((P.rho_cont.mul Ec_cont).mul (scale_cont (Vi_cont hl) δ)).div_const _
theorem qA_cont (hl : 0 < l) (δ : ℝ) : Continuous (qA P δ l) :=
  (Ec_cont.mul (scale_cont (V1_cont hl) δ)).div_const _
theorem qA'_cont (hl : 0 < l) (δ : ℝ) : Continuous (qA' P δ l) :=
  ((Ec1_cont.mul (scale_cont (V1_cont hl) δ)).div_const _).sub
    ((Ec_cont.mul ((continuous_id.div_const δ).mul (scale_cont (wi_cont hl) δ))).div_const _)
theorem rA_cont (hl : 0 < l) (δ : ℝ) : Continuous (rA P δ l) :=
  ((((P.rho'_cont.mul Ec_cont).add (P.rho_cont.mul Ec1_cont)).mul (scale_cont (Vi_cont hl) δ)).div_const _).add
    ((((P.rho_cont.sub continuous_const).mul Ec_cont).mul (scale_cont (V1_cont hl) δ)).div_const _)

/-- crude pointwise bounds of the layer functions -/
theorem IB.crude {K l : ℝ} (h : IB K l) {X : ℝ} (hX : 0 ≤ X) : |wi l X| ≤ K ∧ |X * wi l X| ≤ K ∧ |V1 l X| ≤ K ∧
    |Vi l X| ≤ 1 + K ∧ |hi' l X| ≤ K ∧ |gi l X| ≤ K := by
  have a1 := h.w_le X hX; have a2 := h.V1_le X hX; have a3 := h.Vs_le X hX; have a4 := h.h_le X hX; have a5 := h.g_le X hX
  have b1 := abs_nonneg (wi l X); have b2 := abs_nonneg (V1 l X); have b3 := abs_nonneg (Vi l X - 1)
  have b4 := abs_nonneg (hi' l X); have b5 := abs_nonneg (gi l X)
  have c1 : (1:ℝ) ≤ (1 + X ^ 2) ^ 2 := by nlinarith [sq_nonneg X, sq_nonneg (X ^ 2)]
  have c2 : X ≤ (1 + X ^ 2) ^ 2 := by nlinarith [sq_nonneg X, sq_nonneg (X ^ 2), sq_nonneg (X - 1)]
  have c3 : (1:ℝ) ≤ (1 + X) ^ 2 := by nlinarith
  refine ⟨by nlinarith, ?_, by nlinarith [sq_nonneg X], ?_, by nlinarith, by nlinarith⟩
  · rw [abs_mul, abs_of_nonneg hX]
    exact (mul_le_mul_of_nonneg_right c2 b1).trans a1
  · have := abs_add_le (Vi l X - 1) 1
    rw [sub_add_cancel, abs_one] at this
    nlinarith

theorem rho_le (P : Prof c C) {x : ℝ} (hx : 0 ≤ x) : |P.rho x| ≤ (1 + Kr c C) * (1 + x) := by
  have := (P.rho_sub x hx).2
  have h2 := abs_add_le (P.rho x - 1) 1
  rw [sub_add_cancel, abs_one] at h2
  have := Kr_pos P; nlinarith

/-- uniform bounds of `y₂` and `y₂' - q` -/
theorem zA_bounds (hc : 0 < c) (hC : 1 ≤ C) (Ki : ℝ) (hKi : 1 ≤ Ki) : ∃ K, 1 ≤ K ∧ ∀ (P : Prof c C) (δ l : ℝ), 0 < δ → δ ≤ 1 →
    IB Ki l → ∀ x > 0, |zA P δ l x| ≤ K * Real.exp (-(1 / 2 * x)) ∧ |rA P δ l x| ≤ K * Real.exp (-(1 / 2 * x)) := by
  have hC0 : 0 < C := by linarith
  have hKr0 : 0 < Kr c C := by unfold Kr; positivity
  set R := 1 + Kr c C with hR
  have hR1 : 1 ≤ R := by linarith
  set K := (32 * R * (1 + Ki) + 16 * R * Ki) / c with hK
  refine ⟨max 1 K, le_max_left _ _, fun P δ l hδ hδ1 h x hx => ?_⟩
  have hb := P.b_pos; have hcb := P.b_ge
  have hX : 0 ≤ x / δ := by positivity
  obtain ⟨-, -, a3, a4, -, -⟩ := h.crude hX
  obtain ⟨e1, e2, -⟩ := Ec_bds hx.le
  have r1 := rho_le P hx.le
  obtain ⟨r2, r2'⟩ := P.rho'_le x hx.le
  have r3 := (P.rho_sub x hx.le).2
  have ep := Real.exp_pos (-(1 / 2 * x))
  have n1 := abs_nonneg (Ec x); have n2 := abs_nonneg (Ec1 x)
  have m1 : |P.rho x * Ec x| ≤ 16 * R * Real.exp (-(1 / 2 * x)) := by
    rw [abs_mul]
    calc _ ≤ (R * (1 + x)) * |Ec x| := by gcongr
      _ = R * ((1 + x) * |Ec x|) := by ring
      _ ≤ R * (16 * Real.exp (-(1 / 2 * x))) := by gcongr
      _ = _ := by ring
  have m2 : |P.rho' x * Ec x + P.rho x * Ec1 x| ≤ 32 * R * Real.exp (-(1 / 2 * x)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have q1 : |P.rho' x| * |Ec x| ≤ R * ((1 + x) * |Ec x|) := by
      calc _ ≤ R * |Ec x| := by gcongr; linarith
        _ ≤ _ := by gcongr; nlinarith
    have q2 : |P.rho x| * |Ec1 x| ≤ R * ((1 + x) * |Ec1 x|) := by
      calc _ ≤ (R * (1 + x)) * |Ec1 x| := by gcongr
        _ = _ := by ring
    have q3 := mul_le_mul_of_nonneg_left e1 (zero_le_one.trans hR1)
    have q4 := mul_le_mul_of_nonneg_left e2 (zero_le_one.trans hR1)
    linarith
  have hbi : 1 / P.b ≤ 1 / c := by gcongr
  constructor
  · unfold zA
    rw [abs_div, abs_mul, abs_of_pos hb]
    calc _ ≤ (16 * R * Real.exp (-(1 / 2 * x))) * (1 + Ki) / c := by gcongr
      _ = 16 * R * (1 + Ki) / c * Real.exp (-(1 / 2 * x)) := by ring
      _ ≤ K * Real.exp (-(1 / 2 * x)) := by
          gcongr; rw [hK]
          have : 0 ≤ 16 * R * Ki := by positivity
          have : 0 ≤ 16 * R * (1 + Ki) := by positivity
          gcongr; linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have s1 : |(P.rho' x * Ec x + P.rho x * Ec1 x) * Vi l (x / δ) / P.b| ≤ 32 * R * (1 + Ki) / c * Real.exp (-(1 / 2 * x)) := by
      rw [abs_div, abs_mul, abs_of_pos hb]
      calc _ ≤ (32 * R * Real.exp (-(1 / 2 * x))) * (1 + Ki) / c := by gcongr
        _ = _ := by ring
    have s2 : |(P.rho x - 1) * Ec x * V1 l (x / δ) / (δ * P.b)| ≤ 16 * R * Ki / c * Real.exp (-(1 / 2 * x)) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos hδ hb)]
      have t1 : x / δ * |V1 l (x / δ)| ≤ Ki := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (h.V1_le _ hX)
        nlinarith [sq_nonneg (x / δ - 1)]
      calc _ ≤ (Kr c C * x) * |Ec x| * |V1 l (x / δ)| / (δ * P.b) := by gcongr
        _ = Kr c C * |Ec x| * (x / δ * |V1 l (x / δ)|) / P.b := by field_simp
        _ ≤ R * ((1 + x) * |Ec x|) * Ki / c := by
            gcongr
            · linarith
            · nlinarith
        _ ≤ R * (16 * Real.exp (-(1 / 2 * x))) * Ki / c := by gcongr
        _ = _ := by ring
    unfold rA
    calc _ ≤ 32 * R * (1 + Ki) / c * Real.exp (-(1 / 2 * x)) + 16 * R * Ki / c * Real.exp (-(1 / 2 * x)) :=
          (abs_add_le _ _).trans (add_le_add s1 s2)
      _ = K * Real.exp (-(1 / 2 * x)) := by rw [hK]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- `L²` membership from one exponential -/
theorem memLp_exp1 {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x > 0, |f x| ≤ B * Real.exp (-(1 / 2 * x))) : MemLp (fun x => (f x : ℂ)) 2 μp ∧
      ∀ g : L2, g =ᵐ[μp] (fun x => (f x : ℂ)) → ‖g‖ ≤ 2 * B := by
  obtain ⟨h1, h2⟩ := memLp_exp2 hf.continuousOn (a1 := 1/2) (a2 := 1) (by norm_num) one_pos hB le_rfl
    (fun x hx => (h x hx).trans (by simp))
  refine ⟨h1, fun g hg => (h2 g hg).trans ?_⟩
  rw [zero_div, add_zero, div_le_iff₀ (by positivity)]
  have : 1 / 2 ≤ √(1/2:ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  nlinarith

theorem mem_all (h : TQ P Ko Ki l0 l1 k δ l) :
    MemLp (fun x => (gA δ l x : ℂ)) 2 μp ∧ MemLp (fun x => (gA1 δ l x : ℂ)) 2 μp ∧ MemLp (fun x => (gA2 δ l x : ℂ)) 2 μp ∧
    MemLp (fun x => (qA P δ l x : ℂ)) 2 μp ∧ MemLp (fun x => (qA' P δ l x : ℂ)) 2 μp := by
  have hl := h.l_pos; have hδ := h.hδ; have hδ1 := h.hδ1; have hb := P.b_pos
  have hKi : 0 ≤ Ki := zero_le_one.trans h.hKi
  have key : ∀ x > 0, |Ec x| ≤ 16 * Real.exp (-(1 / 2 * x)) ∧ |Ec1 x| ≤ 16 * Real.exp (-(1 / 2 * x)) ∧
      |Ec2 x| ≤ 16 * Real.exp (-(1 / 2 * x)) := by
    intro x hx
    obtain ⟨a1, a2, a3⟩ := Ec_bds hx.le
    have b1 := mul_nonneg hx.le (abs_nonneg (Ec x)); have b2 := mul_nonneg hx.le (abs_nonneg (Ec1 x))
    have b3 := mul_nonneg hx.le (abs_nonneg (Ec2 x))
    exact ⟨by linarith, by linarith, by linarith⟩
  have bd : ∀ {u v M : ℝ} {x : ℝ}, 0 ≤ M → |u| ≤ M → |v| ≤ 16 * Real.exp (-(1 / 2 * x)) → |u * v| ≤ (16 * M) * Real.exp (-(1 / 2 * x)) := by
    intro u v M x hM hu hv
    rw [abs_mul]
    calc _ ≤ M * (16 * Real.exp (-(1 / 2 * x))) := mul_le_mul hu hv (abs_nonneg _) hM
      _ = _ := by ring
  have cr := fun (x : ℝ) (hx : x > 0) => h.hI.crude (X := x / δ) (by positivity)
  have g1 : ∀ x > 0, |δ * gi l (x / δ)| ≤ Ki := fun x hx => by
    rw [abs_mul, abs_of_pos hδ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hδ1).trans (cr x hx).2.2.2.2.2
  refine ⟨(memLp_exp1 (gA_cont hl δ) (B := 16 * Ki) (by positivity) fun x hx => bd hKi (g1 x hx) (key x hx).1).1,
    (memLp_exp1 (gA1_cont hl δ) (B := 16 * Ki + 16 * Ki) (by positivity) fun x hx => ?_).1,
    (memLp_exp1 (gA2_cont hl δ) (B := 16 * (l * Ki / δ) + 16 * (2 * Ki) + 16 * Ki) (by positivity) fun x hx => ?_).1,
    (memLp_exp1 (qA_cont hl δ) (B := 16 * (Ki / (δ * P.b))) (by positivity) fun x hx => ?_).1,
    (memLp_exp1 (qA'_cont hl δ) (B := 16 * (Ki / (δ * P.b)) + 16 * (Ki / (l * δ ^ 2 * P.b))) (by positivity) fun x hx => ?_).1⟩
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (bd hKi (cr x hx).2.2.2.2.1 (key x hx).1) (bd hKi (g1 x hx) (key x hx).2.1))
  · rw [add_mul, add_mul]
    refine (abs_add_three _ _ _).trans (add_le_add (add_le_add (bd (by positivity) ?_ (key x hx).1) (bd (by positivity) ?_ (key x hx).2.1))
      (bd hKi (g1 x hx) (key x hx).2.2))
    · rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos hδ]; have := (cr x hx).1; gcongr
    · rw [abs_mul, abs_two]; have := (cr x hx).2.2.2.2.1; gcongr
  · have e : qA P δ l x = V1 l (x / δ) / (δ * P.b) * Ec x := by unfold qA; ring
    rw [e]
    refine bd (by positivity) ?_ (key x hx).1
    rw [abs_div, abs_of_pos (mul_pos hδ hb)]; have := (cr x hx).2.2.1; gcongr
  · have e : qA' P δ l x = V1 l (x / δ) / (δ * P.b) * Ec1 x - (x / δ * wi l (x / δ)) / (l * δ ^ 2 * P.b) * Ec x := by unfold qA'; ring
    rw [e, add_mul]
    refine (abs_sub _ _).trans (add_le_add (bd (by positivity) ?_ (key x hx).2.1) (bd (by positivity) ?_ (key x hx).1))
    · rw [abs_div, abs_of_pos (mul_pos hδ hb)]; have := (cr x hx).2.2.1; gcongr
    · rw [abs_div, abs_of_pos (by positivity : 0 < l * δ ^ 2 * P.b)]; have := (cr x hx).2.1; gcongr

/-! ### the trial pair -/

def GA (h : TQ P Ko Ki l0 l1 k δ l) : H1 :=
  H1.ofR (gA δ l) (gA1 δ l) (gA_cont h.l_pos δ).continuousOn (fun x _ => gA_deriv h.hδ h.l_pos x) (mem_all h).1 (mem_all h).2.1
def GB (h : TQ P Ko Ki l0 l1 k δ l) : H1 :=
  H1.ofR (gA1 δ l) (gA2 δ l) (gA1_cont h.l_pos δ).continuousOn (fun x _ => gA1_deriv h.hδ h.l_pos x) (mem_all h).2.1 (mem_all h).2.2.1
def QB (h : TQ P Ko Ki l0 l1 k δ l) : H1 :=
  H1.ofR (qA P δ l) (qA' P δ l) (qA_cont h.l_pos δ).continuousOn (fun x _ => qA_deriv h.hδ h.l_pos x) (mem_all h).2.2.2.1 (mem_all h).2.2.2.2

theorem zmem (h : TQ P Ko Ki l0 l1 k δ l) : MemLp (fun x => (zA P δ l x : ℂ)) 2 μp ∧
    MemLp (fun x => (rA P δ l x : ℂ)) 2 μp ∧ MemLp (fun x => ((qA P δ l x + rA P δ l x : ℝ) : ℂ)) 2 μp := by
  obtain ⟨K, hK, h1⟩ := zA_bounds P.c_pos P.C_ge Ki h.hKi
  have h2 := h1 P δ l h.hδ h.hδ1 h.hI
  have a1 := (memLp_exp1 (zA_cont (P := P) h.l_pos δ) (zero_le_one.trans hK) fun x hx => (h2 x hx).1).1
  have a2 := (memLp_exp1 (rA_cont (P := P) h.l_pos δ) (zero_le_one.trans hK) fun x hx => (h2 x hx).2).1
  refine ⟨a1, a2, ?_⟩
  have := (mem_all h).2.2.2.1.add a2
  refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).1 this
  simp

def ZA (h : TQ P Ko Ki l0 l1 k δ l) : H1 :=
  H1.ofR (zA P δ l) (fun x => qA P δ l x + rA P δ l x) (zA_cont h.l_pos δ).continuousOn
    (fun x hx => zA_deriv h.hδ h.l_pos hx) (zmem h).1 (zmem h).2.2

theorem y1_deriv (P : Prof c C) {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) : HasDerivAt (y1 P k) (y1' P k x) x := by
  have hF := (P.F_pos hx).ne'
  refine ((nO_deriv P hk hx).fun_div (P.hF x hx) hF).congr_deriv ?_
  unfold y1'; field_simp

theorem y1_contOn (P : Prof c C) {K k : ℝ} (hK : ∀ x, 0 ≤ x → |y1 P k x| ≤ K * x) : ContinuousOn (y1 P k) (Ici 0) := by
  intro x hx
  rcases (mem_Ici.1 hx).eq_or_lt with h | h
  · rw [← h]
    have h0 : y1 P k 0 = 0 := by unfold y1; rw [P.F0, div_zero]
    rw [ContinuousWithinAt, h0]
    refine squeeze_zero_norm' (a := fun x => K * x) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact hK t ht
    · have : Tendsto (fun x : ℝ => K * x) (𝓝 0) (𝓝 (K * 0)) := (continuous_const.mul continuous_id).tendsto _
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  · exact (((nO_cont P k).continuousAt).div P.F_cont.continuousAt (P.F_pos h).ne').continuousWithinAt

theorem y1_mem (h : TQ P Ko Ki l0 l1 k δ l) : ContinuousOn (y1 P k) (Ici 0) ∧ MemLp (fun x => (y1 P k x : ℂ)) 2 μp ∧
    MemLp (fun x => (y1' P k x : ℂ)) 2 μp := by
  obtain ⟨K, hK, h1⟩ := y1_bounds P.c_pos P.C_ge Ko h.hKo
  obtain ⟨a1, a2⟩ := h1 P k h.hk h.hk1 h.hO
  have hk := h.hk; have hc := P.c_pos
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have c1 := y1_contOn P fun x hx => (a1 x hx).1
  refine ⟨c1, (memLp_exp2 (c1.mono Ioi_subset_Ici_self) (a1 := k / 2) (a2 := 1) (by positivity) one_pos hK0 le_rfl
    fun x hx => ((a1 x (le_of_lt hx)).2).trans (by simp)).1, (memLp_exp2 (a1 := c / 2) (a2 := k) ?_ (by positivity) hk hK0
      (by positivity) a2).1⟩
  intro x hx
  have hF := (P.F_pos hx).ne'
  exact ((((nO1_cont P k).continuousAt).div P.F_cont.continuousAt hF).sub
    ((((nO_cont P k).continuousAt).mul P.F1_cont.continuousAt).div (P.F_cont.continuousAt.pow 2) (pow_ne_zero 2 hF))).continuousWithinAt

def YA (h : TQ P Ko Ki l0 l1 k δ l) : H1 :=
  H1.ofR (y1 P k) (y1' P k) (y1_mem h).1 (fun x hx => y1_deriv P h.hk hx) (y1_mem h).2.1 (y1_mem h).2.2

/-- the trial flux `e/D + δ g(x/δ) E(x)` -/
def psA (h : TP P Ko Ki l0 l1 k δ l) : H1 := ((1 / P.D k : ℝ) : ℂ) • P.e k + GA h.toTQ
/-- the trial displacement -/
def xsA (h : TP P Ko Ki l0 l1 k δ l) : H10 := ⟨ZA h.toTQ + YA h.toTQ, by
  rw [mem_H10, H1.f_add, ZA, YA, H1.ofR_f le_rfl, H1.ofR_f le_rfl]
  simp [zA, y1, P.F0, Vi_zero]⟩
/-- the trial pair -/
def UA (h : TP P Ko Ki l0 l1 k δ l) : HH := HH.mk (psA h) (xsA h)

/-- `w = δ E(x) w_λ(x/δ)` exactly -/
theorem wUA (h : TP P Ko Ki l0 l1 k δ l) : ∀ᵐ x ∂μp, wL P (UA h) x = ((δ * Ec x * wi l (x / δ) : ℝ) : ℂ) := by
  filter_upwards [wL_ae P (UA h), ae_μp_pos] with x a hx
  have hx0 : 0 ≤ x := le_of_lt hx
  have hδ := h.hδ.ne'; have hD := h.hO.D_pos.ne'
  have hF := (P.F_pos hx).ne'
  have hb := P.b_pos.ne'
  rw [a, UA, HH.p1_mk, HH.x_mk]
  change H1.f (psA h) x - P.F x * H1.f (ZA h.toTQ + YA h.toTQ) x = _
  rw [psA, H1.f_add, H1.f_smul, H1.f_add, GA, ZA, YA, H1.ofR_f hx0, H1.ofR_f hx0, H1.ofR_f hx0, P.f_e h.hk hx0]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  have r1 := P.F_rho hx0
  have e1 : P.F x * (zA P δ l x + y1 P k x) = x * Ec x * Vi l (x / δ) + nO P k x := by
    unfold zA y1
    rw [mul_add, mul_div_cancel₀ _ hF]
    calc _ = (P.F x * P.rho x) * Ec x * Vi l (x / δ) / P.b + nO P k x := by ring
      _ = _ := by rw [r1]; field_simp
  rw [e1]
  have e2 : gi l (x / δ) = wi l (x / δ) + x / δ * Vi l (x / δ) - x / δ - 1 / (P.D k * δ) := by rw [← h.hH]; rfl
  unfold gA nO
  rw [e2]; field_simp; ring

theorem p0UA (h : TP P Ko Ki l0 l1 k δ l) : HH.p0 (UA h) = ((δ * wi l 0 : ℝ) : ℂ) := by
  rw [HH.p0_apply, UA, HH.p1_mk, psA, H1.f_add, H1.f_smul, GA, H1.ofR_f le_rfl, (P.outer h.hk).e0]
  have hδ := h.hδ.ne'; have hD := h.hO.D_pos.ne'
  unfold gA gi
  rw [zero_div, h.hH, Ec_zero, mul_one, ← Complex.ofReal_add]
  congr 1; simp only [zero_mul]; field_simp; ring

end

end Tearing
