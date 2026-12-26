import Tearing.Vtx

/-! # Theorem E for constant resistivity: existence and exclusion -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ} (P : Prof c C) {k : ℝ} (hk : 0 < k)

/-- the energy inequality (3.2) with the viscous term added on the left -/
theorem energyV {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) {z : ℂ} {s θ : ℝ} (hs : 0 < s) (hsz : s ≤ z.re) (hθ : 0 < θ) (hθ1 : θ ≤ 1) {U : HV}
    (h : ⟪U, PcV P k η ν z U⟫ = 0) :
    Qr P k (HH.p1 (HV.j U)) + s ^ 2 / k ^ 2 * nk2 k (HH.x (HV.j U)) + (1 - θ) * (s / η * ‖wL P (HV.j U)‖ ^ 2) + ν * s / k ^ 2 * ‖HV.Lx k U‖ ^ 2 ≤
      η / (4 * θ * s) * ‖Vψ P (HV.j U)‖ ^ 2 := by
  have hz : 0 < z.re := hs.trans_le hsz
  have hzz : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set q := Qr P k (HH.p1 (HV.j U)) with hq
  set n := nk2 k (HH.x (HV.j U)) with hn
  set w := wL P (HV.j U) with hw
  set L := HV.Lx k U with hL
  set v := Vψ P (HV.j U) with hv
  have hn0 : 0 ≤ n := nk2_nonneg _ _
  have e0 : (q : ℂ) + ⟪w, (z / η : ℂ) • w + v⟫ + z ^ 2 / k ^ 2 * n + ν * z / k ^ 2 * ⟪L, L⟫ = 0 := by
    rw [inner_PcV, inner_PcOp, Pc, Qs_self, ipk_self, ← wL_apply, ← hL] at h
    exact h
  rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e0
  have e1 : conj z * (q : ℝ) + ((‖z‖ ^ 2 / η * ‖w‖ ^ 2 : ℝ) : ℂ) + conj z * ⟪w, v⟫ + z * ((‖z‖ ^ 2 / k ^ 2 * n : ℝ) : ℂ) + ((‖z‖ ^ 2 * ν / k ^ 2 * ‖L‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have hz' : conj z * z = (‖z‖ : ℂ) ^ 2 := by rw [hzz]; push_cast; rfl
    simp only [Complex.coe_algebraMap] at e0
    push_cast
    linear_combination conj z * e0 + (-(‖w‖ ^ 2 / η + z * n / k ^ 2 + ν * ‖L‖ ^ 2 / k ^ 2) : ℂ) * hz'
  have e2 := congrArg Complex.re e1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal, Complex.conj_re, Complex.zero_re] at e2
  have h2 : -(‖z‖ * (‖w‖ * ‖v‖)) ≤ (conj z * ⟪w, v⟫).re := by
    have : ‖conj z * ⟪w, v⟫‖ ≤ ‖z‖ * (‖w‖ * ‖v‖) := by
      rw [norm_mul, RCLike.norm_conj]; gcongr; exact norm_inner_le_norm _ _
    linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans this)]
  have h3 : ‖z‖ * (‖w‖ * ‖v‖) ≤ θ * (‖z‖ ^ 2 / η * ‖w‖ ^ 2) + η / (4 * θ) * ‖v‖ ^ 2 := by
    have : 0 ≤ (2 * θ * ‖z‖ * ‖w‖ - η * ‖v‖) ^ 2 / (4 * θ * η) := by positivity
    have e : (2 * θ * ‖z‖ * ‖w‖ - η * ‖v‖) ^ 2 / (4 * θ * η) =
      θ * (‖z‖ ^ 2 / η * ‖w‖ ^ 2) + η / (4 * θ) * ‖v‖ ^ 2 - ‖z‖ * (‖w‖ * ‖v‖) := by field_simp; ring
    linarith
  set a := z.re with ha
  have hza : a ≤ ‖z‖ := Complex.re_le_norm z
  have hz2 : a ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
  have hz3 : s ^ 2 ≤ ‖z‖ ^ 2 := le_trans (by gcongr) hz2
  have hz4 : a * s ≤ ‖z‖ ^ 2 := by nlinarith
  have k1 : a * (q + s ^ 2 / k ^ 2 * n + (1 - θ) * (s / η * ‖w‖ ^ 2) + ν * s / k ^ 2 * ‖L‖ ^ 2) ≤ η / (4 * θ) * ‖v‖ ^ 2 := by
    have t1 : a * (s ^ 2 / k ^ 2 * n) ≤ a * (‖z‖ ^ 2 / k ^ 2 * n) := by gcongr
    have t2 : (1 - θ) * ((a * s) / η * ‖w‖ ^ 2) ≤ (1 - θ) * (‖z‖ ^ 2 / η * ‖w‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith); gcongr
    have t3 : ν * (a * s) / k ^ 2 * ‖L‖ ^ 2 ≤ ν * ‖z‖ ^ 2 / k ^ 2 * ‖L‖ ^ 2 := by gcongr
    calc _ = a * q + a * (s ^ 2 / k ^ 2 * n) + (1 - θ) * ((a * s) / η * ‖w‖ ^ 2) + ν * (a * s) / k ^ 2 * ‖L‖ ^ 2 := by ring
      _ ≤ a * q + a * (‖z‖ ^ 2 / k ^ 2 * n) + (1 - θ) * (‖z‖ ^ 2 / η * ‖w‖ ^ 2) + ν * ‖z‖ ^ 2 / k ^ 2 * ‖L‖ ^ 2 := by gcongr
      _ = a * q + a * (‖z‖ ^ 2 / k ^ 2 * n) + ‖z‖ ^ 2 / η * ‖w‖ ^ 2 + ‖z‖ ^ 2 * ν / k ^ 2 * ‖L‖ ^ 2 - θ * (‖z‖ ^ 2 / η * ‖w‖ ^ 2) := by ring
      _ ≤ _ := by linarith
  have k2 : q + s ^ 2 / k ^ 2 * n + (1 - θ) * (s / η * ‖w‖ ^ 2) + ν * s / k ^ 2 * ‖L‖ ^ 2 ≤ η / (4 * θ * a) * ‖v‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hz
    refine k1.trans (le_of_eq ?_)
    field_simp
  refine k2.trans ?_
  gcongr

include hk in
set_option maxHeartbeats 6000000 in
/-- **Theorem E**, constant resistivity: a real eigenvalue `γ ~ γ_V`, and no spectrum with `Re z ≥ (1+ε) γ_V`. -/
theorem ThmE_c (hD : 0 < P.D k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ d0 > 0, ∀ (η ν : ℝ), 0 < η → 0 < ν →
    dV P k η ν ≤ d0 → η * dV P k η ν / ν ≤ d0 →
      (∃ γ : ℝ, (1 - ε) * gV P k η ν ≤ γ ∧ γ ≤ (1 + ε) * gV P k η ν ∧ (γ : ℂ) ∉ (GcV P.F P.V k η ν).resolventSet) ∧
      (∀ z : ℂ, (1 + ε) * gV P k η ν ≤ z.re → z ∈ (GcV P.F P.V k η ν).resolventSet) ∧
      (1 - ε) * gV P k η ν ≤ growth (GcV P.F P.V k η ν) ∧ growth (GcV P.F P.V k η ν) ≤ (1 + ε) * gV P k η ν := by
  have hCv := Cv_pos
  set R0 := P.D k / Cv with hR0
  have hR00 : 0 < R0 := by positivity
  obtain ⟨K1, hK1, h1⟩ := scal_c P hk (Ra := (1 - ε) * R0) (R1 := 2 * R0) (mul_pos (by linarith) hR00) (by positivity)
  obtain ⟨K2, hK2, h2⟩ := vis_c P hk (R1 := 2 * R0) (by positivity)
  obtain ⟨KV, hKV, hV⟩ := Vψ_bd P hk
  set θ := ε / 8 with hθ
  have hθ0 : 0 < θ := by positivity
  set t := min (P.D k * ε / (2 * K1)) (1 / K1) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  set d0 := min (min 1 ((t / 2) ^ 2)) (min (P.D k * ε / (4 * K2)) (min (P.D k * ε / 8) (1 / 8) / (KV ^ 2 / (2 * θ * R0)))) with hd0
  have hd00 : 0 < d0 := lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (div_pos (lt_min (by positivity) (by norm_num)) (by positivity)))
  refine ⟨d0, hd00, fun η ν hη hν g1 g2 => ?_⟩
  have hd := dV_pos P hk hη hν
  have hg := gV_pos P hk hη hν hD
  have eg : ∀ Λ : ℝ, Λ * gV P k η ν = Λ * R0 * η / dV P k η ν := fun Λ => by rw [gV_eq P hk hη hν, ← hR0]; ring
  set δ := dV P k η ν with hδ
  set τ := η * δ / ν with hτ
  have hτ0 : 0 < τ := by positivity
  have hδ1 : δ ≤ 1 := g1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ1 : τ ≤ 1 := g2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsq : ∀ y, 0 ≤ y → y ≤ d0 → √y ≤ t / 2 := fun y _ hy => by
    refine (Real.sqrt_le_sqrt (hy.trans ((min_le_left _ _).trans (min_le_right _ _)))).trans ?_
    rw [Real.sqrt_sq (by positivity)]
  have s1 := hsq δ hd.le g1
  have s2 := hsq τ hτ0.le g2
  have hKt : K1 * (√δ + √τ) ≤ P.D k * ε / 2 := by
    calc _ ≤ K1 * (P.D k * ε / (2 * K1)) := by
          gcongr; linarith [min_le_left (P.D k * ε / (2 * K1)) (1 / K1)]
      _ = _ := by field_simp
  have hKδ : K1 * √δ ≤ 1 := by
    calc _ ≤ K1 * (1 / K1) := by gcongr; linarith [min_le_right (P.D k * ε / (2 * K1)) (1 / K1), hsq δ hd.le g1]
      _ = _ := by field_simp
  -- the energy form of the pencil
  have hform : ∀ R : ℝ, ∀ U W, ⟪W, PcV P k η ν ((R * η / δ : ℝ) : ℂ) U⟫ = ⟪W, Fc P k δ τ R U⟫ + ⟪wL P (HV.j W), Vψ P (HV.j U)⟫ := fun R U W => by
    obtain ⟨q1, q2, q3⟩ := par_V P hk hη hν R
    rw [← hδ] at q1 q2 q3
    rw [PcV_split, Fc_def, ← q2, ← q3, q1]
  -- exclusion
  have hexc : ∀ z : ℂ, (1 + ε) * gV P k η ν ≤ z.re → z ∈ (GcV P.F P.V k η ν).resolventSet := by
    intro z hz
    have hs : 0 < (1 + ε) * gV P k η ν := by positivity
    rw [GcV_resolvent_iff P hk hη hν (hs.trans_le hz)]
    intro U hU
    set R := (1 + ε) * R0 with hR
    have hRp : 0 < R := by positivity
    have hR2 : R ≤ 2 * R0 := by rw [hR]; gcongr; linarith
    have a1 := energyV P hη hν hs hz hθ0 (by linarith) (hU U)
    rw [eg, ← hR] at a1
    obtain ⟨q1, q2, q3⟩ := par_V P hk hη hν R
    rw [← hδ] at q1 q2 q3
    obtain ⟨-, -, b3⟩ := h2 δ hd hδ1 τ R hτ0.le hRp hR2
    have b3 := b3 U
    set N := Nc P k δ τ R (U - HV.p0 U • UV P hk hd hδ1) with hN
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    set p := ‖HV.p0 U‖ with hp
    have hp0 : 0 ≤ p := norm_nonneg _
    rw [Fc_def, EmV_self P k (bdd_const _), Complex.ofReal_re, wq_const, ← q2, ← q3, ← q1] at b3
    set q := Qr P k (HH.p1 (HV.j U)) with hq
    set X := R * η / δ / η * ‖wL P (HV.j U)‖ ^ 2 with hX
    set Y := (R * η / δ) ^ 2 / k ^ 2 * nk2 k (HH.x (HV.j U)) with hY
    set Z := ν * (R * η / δ) / k ^ 2 * ‖HV.Lx k U‖ ^ 2 with hZ
    have hY0 : 0 ≤ Y := by have := nk2_nonneg k (HH.x (HV.j U)); positivity
    have hZ0 : 0 ≤ Z := by positivity
    have hq0 : -(P.D k * p ^ 2) ≤ q := by
      have := Q_split P hk (HH.p1 (HV.j U))
      have h3 := (N0_rad (P := P) hk (le_refl (0:ℝ)) (HV.j U)).1
      change q = -P.D k * p ^ 2 + Qr P k (HH.p1 (HV.j U) - HH.p0 (HV.j U) • P.e k) at this
      linarith
    have hE : p ^ 2 * (P.D k * ε / 2) + 1 / 2 * N ^ 2 ≤ q + X + Y + Z := by
      have e : -P.D k + R * Cv = P.D k * ε := by rw [hR, hR0]; field_simp; ring
      have h3 : K2 * (δ + τ) ≤ P.D k * ε / 2 := by
        have h4 : d0 ≤ P.D k * ε / (4 * K2) := (min_le_right _ _).trans (min_le_left _ _)
        calc _ ≤ K2 * (P.D k * ε / (4 * K2) + P.D k * ε / (4 * K2)) := by gcongr <;> linarith
          _ = _ := by field_simp; ring
      rw [e] at b3
      refine le_trans ?_ b3
      gcongr; linarith
    -- the source term
    have hv : ‖Vψ P (HV.j U)‖ ^ 2 ≤ 2 * KV ^ 2 * (p ^ 2 + N ^ 2) := by
      have h3 := hV (HV.j U)
      have h4 : √(Qr P k (HH.p1 (HV.j U) - HH.p0 (HV.j U) • P.e k)) ≤ N := by
        apply Real.sqrt_le_sqrt
        have hσ0 : 0 ≤ R / δ := by positivity
        have hb := P.b_pos
        obtain ⟨n1, n2, n3, n4, -⟩ := NVv_parts P hk (m := fun _ => R / δ) (fun _ _ => hσ0) (κ := (R / δ) ^ 2 * P.b ^ 2 * δ ^ 5 * τ) (μ := R / δ * (P.b ^ 2 * δ ^ 6))
          (by positivity) (by positivity) (U - HV.p0 U • UV P hk hd hδ1)
        have e0 : HH.p0 (HV.j (U - HV.p0 U • UV P hk hd hδ1)) = 0 := by
          have : HV.p0 (U - HV.p0 U • UV P hk hd hδ1) = 0 := by rw [map_sub, map_smul, UV_p0]; simp
          exact this
        have e1 : HH.p1 (HV.j (U - HV.p0 U • UV P hk hd hδ1)) = HH.p1 (HV.j U) - HH.p0 (HV.j U) • P.e k := by
          rw [map_sub, map_smul, map_sub, map_smul]; rfl
        rw [e0, zero_smul, sub_zero, e1] at n1 ⊢
        linarith
      calc _ ≤ (KV * (p + N)) ^ 2 := by gcongr; exact h3.trans (by gcongr; exact le_rfl)
        _ ≤ _ := by nlinarith [sq_nonneg (p - N), sq_nonneg KV, mul_nonneg (sq_nonneg KV) (sq_nonneg (p - N))]
    set Q := min (P.D k * ε / 8) (1 / 8) with hQ
    have hQ0 : 0 < Q := lt_min (by positivity) (by norm_num)
    have hsrc : η / (4 * θ * (R * η / δ)) * ‖Vψ P (HV.j U)‖ ^ 2 ≤ Q * (p ^ 2 + N ^ 2) := by
      have h3 : δ ≤ Q / (KV ^ 2 / (2 * θ * R0)) := g1.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h3
      calc _ ≤ η / (4 * θ * (R * η / δ)) * (2 * KV ^ 2 * (p ^ 2 + N ^ 2)) := by gcongr
        _ = δ * (KV ^ 2 / (2 * θ * R)) * (p ^ 2 + N ^ 2) := by field_simp; ring
        _ ≤ δ * (KV ^ 2 / (2 * θ * R0)) * (p ^ 2 + N ^ 2) := by gcongr; rw [hR]; nlinarith
        _ ≤ _ := by gcongr
    have hfin : (1 - θ) * (p ^ 2 * (P.D k * ε / 2) + 1 / 2 * N ^ 2) - θ * (P.D k * p ^ 2) ≤ Q * (p ^ 2 + N ^ 2) := by
      have h5 := mul_le_mul_of_nonneg_left hE (show 0 ≤ 1 - θ by linarith)
      have h6 : 0 ≤ θ * (q + P.D k * p ^ 2 + Y + Z) := mul_nonneg hθ0.le (by linarith)
      linarith [a1.trans hsrc]
    have hQ1 : Q ≤ P.D k * ε / 8 := min_le_left _ _
    have hQ2 : Q ≤ 1 / 8 := min_le_right _ _
    have hDe : 0 < P.D k * ε := by positivity
    have c1 : 0 ≤ p ^ 2 * (P.D k * ε) := by positivity
    have c2 : θ * (P.D k * p ^ 2) = p ^ 2 * (P.D k * ε) / 8 := by rw [hθ]; ring
    have c3 : 7 / 8 * (p ^ 2 * (P.D k * ε / 2) + 1 / 2 * N ^ 2) ≤ (1 - θ) * (p ^ 2 * (P.D k * ε / 2) + 1 / 2 * N ^ 2) := by
      refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have c4 : Q * (p ^ 2 + N ^ 2) ≤ P.D k * ε / 8 * p ^ 2 + 1 / 8 * N ^ 2 := by
      rw [mul_add]; gcongr
    have c5 : p ^ 2 * (P.D k * ε) = 0 := le_antisymm (by nlinarith [sq_nonneg N]) c1
    have c6 : N ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg N]) (sq_nonneg N)
    have c7 : p = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 c5).resolve_right hDe.ne')
    have c8 : HV.p0 U = 0 := norm_eq_zero.1 c7
    have hb := P.b_pos
    obtain ⟨d, hd', hco⟩ := NV_coer P hk (σ := R / δ) (κ := (R / δ) ^ 2 * P.b ^ 2 * δ ^ 5 * τ) (μ := R / δ * (P.b ^ 2 * δ ^ 6)) (by positivity) (by positivity) (by positivity)
    have c9 := hco U c8
    rw [c8, zero_smul, sub_zero] at hN
    have c10 : NVv P k (fun _ => R / δ) ((R / δ) ^ 2 * P.b ^ 2 * δ ^ 5 * τ) (R / δ * (P.b ^ 2 * δ ^ 6)) U = N := hN.symm
    rw [c10, c6] at c9
    have c11 : ‖U‖ ^ 2 ≤ 0 := by
      by_contra hcon; push Not at hcon; have := mul_pos hd' hcon; linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm c11 (sq_nonneg _)))
  -- existence
  have hex : ∃ γ : ℝ, (1 - ε) * gV P k η ν ≤ γ ∧ γ ≤ (1 + ε) * gV P k η ν ∧ (γ : ℂ) ∉ (GcV P.F P.V k η ν).resolventSet := by
    have hs1 : 0 < (1 - ε) * gV P k η ν := mul_pos (by linarith) hg
    have par : ∀ s ∈ Icc ((1 - ε) * gV P k η ν) ((1 + ε) * gV P k η ν), ∃ R, (1 - ε) * R0 ≤ R ∧ R ≤ 2 * R0 ∧ s = R * η / δ := by
      intro s hs
      refine ⟨s * δ / η, ?_, ?_, by field_simp⟩
      · have := hs.1; rw [eg] at this
        rw [le_div_iff₀ hη]; rwa [div_le_iff₀ hd] at this
      · have := hs.2; rw [eg] at this
        rw [div_le_iff₀ hη]; rw [le_div_iff₀ hd] at this
        refine this.trans ?_; gcongr; linarith
    have hle : (1 - ε) * gV P k η ν ≤ (1 + ε) * gV P k η ν := by gcongr; linarith
    obtain ⟨s, hs, V, hV0, hV1⟩ := real_zero (fun s : ℝ => PcV P k η ν s) HV.p0 HV.J HV.J_J HV.p0_J (fun s U W => PcV_J P k η ν s U W) hle
      (PcV_cont P k η ν).continuousOn (UV_p0 P hk hd hδ1)
      (fun s hs => by
        obtain ⟨R, r1, r2, rfl⟩ := par s hs
        have hRp : 0 < R := lt_of_lt_of_le (mul_pos (by linarith) hR00) r1
        have hb := P.b_pos
        obtain ⟨d, hd', hco⟩ := NV_coer P hk (σ := R / δ) (κ := (R / δ) ^ 2 * P.b ^ 2 * δ ^ 5 * τ) (μ := R / δ * (P.b ^ 2 * δ ^ 6)) (by positivity) (by positivity) (by positivity)
        have h3 := (h1 δ hd hδ1 τ R hτ0 hτ1 r1 r2 hKδ _ (hform R)).1
        refine ⟨d / 2, by positivity, fun U hU => ?_⟩
        have h4 := h3 U hU
        have h5 : d * ‖U‖ ^ 2 ≤ Nc P k δ τ R U ^ 2 := hco U hU
        linarith)
      (fun U hU hU0 => by
        have h3 := (h1 δ hd hδ1 τ ((1 - ε) * R0) hτ0 hτ1 le_rfl (by nlinarith) hKδ _ (hform _)).2 U hU (by rw [← eg]; exact hU0)
        rw [← eg] at h3
        have e : -P.D k + (1 - ε) * R0 * Cv = -(P.D k * ε) := by rw [hR0]; field_simp; ring
        rw [e] at h3
        have := (abs_le.1 (h3.trans hKt)).2
        have : 0 < P.D k * ε := by positivity
        linarith)
      (fun U hU hU0 => by
        have h3 := (h1 δ hd hδ1 τ ((1 + ε) * R0) hτ0 hτ1 (by nlinarith) (by nlinarith) hKδ _ (hform _)).2 U hU (by rw [← eg]; exact hU0)
        rw [← eg] at h3
        have e : -P.D k + (1 + ε) * R0 * Cv = P.D k * ε := by rw [hR0]; field_simp; ring
        rw [e] at h3
        have := (abs_le.1 (h3.trans hKt)).1
        have : 0 < P.D k * ε := by positivity
        linarith)
    refine ⟨s, hs.1, hs.2, ?_⟩
    rw [GcV_resolvent_iff P hk hη hν (by simpa using hs1.trans_le hs.1)]
    push Not
    exact ⟨V, hV1, hV0⟩
  obtain ⟨γ, c1, c2, c3⟩ := hex
  have hgb := growth_bounds (GcV P.F P.V k η ν) (lt_of_lt_of_le (mul_pos (by linarith) hg) c1) c3 (B := (1 + ε) * gV P k η ν) (fun z hz hz2 => by
    by_contra hcon; push Not at hcon; exact hz2 (hexc z hcon.le))
  exact ⟨⟨γ, c1, c2, c3⟩, hexc, c1.trans hgb.1, hgb.2⟩

end

end Tearing
