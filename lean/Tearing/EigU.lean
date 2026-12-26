import Tearing.EigT

/-! # The initial eigenvector for the diffusing background: summary -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tearing

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {c C : ℝ}

/-- physical energy `‖ψ‖_k² + ‖φ‖_k²` -/
def ph2 (k : ℝ) (y : H1) (z : H10) : ℝ := nk2 k y + nk2 k (z : H1)

set_option maxHeartbeats 1000000 in
theorem start_vec (hc : 0 < c) (hC : 1 ≤ C) {C1 C2 t0 Cb ε : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (ht0 : 0 < t0) (hCb : 0 < Cb) (hε : 0 < ε) :
    ∃ K d0, 0 < K ∧ 0 < d0 ∧ ∀ (P : Prof c C) (k η : ℝ), 0 < k → 0 < η → k ^ 4 ≤ C1 * η → η ≤ C2 * k ^ 4 → η ≤ d0 * k →
      ∃ (γ : ℝ) (w : H1) (z : H10), 0 < γ ∧ |γ - growth (Gc P.F P.V k η)| ≤ ε * ((k * P.b) ^ (2/3:ℝ) * η ^ (1/3:ℝ)) ∧
        -((η:ℂ) • w) + AO k P.F P.F1 z = (γ:ℂ) • LN k w ∧ BO k P.F P.F1 (LN k w) = (γ:ℂ) • z ∧ 0 < ph2 k (LN k w) z ∧
        NN P k (t0 * k) Cb (LN k w) z ≤ K * k * ph2 k (LN k w) z := by
  have hC0 : 0 < C := by linarith
  obtain ⟨Ko, Ki, l0, hKo, hKi, hl0, hl01, hg⟩ := glue hc hC hC1
  obtain ⟨ε0, hε0, hε16, hD⟩ := Da_c0 hc hC hC1
  set e := min ε0 (ε / 2) with he
  have he0 : 0 < e := lt_min hε0 (by linarith)
  have he16 : e ≤ 1 / 16 := (min_le_left _ _).trans hε16
  obtain ⟨d1, hd1, hD⟩ := hD e he0 (min_le_left _ _)
  set R1 := (C1 * C) ^ (1/3:ℝ) with hR1
  set R2 := (C2 / c) ^ (1/3:ℝ) with hR2
  obtain ⟨K, d2, hK, hd2, hA⟩ := amp_to_NN hc hC (R1 := R1) (R2 := R2) hKo hKi hl0 hl01 ht0 hCb (by positivity) (by positivity)
  obtain ⟨d3, hd3, hg⟩ := hg d2 hd2
  refine ⟨K, min d1 d3, hK, lt_min hd1 hd3, fun P k η hk hη hk4 hη4 hηk => ?_⟩
  obtain ⟨hT, hδ2, -⟩ := hg P k η hk hη hk4 (hηk.trans (by gcongr; exact min_le_right _ _))
  obtain ⟨hS, ⟨γ, g1, g2, g3⟩, a2⟩ := hD P k η hk hη hk4 (hηk.trans (by gcongr; exact min_le_left _ _))
  obtain ⟨w1, w2⟩ := growth_mem (Gc P.F P.V k η) (mul_pos (by linarith) hS) ⟨γ, g1, g2, g3⟩ (fun z hz _ hz2 => absurd (a2 z hz) hz2)
  set s := SD P k η with hs
  set δ := dl P.b k η with hδd
  set l := lam (1 / (P.D k * δ)) with hld
  have hδ := hT.hδ; have hb := P.b_pos; have hbC := P.b_le; have hbc := P.b_ge
  have hγ : 0 < γ := lt_of_lt_of_le (mul_pos (by linarith) hS) g1
  have hsd : s = l * (k * P.b * δ) := rfl
  obtain ⟨e1, e2⟩ := s_scale (l := l) hb hk hη
  rw [← hδd, ← hsd] at e1 e2
  have hδ3 : δ ^ 3 = η / (k * P.b) := dl_cube hb hk hη
  have kδ : k ≤ R1 * δ := cube_le (by positivity) hδ.le (by
    rw [hδ3, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc k ^ 3 * (k * P.b) = k ^ 4 * P.b := by ring
      _ ≤ (C1 * η) * C := by gcongr
      _ = _ := by ring)
  have δk : δ ≤ R2 * k := cube_le (by positivity) hk.le (by
    rw [hδ3, div_le_iff₀ (by positivity)]
    calc η ≤ C2 * k ^ 4 := hη4
      _ = C2 / c * k ^ 3 * (k * c) := by field_simp
      _ ≤ _ := by gcongr)
  -- the eigenvector
  have hγr : 0 < (γ:ℂ).re := by simpa using hγ
  have hγ0 : (γ:ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Gc_resolvent_iff P hk hη hγr] at g3
  push Not at g3
  obtain ⟨U, hU, hU0⟩ := g3
  set z : H10 := ((γ / k : ℝ) : ℂ) • HH.p2 U with hz
  have ez : HH.mk (HH.p1 U) ((k / γ : ℂ) • z) = U := by
    have : (k / γ : ℂ) • z = HH.p2 U := by
      rw [hz, smul_smul]; have : (k / γ : ℂ) * ((γ / k : ℝ) : ℂ) = 1 := by push_cast; field_simp
      rw [this, one_smul]
    rw [this, HH.mk_eta]
  have hgr := (gc_ker P hk hη hγ0 (HH.p1 U, z)).2 (by simp only; rw [ez]; exact hU)
  obtain ⟨w, hw1, hw2⟩ := GcG_inv P hk hgr
  rw [Prod.ext_iff] at hw2
  simp only [Prod.smul_mk] at hw2
  have hτ : γ / s * s = γ := by field_simp
  have hτ1 : |γ / s - 1| ≤ 1 / 2 := by
    rw [div_sub_one hS.ne', abs_div, abs_of_pos hS, div_le_iff₀ hS, abs_le]; constructor <;> nlinarith
  have key := hA P k δ l η s (γ / s) hT hδ2 e1 e2 hτ1 kδ δk U (by rw [hτ]; exact hU) z (by rw [hz, hτ]; rfl)
  refine ⟨γ, w, z, hγ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← gC_eq hb hk hη]
    have hl1 : l ≤ 1 := hT.hl1
    have q0 : 0 < k * P.b * δ := by positivity
    have q1 : s ≤ k * P.b * δ := by rw [hsd]; nlinarith
    have q2 : e * s ≤ ε / 2 * (k * P.b * δ) := by gcongr; exact min_le_right _ _
    rw [abs_le]; constructor <;> nlinarith
  · rw [← hw1]; exact hw2.1.symm
  · rw [← hw1]; exact hw2.2.symm
  · rw [← hw1]; unfold ph2
    have h1 := nk2_nonneg k (HH.p1 U); have h2 := nk2_nonneg k (z:H1)
    by_contra hcon
    have e3 : nk2 k (HH.p1 U) = 0 := by linarith
    have e4 : nk2 k (z:H1) = 0 := by linarith
    have hm : 0 < min 1 (k ^ 2) := lt_min one_pos (by positivity)
    have z1 : ∀ v : H1, nk2 k v = 0 → v = 0 := fun v hv => by
      have := nk2_ge (k := k) v; rw [hv] at this
      have h3 : ‖v‖ ^ 2 ≤ 0 := by by_contra h; push Not at h; nlinarith [mul_pos hm h]
      have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
      exact norm_eq_zero.1 this
    apply hU0; rw [← ez, z1 _ e3, show z = 0 from Subtype.ext (z1 _ e4), smul_zero]; rfl
  · rw [← hw1]
    refine key.trans ?_
    unfold ph2; have := nk2_nonneg k (z:H1)
    gcongr; linarith

end

end Tearing
