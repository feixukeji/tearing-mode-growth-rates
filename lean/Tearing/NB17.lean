import Tearing.NB16

/-! # An unstable mode of the linearization gives an unstable state -/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate ContDiff

namespace Tearing

noncomputable section

/-- a mode `f(x) e^{ikny}` of the linearized system, `f = (u_x, u_y, h_x, h_y)`, with pressure `q`; `c = ikn` -/
structure ModeSys (F F1 : ℝ → ℝ) (ν η : ℝ) (c lam0 : ℂ) (f f' f'' : Fin 4 → ℝ → ℂ) (q q' : ℝ → ℂ) : Prop where
  d1 : ∀ i x, HasDerivAt (f i) (f' i x) x
  d2 : ∀ i x, HasDerivAt (f' i) (f'' i x) x
  m0 : ∀ i, MemLp (f i) 2 volume
  m1 : ∀ i, MemLp (f' i) 2 volume
  m2 : ∀ i, MemLp (f'' i) 2 volume
  dq : ∀ x, HasDerivAt q (q' x) x
  divu : ∀ x, f' 0 x + c * f 1 x = 0
  divh : ∀ x, f' 2 x + c * f 3 x = 0
  e0 : ∀ x, lam0 * f 0 x = -q' x - (F x * (f' 3 x - c * f 2 x) + F1 x * f 3 x) + ν * (f'' 0 x + c ^ 2 * f 0 x)
  e1 : ∀ x, lam0 * f 1 x = -(c * q x) + F1 x * f 2 x + ν * (f'' 1 x + c ^ 2 * f 1 x)
  e2 : ∀ x, lam0 * f 2 x = c * (F x * f 0 x) + η * (f'' 2 x + c ^ 2 * f 2 x)
  e3 : ∀ x, lam0 * f 3 x = -(F1 x * f 0 x + F x * f' 0 x) + η * (f'' 3 x + c ^ 2 * f 3 x)

variable {k : ℝ}

theorem P0_fix {W : H4} (h1 : ∀ᵐ p ∂μZ, (zx p : ℂ) * W 0 p + (zy k p : ℂ) * W 1 p = 0) (h2 : ∀ᵐ p ∂μZ, (zx p : ℂ) * W 2 p + (zy k p : ℂ) * W 3 p = 0) : P0 k W = W := by
  have a := P0_h (k := k) (g := W) h2
  have b := P0_h (k := k) (g := ![W 0, W 1, W 0, W 1]) h1
  funext i
  fin_cases i
  · exact b.1
  · exact b.2
  · exact a.1
  · exact a.2

theorem res_lb {lam0 : ℂ} {ν L c0 : ℝ} (h1 : c0 ≤ lam0.re) (h2 : c0 ≤ ν) (hL : 1 ≤ L) (hc : 0 ≤ c0) : c0 * L ≤ ‖lam0 + ν * (L - 1)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  have : (lam0 + ν * (L - 1)).re = lam0.re + ν * (L - 1) := by
    rw [Complex.add_re, Complex.re_ofReal_mul]; simp
  rw [this]; nlinarith

/-- pointwise algebra behind the projection -/
theorem proj_alg {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) {m U0 U1 g0 g1 Q1 Q2 : ℂ} (e0 : m * U0 = -Q1 + g0) (e1 : m * U1 = -Q2 + g1) (eq : (y:ℂ) * Q1 = x * Q2)
    (d : (x:ℂ) * U0 + y * U1 = 0) :
    m * U0 = ((1 - x ^ 2 / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * g0 + ((-(x * y / (x ^ 2 + y ^ 2)) : ℝ) : ℂ) * g1 ∧
    m * U1 = ((-(x * y / (x ^ 2 + y ^ 2)) : ℝ) : ℂ) * g0 + ((1 - y ^ 2 / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * g1 := by
  have h' : (x:ℂ) ^ 2 + (y:ℂ) ^ 2 ≠ 0 := by exact_mod_cast h
  push_cast
  constructor
  · field_simp
    linear_combination ((y:ℂ) ^ 2) * e0 - (x * y : ℂ) * e1 - (y:ℂ) * eq + (x * m : ℂ) * d
  · field_simp
    linear_combination ((x:ℂ) ^ 2) * e1 - (x * y : ℂ) * e0 + (x:ℂ) * eq + (y * m : ℂ) * d

variable {F F1 F2 F3 : ℝ → ℝ} {ν η : ℝ} {n : ℤ} {lam0 : ℂ} {f f' f'' : Fin 4 → ℝ → ℂ} {q q' : ℝ → ℂ}

/-- transform of a linear combination -/
theorem emF_five {A B C D E : ℝ → ℂ} (hA : MemLp A 2 volume) (hB : MemLp B 2 volume) (hC : MemLp C 2 volume) (hD : MemLp D 2 volume) (hE : MemLp E 2 volume) (a b c d e : ℂ) :
    ∀ᵐ p ∂μZ, emF n (fun x => a * A x + (b * B x + (c * C x + (d * D x + e * E x)))) p =
      a * emF n A p + (b * emF n B p + (c * emF n C p + (d * emF n D p + e * emF n E p))) := by
  have t4 := (hD.const_mul d).add (hE.const_mul e)
  have t3 := (hC.const_mul c).add t4
  have t2 := (hB.const_mul b).add t3
  have a1 := emF_add (n := n) (hA.const_mul a) t2
  have a2 := emF_add (n := n) (hB.const_mul b) t3
  have a3 := emF_add (n := n) (hC.const_mul c) t4
  have a4 := emF_add (n := n) (hD.const_mul d) (hE.const_mul e)
  have h : emF n (fun x => a * A x + (b * B x + (c * C x + (d * D x + e * E x)))) = a • emF n A + (b • emF n B + (c • emF n C + (d • emF n D + e • emF n E))) := by
    refine a1.trans ?_
    rw [emF_smul _ hA]; congr 1
    refine a2.trans ?_
    rw [emF_smul _ hB]; congr 1
    refine a3.trans ?_
    rw [emF_smul _ hC]; congr 1
    refine a4.trans ?_
    rw [emF_smul _ hD, emF_smul _ hE]
  rw [h]
  filter_upwards [Lp.coeFn_add (a • emF n A) (b • emF n B + (c • emF n C + (d • emF n D + e • emF n E))), Lp.coeFn_add (b • emF n B) (c • emF n C + (d • emF n D + e • emF n E)),
    Lp.coeFn_add (c • emF n C) (d • emF n D + e • emF n E), Lp.coeFn_add (d • emF n D) (e • emF n E), Lp.coeFn_smul a (emF n A), Lp.coeFn_smul b (emF n B),
    Lp.coeFn_smul c (emF n C), Lp.coeFn_smul d (emF n D), Lp.coeFn_smul e (emF n E)] with p b1 b2 b3 b4 c1 c2 c3 c4 c5
  rw [b1, Pi.add_apply, b2, Pi.add_apply, b3, Pi.add_apply, b4, Pi.add_apply, c1, c2, c3, c4, c5]; rfl

theorem emF_ae_smul {f : ℝ → ℂ} (a : ℂ) (hf : MemLp f 2 volume) : ∀ᵐ p ∂μZ, emF n (fun x => a * f x) p = a * emF n f p := by
  rw [emF_smul a hf]; exact Lp.coeFn_smul _ _

/-- `-ν (f'' + c² f)` on the Fourier side -/
theorem emF_two {f f' f'' : ℝ → ℂ} (d1 : ∀ x, HasDerivAt f (f' x) x) (d2 : ∀ x, HasDerivAt f' (f'' x) x) (m0 : MemLp f 2 volume) (m1 : MemLp f' 2 volume) (m2 : MemLp f'' 2 volume) (a : ℂ) :
    ∀ᵐ p ∂μZ, a * emF n f'' p + (a * (((k * n : ℝ) : ℂ) * Complex.I) ^ 2) * emF n f p = -(a * ((La k p : ℂ) - 1) * emF n f p) := by
  filter_upwards [emF_dx (n := n) d1 m0 m1, emF_dx (n := n) d2 m1 m2, emF_dy (k := k) (n := n) f] with p b1 b2 b3
  have hL : (La k p : ℂ) = 1 + (zx p : ℂ) ^ 2 + (zy k p : ℂ) ^ 2 := by rw [La_zz]; push_cast; ring
  rw [b2, b1, hL]
  linear_combination (a * (((k * n : ℝ) : ℂ) * Complex.I + (zy k p : ℂ) * Complex.I)) * b3 + (a * ((zx p : ℂ) ^ 2 + (zy k p : ℂ) ^ 2) * emF n f p) * Complex.I_sq

theorem ModeSys.dv {c : ℂ} (hc : c = ((k * n : ℝ) : ℂ) * Complex.I) {g g' j : ℝ → ℂ} (d : ∀ x, HasDerivAt g (g' x) x) (mg : MemLp g 2 volume) (mg' : MemLp g' 2 volume) (mj : MemLp j 2 volume)
    (h : ∀ x, g' x + c * j x = 0) : ∀ᵐ p ∂μZ, (zx p : ℂ) * emF n g p + zy k p * emF n j p = 0 := by
  have e : (fun x => c * j x) = fun x => (-1) * g' x := by funext x; linear_combination h x
  have a := emF_ae_smul (n := n) c mj
  rw [e] at a
  filter_upwards [emF_dx (n := n) d mg mg', emF_dy (k := k) (n := n) j, a, emF_ae_smul (n := n) (-1) mg'] with p b1 b2 b3 b4
  rw [b4, b1, hc, b2] at b3
  linear_combination Complex.I * b3 + ((zx p : ℂ) * emF n g p + zy k p * emF n j p) * Complex.I_sq

theorem emF_zero : ∀ᵐ p ∂μZ, emF n (fun _ => (0:ℂ)) p = 0 := by
  have h : MemLp (fun _ : ℝ => (0:ℂ)) 2 volume := MemLp.zero
  filter_upwards [emF_ae_smul (n := n) 0 h] with p b
  simpa using b

theorem ModeSys.curl {c : ℂ} (hc : c = ((k * n : ℝ) : ℂ) * Complex.I) (d : ∀ x, HasDerivAt q (q' x) x) (m1 : MemLp q' 2 volume) (m2 : MemLp (fun x => c * q x) 2 volume) :
    ∀ᵐ p ∂μZ, (zy k p : ℂ) * emF n q' p = zx p * emF n (fun x => c * q x) p := by
  rcases eq_or_ne c 0 with hc0 | hc0
  · have e : (fun x => c * q x) = fun _ => (0:ℂ) := by funext x; rw [hc0, zero_mul]
    rw [e]
    filter_upwards [emF_dy (k := k) (n := n) q', emF_zero (n := n)] with p b1 b2
    rw [← hc, hc0, zero_mul] at b1
    have b1' : (zy k p : ℂ) * emF n q' p * Complex.I = 0 := by rw [b1]; ring
    rw [b2, mul_zero, (mul_eq_zero.1 b1').resolve_right Complex.I_ne_zero]
  · have mq : MemLp q 2 volume := by
      have := m2.const_mul c⁻¹
      have e : (fun x => c⁻¹ * (c * q x)) = q := by funext x; rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      rwa [e] at this
    filter_upwards [emF_dx (n := n) d mq m1, emF_dy (k := k) (n := n) q, emF_ae_smul (n := n) c mq] with p b1 b2 b3
    rw [b1, b3, hc, b2]; ring

/-- the system on the Fourier side -/
theorem ModeSys.fourier (h1 : C2b F F1 F2) (M : ModeSys F F1 ν η (((k * n : ℝ) : ℂ) * Complex.I) lam0 f f' f'' q q') :
    ∃ Q1 Q2 : LG, ∀ᵐ p ∂μZ,
      (lam0 + ν * (La k p - 1)) * emF n (f 0) p = -Q1 p + (-((zx p : ℂ) * Complex.I * emF n (fun x => F x * f 3 x) p) + (zy k p : ℂ) * Complex.I * emF n (fun x => F x * f 2 x) p) ∧
      (lam0 + ν * (La k p - 1)) * emF n (f 1) p = -Q2 p + emF n (fun x => F1 x * f 2 x) p ∧
      (zy k p : ℂ) * Q1 p = zx p * Q2 p ∧ (zx p : ℂ) * emF n (f 0) p + zy k p * emF n (f 1) p = 0 ∧ (zx p : ℂ) * emF n (f 2) p + zy k p * emF n (f 3) p = 0 ∧
      (lam0 + η * (La k p - 1)) * emF n (f 2) p = (zy k p : ℂ) * Complex.I * emF n (fun x => F x * f 0 x) p ∧
      (lam0 + η * (La k p - 1)) * emF n (f 3) p = -((zx p : ℂ) * Complex.I * emF n (fun x => F x * f 0 x) p) := by
  set c : ℂ := ((k * n : ℝ) : ℂ) * Complex.I with hc
  have mF := fun i => h1.h0.mul_L2 (M.m0 i)
  have mF1 := fun i => h1.h1.mul_L2 (M.m0 i)
  have mFd := fun i => h1.h0.mul_L2 (M.m1 i)
  have dF : ∀ i x, HasDerivAt (fun x => (F x : ℂ) * f i x) ((F1 x : ℂ) * f i x + F x * f' i x) x := fun i x => (h1.d1 x).ofReal_comp.mul (M.d1 i x)
  have mdF : ∀ i, MemLp (fun x => (F1 x : ℂ) * f i x + F x * f' i x) 2 volume := fun i => (mF1 i).add (mFd i)
  have mz : MemLp (fun _ : ℝ => (0:ℂ)) 2 volume := MemLp.zero
  have mm := fun (a : ℂ) i => (M.m0 i).const_mul a
  have mm2 := fun (a : ℂ) i => (M.m2 i).const_mul a
  have tF := fun i => emF_dx (n := n) (dF i) (mF i) (mdF i)
  have ty := fun g : ℝ → ℂ => emF_dy (k := k) (n := n) g
  have tw := fun i a => emF_two (k := k) (n := n) (M.d1 i) (M.d2 i) (M.m0 i) (M.m1 i) (M.m2 i) a
  -- pressure
  have eq1 : q' = fun x => (-lam0) * f 0 x + ((-1) * ((F1 x : ℂ) * f 3 x + F x * f' 3 x) + (c * ((F x : ℂ) * f 2 x) + ((ν:ℂ) * f'' 0 x + (ν * c ^ 2) * f 0 x))) := by
    funext x; linear_combination M.e0 x
  have eq2 : (fun x => c * q x) = fun x => (-lam0) * f 1 x + (0 * f 1 x + (1 * ((F1 x : ℂ) * f 2 x) + ((ν:ℂ) * f'' 1 x + (ν * c ^ 2) * f 1 x))) := by
    funext x; linear_combination M.e1 x
  have mq1 : MemLp q' 2 volume := by rw [eq1]; exact (mm (-lam0) 0).add (((mdF 3).const_mul (-1)).add (((mF 2).const_mul c).add ((mm2 ν 0).add (mm (ν * c ^ 2) 0))))
  have mq2 : MemLp (fun x => c * q x) 2 volume := by rw [eq2]; exact (mm (-lam0) 1).add ((mm 0 1).add (((mF1 2).const_mul 1).add ((mm2 ν 1).add (mm (ν * c ^ 2) 1))))
  have w0 := emF_five (n := n) (M.m0 0) (mdF 3) (mF 2) (M.m2 0) (M.m0 0) (-lam0) (-1) c ν (ν * c ^ 2)
  have w1 := emF_five (n := n) (M.m0 1) (M.m0 1) (mF1 2) (M.m2 1) (M.m0 1) (-lam0) 0 1 ν (ν * c ^ 2)
  have w2 := emF_five (n := n) (M.m0 2) (M.m0 2) (mF 0) (M.m2 2) (M.m0 2) (-lam0) 0 c η (η * c ^ 2)
  have w3 := emF_five (n := n) (M.m0 3) (mdF 0) (mF 0) (M.m2 3) (M.m0 3) (-lam0) (-1) 0 η (η * c ^ 2)
  have eq3 : (fun x => (-lam0) * f 2 x + (0 * f 2 x + (c * ((F x : ℂ) * f 0 x) + ((η:ℂ) * f'' 2 x + (η * c ^ 2) * f 2 x)))) = fun _ => (0:ℂ) := by
    funext x; linear_combination -M.e2 x
  have eq4 : (fun x => (-lam0) * f 3 x + ((-1) * ((F1 x : ℂ) * f 0 x + F x * f' 0 x) + (0 * ((F x : ℂ) * f 0 x) + ((η:ℂ) * f'' 3 x + (η * c ^ 2) * f 3 x)))) = fun _ => (0:ℂ) := by
    funext x; linear_combination -M.e3 x
  refine ⟨emF n q', emF n (fun x => c * q x), ?_⟩
  filter_upwards [w0, w1, w2, w3, ModeSys.curl hc M.dq mq1 mq2, ModeSys.dv hc (M.d1 0) (M.m0 0) (M.m1 0) (M.m0 1) M.divu, ModeSys.dv hc (M.d1 2) (M.m0 2) (M.m1 2) (M.m0 3) M.divh,
    tF 3, tF 0, ty (fun x => F x * f 2 x), ty (fun x => F x * f 0 x), tw 0 ν, tw 1 ν, tw 2 η, tw 3 η, emF_zero (n := n)] with p a0 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 c0 c1 c2 c3 z
  have a0 := (congrArg (fun g => (emF n g : ℝ × ℤ → ℂ) p) eq1).trans a0
  have a1 := (congrArg (fun g => (emF n g : ℝ × ℤ → ℂ) p) eq2).trans a1
  have a2 := (congrArg (fun g => (emF n g : ℝ × ℤ → ℂ) p) eq3).symm.trans a2
  have a3 := (congrArg (fun g => (emF n g : ℝ × ℤ → ℂ) p) eq4).symm.trans a3
  beta_reduce at a0 a1 a2 a3
  refine ⟨?_, ?_, a4, a5, a6, ?_, ?_⟩
  · rw [a0, b1]; linear_combination c0 + b3
  · rw [a1]; linear_combination c1
  · rw [z] at a2; linear_combination a2 + c2 + b4
  · rw [z, b2] at a3; linear_combination a3 + c3

end

end Tearing
