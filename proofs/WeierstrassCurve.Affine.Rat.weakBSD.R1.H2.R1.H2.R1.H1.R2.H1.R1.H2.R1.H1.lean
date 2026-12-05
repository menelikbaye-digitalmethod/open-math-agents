import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Finiteness of geometric `p`-torsion `E[p](ℚ̄)` for an elliptic curve `E` over `ℚ`.

We represent elements of the coordinate ring `ℚ[X][Y] / (Y² + (a₁ X + a₃) Y - (X³ + a₂ X² + a₄ X + a₆))`
explicitly as pairs `(p, q) : ℚ[X] × ℚ[X]` with multiplicative norm `N(p, q) ∈ ℚ[X]`, which is
nonzero for `(p, q) ≠ 0` by parity of polynomial degrees. Along the real branch
`P(t) = (t⁻², y₁(t))` as `t → 0⁺`, induction gives `t² x(m • P(t)) → m⁻²` and
`t³ y(m • P(t)) → -m⁻³`. This forces the chord denominators in the generic rational formulas for
`m • P` to be nonzero in the coordinate ring, yielding a nonzero `D_p` such that every `p`-torsion
point vanishes on `D_p` and hence has `x`-coordinate among the finitely many roots of `N(D_p)`.
-/

namespace OMA.EllipticTorsionFinite

open Polynomial Filter WeierstrassCurve.Affine
open scoped Topology Classical

private lemma bc_a₁ (E : WeierstrassCurve.Affine ℚ) (K : Type*) [CommRing K] [Algebra ℚ K] :
    (E.baseChange K).a₁ = algebraMap ℚ K E.a₁ := rfl

private lemma bc_a₂ (E : WeierstrassCurve.Affine ℚ) (K : Type*) [CommRing K] [Algebra ℚ K] :
    (E.baseChange K).a₂ = algebraMap ℚ K E.a₂ := rfl

private lemma bc_a₃ (E : WeierstrassCurve.Affine ℚ) (K : Type*) [CommRing K] [Algebra ℚ K] :
    (E.baseChange K).a₃ = algebraMap ℚ K E.a₃ := rfl

private lemma bc_a₄ (E : WeierstrassCurve.Affine ℚ) (K : Type*) [CommRing K] [Algebra ℚ K] :
    (E.baseChange K).a₄ = algebraMap ℚ K E.a₄ := rfl

private lemma bc_a₆ (E : WeierstrassCurve.Affine ℚ) (K : Type*) [CommRing K] [Algebra ℚ K] :
    (E.baseChange K).a₆ = algebraMap ℚ K E.a₆ := rfl

private noncomputable def LPoly (E : WeierstrassCurve.Affine ℚ) : ℚ[X] :=
  C E.a₁ * X + C E.a₃

private noncomputable def FPoly (E : WeierstrassCurve.Affine ℚ) : ℚ[X] :=
  X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆

private structure Coord (E : WeierstrassCurve.Affine ℚ) where
  p : ℚ[X]
  q : ℚ[X]

namespace Coord

variable {E : WeierstrassCurve.Affine ℚ}

private noncomputable def zero : Coord E := ⟨0, 0⟩
private noncomputable def one : Coord E := ⟨1, 0⟩
private noncomputable def ofPoly (r : ℚ[X]) : Coord E := ⟨r, 0⟩
private noncomputable def ofRat (c : ℚ) : Coord E := ⟨C c, 0⟩
private noncomputable def XElem : Coord E := ⟨X, 0⟩
private noncomputable def YElem : Coord E := ⟨0, 1⟩

private noncomputable def add (u v : Coord E) : Coord E :=
  ⟨u.p + v.p, u.q + v.q⟩

private noncomputable def neg (u : Coord E) : Coord E :=
  ⟨-u.p, -u.q⟩

private noncomputable def sub (u v : Coord E) : Coord E :=
  ⟨u.p - v.p, u.q - v.q⟩

private noncomputable def mul (u v : Coord E) : Coord E :=
  ⟨u.p * v.p + u.q * v.q * FPoly E,
    u.p * v.q + u.q * v.p - u.q * v.q * LPoly E⟩

private noncomputable def sq (u : Coord E) : Coord E := mul u u

private noncomputable def norm (u : Coord E) : ℚ[X] :=
  u.p ^ 2 - u.p * u.q * LPoly E - u.q ^ 2 * FPoly E

private lemma ext_iff {u v : Coord E} : u = v ↔ u.p = v.p ∧ u.q = v.q := by
  cases u; cases v; simp

private lemma norm_mul (u v : Coord E) :
    (mul u v).norm = u.norm * v.norm := by
  simp only [mul, norm]
  ring

private lemma discPoly_natDegree :
    (4 * FPoly E + (LPoly E) ^ 2).natDegree = 3 ∧
      (4 * FPoly E + (LPoly E) ^ 2) ≠ 0 := by
  set G : ℚ[X] := 4 * FPoly E + (LPoly E) ^ 2
  have hG : G = C 4 * X ^ 3 + C (4 * E.a₂ + E.a₁ ^ 2) * X ^ 2 +
      C (4 * E.a₄ + 2 * E.a₁ * E.a₃) * X + C (4 * E.a₆ + E.a₃ ^ 2) := by
    simp only [G, FPoly, LPoly, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hcoeff3 : G.coeff 3 = 4 := by
    rw [hG]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hne : G ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hcoeff3
    norm_num at hcoeff3
  have hle : G.natDegree ≤ 3 := by
    rw [hG]
    compute_degree!
  have hge : 3 ≤ G.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff3]; norm_num)
  exact ⟨le_antisymm hle hge, hne⟩

private lemma norm_ne_zero {u : Coord E} (hu : u ≠ zero) : u.norm ≠ 0 := by
  intro h0
  have h4 : (2 * u.p - u.q * LPoly E) ^ 2 = u.q ^ 2 * (4 * FPoly E + (LPoly E) ^ 2) := by
    have : 4 * u.norm = 0 := by rw [h0, mul_zero]
    simp only [norm] at this
    linear_combination this
  have hq0 : u.q = 0 := by
    by_contra hq
    obtain ⟨hdegG, hGne⟩ := discPoly_natDegree (E := E)
    have hq2ne : u.q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    have hrhs_ne : u.q ^ 2 * (4 * FPoly E + (LPoly E) ^ 2) ≠ 0 := mul_ne_zero hq2ne hGne
    have hlhs_ne : 2 * u.p - u.q * LPoly E ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num)] at h4
      exact hrhs_ne h4.symm
    have hdegL : ((2 * u.p - u.q * LPoly E) ^ 2).natDegree =
        2 * (2 * u.p - u.q * LPoly E).natDegree := natDegree_pow _ 2
    have hdegR : (u.q ^ 2 * (4 * FPoly E + (LPoly E) ^ 2)).natDegree =
        2 * u.q.natDegree + 3 := by
      rw [natDegree_mul hq2ne hGne, natDegree_pow, hdegG]
    rw [h4] at hdegL
    omega
  have hp0 : u.p = 0 := by
    rw [hq0] at h4
    simp only [zero_mul, sub_zero, zero_pow (by norm_num : 2 ≠ 0)] at h4
    have h2p : 2 * u.p = 0 := eq_zero_of_pow_eq_zero h4
    have h2 : (2 : ℚ[X]) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h2p).resolve_left h2
  exact hu (ext_iff.mpr ⟨hp0, hq0⟩)

private lemma mul_ne_zero' {u v : Coord E} (hu : u ≠ zero) (hv : v ≠ zero) :
    mul u v ≠ zero := by
  intro h
  have hnm : (mul u v).norm = 0 := by simp [h, zero, norm]
  rw [norm_mul] at hnm
  exact mul_ne_zero (norm_ne_zero hu) (norm_ne_zero hv) hnm

private noncomputable def eval {K : Type*} [Field K] [Algebra ℚ K]
    (x y : K) (u : Coord E) : K :=
  aeval x u.p + aeval x u.q * y

private lemma eval_add {K : Type*} [Field K] [Algebra ℚ K] (x y : K) (u v : Coord E) :
    eval x y (add u v) = eval x y u + eval x y v := by
  simp only [eval, add, map_add]
  ring

private lemma eval_neg {K : Type*} [Field K] [Algebra ℚ K] (x y : K) (u : Coord E) :
    eval x y (neg u) = -eval x y u := by
  simp only [eval, neg, map_neg]
  ring

private lemma eval_sub {K : Type*} [Field K] [Algebra ℚ K] (x y : K) (u v : Coord E) :
    eval x y (sub u v) = eval x y u - eval x y v := by
  simp only [eval, sub, map_sub]
  ring

private lemma eval_ofPoly {K : Type*} [Field K] [Algebra ℚ K] (x y : K) (r : ℚ[X]) :
    eval x y (ofPoly (E := E) r) = aeval x r := by
  simp [eval, ofPoly]

private lemma eval_ofRat {K : Type*} [Field K] [Algebra ℚ K] (x y : K) (c : ℚ) :
    eval x y (ofRat (E := E) c) = algebraMap ℚ K c := by
  simp [eval, ofRat]

private lemma eval_one {K : Type*} [Field K] [Algebra ℚ K] (x y : K) :
    eval x y (one (E := E)) = 1 := by
  simp [eval, one]

private lemma eval_XElem {K : Type*} [Field K] [Algebra ℚ K] (x y : K) :
    eval x y (XElem (E := E)) = x := by
  simp [eval, XElem]

private lemma eval_YElem {K : Type*} [Field K] [Algebra ℚ K] (x y : K) :
    eval x y (YElem (E := E)) = y := by
  simp [eval, YElem]

private lemma equation_poly {K : Type*} [Field K] [Algebra ℚ K] {x y : K}
    (heq : (E.baseChange K).Equation x y) :
    y ^ 2 + aeval x (LPoly E) * y = aeval x (FPoly E) := by
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [LPoly, FPoly, map_add, map_mul, map_pow, aeval_C, aeval_X,
    bc_a₁, bc_a₂, bc_a₃, bc_a₄, bc_a₆] at heq ⊢
  linear_combination heq

private lemma eval_mul {K : Type*} [Field K] [Algebra ℚ K] {x y : K}
    (heq : (E.baseChange K).Equation x y) (u v : Coord E) :
    eval x y (mul u v) = eval x y u * eval x y v := by
  have hy := equation_poly heq
  simp only [eval, mul, map_add, map_sub, map_mul]
  linear_combination -(aeval x u.q * aeval x v.q) * hy

private lemma eval_sq {K : Type*} [Field K] [Algebra ℚ K] {x y : K}
    (heq : (E.baseChange K).Equation x y) (u : Coord E) :
    eval x y (sq u) = (eval x y u) ^ 2 := by
  rw [sq, eval_mul heq, _root_.sq]

private lemma eval_eq_zero_imp_norm_eq_zero {K : Type*} [Field K] [Algebra ℚ K] {x y : K}
    (heq : (E.baseChange K).Equation x y) {u : Coord E} (hu : eval x y u = 0) :
    aeval x u.norm = 0 := by
  have hy := equation_poly heq
  have hmul : eval x y u * (aeval x u.p - aeval x u.q * aeval x (LPoly E) - aeval x u.q * y) =
      aeval x u.norm := by
    simp only [eval, norm, map_sub, map_mul, map_pow]
    linear_combination -(aeval x u.q ^ 2) * hy
  rw [hu, zero_mul] at hmul
  exact hmul.symm

end Coord

private noncomputable def realX (t : ℝ) : ℝ := t⁻¹ ^ 2

private noncomputable def realDisc (E : WeierstrassCurve.Affine ℚ) (t : ℝ) : ℝ :=
  ((E.a₁ : ℝ) * realX t + (E.a₃ : ℝ)) ^ 2 +
    4 * (realX t ^ 3 + (E.a₂ : ℝ) * realX t ^ 2 + (E.a₄ : ℝ) * realX t + (E.a₆ : ℝ))

private noncomputable def realY (E : WeierstrassCurve.Affine ℚ) (t : ℝ) : ℝ :=
  (-((E.a₁ : ℝ) * realX t + (E.a₃ : ℝ)) - Real.sqrt (realDisc E t)) / 2

private lemma eventually_real_base (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    (∀ᶠ t : ℝ in 𝓝[>] 0, (E.baseChange ℝ).Nonsingular (realX t) (realY E t)) ∧
      Tendsto (fun t : ℝ ↦ t ^ 2 * realX t) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ t ^ 3 * realY E t) (𝓝[>] 0) (𝓝 (-1)) := by
  have ht_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have htx : Tendsto (fun t : ℝ ↦ t ^ 2 * realX t) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht_pos] with t ht
    simp only [realX]
    field_simp [ht.ne']
  have hdisc_scaled : Tendsto (fun t : ℝ ↦ t ^ 6 * realDisc E t) (𝓝[>] 0) (𝓝 4) := by
    have hcont : Continuous (fun t : ℝ ↦
        ((E.a₁ : ℝ) * t + (E.a₃ : ℝ) * t ^ 3) ^ 2 +
          4 * (1 + (E.a₂ : ℝ) * t ^ 2 + (E.a₄ : ℝ) * t ^ 4 + (E.a₆ : ℝ) * t ^ 6)) := by
      fun_prop
    have hlim : Tendsto (fun t : ℝ ↦
        ((E.a₁ : ℝ) * t + (E.a₃ : ℝ) * t ^ 3) ^ 2 +
          4 * (1 + (E.a₂ : ℝ) * t ^ 2 + (E.a₄ : ℝ) * t ^ 4 + (E.a₆ : ℝ) * t ^ 6))
        (𝓝[>] 0) (𝓝 4) := by
      convert (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      norm_num
    refine hlim.congr' ?_
    filter_upwards [ht_pos] with t ht
    simp only [realDisc, realX]
    field_simp [ht.ne']
  have hdisc_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < realDisc E t := by
    have h4pos : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : ℝ) < t ^ 6 * realDisc E t :=
      hdisc_scaled.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [ht_pos, h4pos] with t ht htd
    have ht6 : 0 < t ^ 6 := pow_pos ht 6
    nlinarith
  have hΔR : (E.baseChange ℝ).Δ ≠ 0 := by
    have hΔQ : E.Δ ≠ 0 := E.coe_Δ' ▸ E.Δ'.ne_zero
    have hmap : (E.baseChange ℝ).Δ = algebraMap ℚ ℝ E.Δ :=
      WeierstrassCurve.map_Δ E (algebraMap ℚ ℝ)
    rw [hmap]
    exact (map_ne_zero_iff (algebraMap ℚ ℝ) (RingHom.injective _)).mpr hΔQ
  have hns : ∀ᶠ t : ℝ in 𝓝[>] 0, (E.baseChange ℝ).Nonsingular (realX t) (realY E t) := by
    filter_upwards [hdisc_pos] with t hdt
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔR,
      WeierstrassCurve.Affine.equation_iff]
    simp only [bc_a₁, bc_a₂, bc_a₃, bc_a₄, bc_a₆, eq_ratCast]
    have hsq : Real.sqrt (realDisc E t) ^ 2 = realDisc E t := Real.sq_sqrt hdt.le
    simp only [realY]
    have hdisc_def : realDisc E t = ((E.a₁ : ℝ) * realX t + (E.a₃ : ℝ)) ^ 2 +
        4 * (realX t ^ 3 + (E.a₂ : ℝ) * realX t ^ 2 + (E.a₄ : ℝ) * realX t + (E.a₆ : ℝ)) := rfl
    linear_combination (hsq + hdisc_def) / 4
  have hty : Tendsto (fun t : ℝ ↦ t ^ 3 * realY E t) (𝓝[>] 0) (𝓝 (-1)) := by
    have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (t ^ 6 * realDisc E t)) (𝓝[>] 0) (𝓝 2) := by
      have h2 : Real.sqrt 4 = 2 := by norm_num
      rw [← h2]
      exact (Real.continuous_sqrt.tendsto 4).comp hdisc_scaled
    have hlin : Tendsto (fun t : ℝ ↦ -((E.a₁ : ℝ) * t + (E.a₃ : ℝ) * t ^ 3)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ -((E.a₁ : ℝ) * t + (E.a₃ : ℝ) * t ^ 3)) := by fun_prop
      convert (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      norm_num
    have hcomb : Tendsto (fun t : ℝ ↦
        (-((E.a₁ : ℝ) * t + (E.a₃ : ℝ) * t ^ 3) - Real.sqrt (t ^ 6 * realDisc E t)) / 2)
        (𝓝[>] 0) (𝓝 (-1)) := by
      convert (hlin.sub hsqrt).div_const 2
      norm_num
    refine hcomb.congr' ?_
    filter_upwards [ht_pos, hdisc_pos] with t ht hdt
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht.le 3
    have hsq : Real.sqrt (t ^ 6 * realDisc E t) = t ^ 3 * Real.sqrt (realDisc E t) := by
      rw [show t ^ 6 = (t ^ 3) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht3]
    rw [hsq]
    simp only [realY, realX]
    field_simp [ht.ne']
  exact ⟨hns, htx, hty⟩

private lemma real_nsmul_tendsto (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∀ m : ℕ, 1 ≤ m →
      ∃ xm ym : ℝ → ℝ,
        (∀ᶠ t : ℝ in 𝓝[>] 0, ∃ (h1 : (E.baseChange ℝ).Nonsingular (realX t) (realY E t))
          (hm : (E.baseChange ℝ).Nonsingular (xm t) (ym t)),
          m • Point.some (realX t) (realY E t) h1 = Point.some (xm t) (ym t) hm) ∧
        Tendsto (fun t : ℝ ↦ t ^ 2 * xm t) (𝓝[>] 0) (𝓝 ((m : ℝ)⁻¹ ^ 2)) ∧
        Tendsto (fun t : ℝ ↦ t ^ 3 * ym t) (𝓝[>] 0) (𝓝 (-((m : ℝ)⁻¹ ^ 3))) := by
  obtain ⟨hns1, htx1, hty1⟩ := eventually_real_base E
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      refine ⟨realX, realY E, ?_, by simpa using htx1, by simpa using hty1⟩
      filter_upwards [hns1] with t ht
      exact ⟨ht, ht, one_nsmul _⟩
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      obtain ⟨xk, yk, hevk, htxk, htyk⟩ := ih hk1
      have ht_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      have ht_lim : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
      let ER := E.baseChange ℝ
      let ℓ : ℝ → ℝ := fun t ↦ ER.slope (realX t) (xk t) (realY E t) (yk t)
      let xnext : ℝ → ℝ := fun t ↦ ER.addX (realX t) (xk t) (ℓ t)
      let ynext : ℝ → ℝ := fun t ↦ ER.addY (realX t) (xk t) (realY E t) (ℓ t)
      have hslope_and_add :
          (∀ᶠ t : ℝ in 𝓝[>] 0, ¬ (realX t = xk t ∧ realY E t = ER.negY (xk t) (yk t))) ∧
          Tendsto (fun t : ℝ ↦ t * ℓ t) (𝓝[>] 0)
            (𝓝 (-(((k : ℝ) ^ 2 + (k : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1))))) := by
        by_cases hk_eq : k = 1
        · subst hk_eq
          have hxe : ∀ᶠ t : ℝ in 𝓝[>] 0, realX t = xk t ∧ realY E t = yk t := by
            filter_upwards [hevk] with t ⟨h1, hm, heq⟩
            rw [one_nsmul] at heq
            exact Point.some.inj heq
          have hden_lim : Tendsto (fun t : ℝ ↦
              2 * (t ^ 3 * realY E t) + (E.a₁ : ℝ) * t * (t ^ 2 * realX t) +
                (E.a₃ : ℝ) * t ^ 3) (𝓝[>] 0) (𝓝 (-2)) := by
            convert (((hty1.const_mul 2).add ((ht_lim.const_mul (E.a₁ : ℝ)).mul htx1)).add
              ((ht_lim.pow 3).const_mul (E.a₃ : ℝ)))
            norm_num
          have hden_ne : ∀ᶠ t : ℝ in 𝓝[>] 0,
              2 * (t ^ 3 * realY E t) + (E.a₁ : ℝ) * t * (t ^ 2 * realX t) +
                (E.a₃ : ℝ) * t ^ 3 ≠ 0 :=
            hden_lim.eventually (isOpen_ne.mem_nhds (by norm_num))
          have hnot_neg : ∀ᶠ t : ℝ in 𝓝[>] 0,
              ¬ (realX t = xk t ∧ realY E t = ER.negY (xk t) (yk t)) := by
            filter_upwards [ht_pos, hxe, hden_ne] with t ht ⟨hx, hy⟩ hdn hbad
            have hneg := hbad.2
            rw [← hx, ← hy, WeierstrassCurve.Affine.negY] at hneg
            simp only [ER, bc_a₁, bc_a₃, eq_ratCast] at hneg
            have h0 : 2 * realY E t + (E.a₁ : ℝ) * realX t + (E.a₃ : ℝ) = 0 := by linarith
            apply hdn
            have hfac : 2 * (t ^ 3 * realY E t) + (E.a₁ : ℝ) * t * (t ^ 2 * realX t) +
                (E.a₃ : ℝ) * t ^ 3 =
                t ^ 3 * (2 * realY E t + (E.a₁ : ℝ) * realX t + (E.a₃ : ℝ)) := by ring
            rw [hfac, h0, mul_zero]
          have hnum_lim : Tendsto (fun t : ℝ ↦
              3 * (t ^ 2 * realX t) ^ 2 + 2 * (E.a₂ : ℝ) * t ^ 2 * (t ^ 2 * realX t) +
                (E.a₄ : ℝ) * t ^ 4 - (E.a₁ : ℝ) * t * (t ^ 3 * realY E t))
              (𝓝[>] 0) (𝓝 3) := by
            convert ((((htx1.pow 2).const_mul 3).add
              (((ht_lim.pow 2).const_mul (2 * (E.a₂ : ℝ))).mul htx1)).add
              ((ht_lim.pow 4).const_mul (E.a₄ : ℝ))).sub
              ((ht_lim.const_mul (E.a₁ : ℝ)).mul hty1)
            norm_num
          have hlim : Tendsto (fun t : ℝ ↦ t * ℓ t) (𝓝[>] 0)
              (𝓝 (-(((1 : ℝ) ^ 2 + (1 : ℝ) + 1) / ((1 : ℝ) * ((1 : ℝ) + 1))))) := by
            have hdiv : Tendsto (fun t : ℝ ↦
                (3 * (t ^ 2 * realX t) ^ 2 + 2 * (E.a₂ : ℝ) * t ^ 2 * (t ^ 2 * realX t) +
                  (E.a₄ : ℝ) * t ^ 4 - (E.a₁ : ℝ) * t * (t ^ 3 * realY E t)) /
                (2 * (t ^ 3 * realY E t) + (E.a₁ : ℝ) * t * (t ^ 2 * realX t) +
                  (E.a₃ : ℝ) * t ^ 3))
                (𝓝[>] 0) (𝓝 (-(((1 : ℝ) ^ 2 + (1 : ℝ) + 1) / ((1 : ℝ) * ((1 : ℝ) + 1))))) := by
              have hEq : -(((1 : ℝ) ^ 2 + (1 : ℝ) + 1) / ((1 : ℝ) * ((1 : ℝ) + 1))) =
                  (3 : ℝ) / (-2 : ℝ) := by norm_num
              rw [hEq]
              exact hnum_lim.div hden_lim (by norm_num)
            refine hdiv.congr' ?_
            filter_upwards [ht_pos, hxe, hnot_neg, hden_ne] with t ht ⟨hx, hy⟩ hnn hdn
            have hyn : realY E t ≠ ER.negY (xk t) (yk t) := fun h ↦ hnn ⟨hx, h⟩
            simp only [ℓ, WeierstrassCurve.Affine.slope_of_Y_ne hx hyn,
              WeierstrassCurve.Affine.negY, ER, bc_a₁, bc_a₂, bc_a₃, bc_a₄, eq_ratCast]
            have hden2 : realY E t - (-realY E t - (E.a₁ : ℝ) * realX t - (E.a₃ : ℝ)) ≠ 0 := by
              intro h0
              apply hdn
              have hfac : 2 * (t ^ 3 * realY E t) + (E.a₁ : ℝ) * t * (t ^ 2 * realX t) +
                  (E.a₃ : ℝ) * t ^ 3 =
                  t ^ 3 * (realY E t - (-realY E t - (E.a₁ : ℝ) * realX t - (E.a₃ : ℝ))) := by ring
              rw [hfac, h0, mul_zero]
            field_simp [ht.ne', hdn, hden2]
            ring
          exact ⟨hnot_neg, by simpa using hlim⟩
        · have hk2 : 2 ≤ k := by omega
          have hdiff_ne : (1 : ℝ) - (k : ℝ)⁻¹ ^ 2 ≠ 0 := by
            have hkreal : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            have hinv : (k : ℝ)⁻¹ ≤ 1 / 2 := by
              rw [inv_le_comm₀ (by linarith) (by norm_num)]
              linarith
            have hsq : (k : ℝ)⁻¹ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
              nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ k)]
            linarith
          have hxdiff_lim : Tendsto (fun t : ℝ ↦ t ^ 2 * realX t - t ^ 2 * xk t)
              (𝓝[>] 0) (𝓝 (1 - (k : ℝ)⁻¹ ^ 2)) := htx1.sub htxk
          have hxdiff_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, realX t ≠ xk t := by
            have hne := hxdiff_lim.eventually (isOpen_ne.mem_nhds hdiff_ne)
            filter_upwards [ht_pos, hne] with t _ hne hxeq
            apply hne
            rw [hxeq, sub_self]
          have hnot_neg : ∀ᶠ t : ℝ in 𝓝[>] 0,
              ¬ (realX t = xk t ∧ realY E t = ER.negY (xk t) (yk t)) := by
            filter_upwards [hxdiff_ne] with t hne hbad
            exact hne hbad.1
          have hydiff_lim : Tendsto (fun t : ℝ ↦ t ^ 3 * realY E t - t ^ 3 * yk t)
              (𝓝[>] 0) (𝓝 (-1 - -((k : ℝ)⁻¹ ^ 3))) := hty1.sub htyk
          have hval : (-1 - -((k : ℝ)⁻¹ ^ 3)) / (1 - (k : ℝ)⁻¹ ^ 2) =
              -(((k : ℝ) ^ 2 + (k : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1))) := by
            have hkne : (k : ℝ) ≠ 0 := by positivity
            have hk1ne : (k : ℝ) + 1 ≠ 0 := by positivity
            have hksq_ne : (k : ℝ) ^ 2 - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
              nlinarith
            field_simp [hkne, hk1ne, hdiff_ne, hksq_ne]
            ring
          have hlim : Tendsto (fun t : ℝ ↦ t * ℓ t) (𝓝[>] 0)
              (𝓝 (-(((k : ℝ) ^ 2 + (k : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1))))) := by
            rw [← hval]
            refine (hydiff_lim.div hxdiff_lim hdiff_ne).congr' ?_
            filter_upwards [ht_pos, hxdiff_ne] with t ht hne
            dsimp only [Pi.div_apply]
            simp only [ℓ, WeierstrassCurve.Affine.slope_of_X_ne hne]
            have hsub1 : realX t - xk t ≠ 0 := sub_ne_zero.mpr hne
            have hsub2 : t ^ 2 * realX t - t ^ 2 * xk t ≠ 0 := by
              rw [← mul_sub]
              exact mul_ne_zero (pow_ne_zero 2 ht.ne') hsub1
            field_simp [ht.ne', hsub1, hsub2]
          exact ⟨hnot_neg, hlim⟩
      obtain ⟨hnot_neg, hℓ_lim⟩ := hslope_and_add
      set L0 : ℝ := -(((k : ℝ) ^ 2 + (k : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1)))
      have hev_next : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ (h1 : ER.Nonsingular (realX t) (realY E t))
          (hm : ER.Nonsingular (xnext t) (ynext t)),
          (k + 1) • Point.some (realX t) (realY E t) h1 = Point.some (xnext t) (ynext t) hm := by
        filter_upwards [hevk, hnot_neg] with t ⟨h1, hkns, heq⟩ hnn
        refine ⟨h1, WeierstrassCurve.Affine.nonsingular_add h1 hkns hnn, ?_⟩
        rw [add_nsmul, one_nsmul, add_comm, heq]
        exact Point.add_some hnn
      have htx_next : Tendsto (fun t : ℝ ↦ t ^ 2 * xnext t) (𝓝[>] 0)
          (𝓝 ((((k + 1 : ℕ) : ℝ)⁻¹ ^ 2))) := by
        have hlim : Tendsto (fun t : ℝ ↦
            (t * ℓ t) ^ 2 + (E.a₁ : ℝ) * t * (t * ℓ t) - (E.a₂ : ℝ) * t ^ 2 -
              t ^ 2 * realX t - t ^ 2 * xk t)
            (𝓝[>] 0) (𝓝 ((((k + 1 : ℕ) : ℝ)⁻¹ ^ 2))) := by
          convert ((((hℓ_lim.pow 2).add ((ht_lim.const_mul (E.a₁ : ℝ)).mul hℓ_lim)).sub
            ((ht_lim.pow 2).const_mul (E.a₂ : ℝ))).sub htx1).sub htxk
          have hkne : (k : ℝ) ≠ 0 := by positivity
          have hk1ne : (k : ℝ) + 1 ≠ 0 := by positivity
          simp only [L0, Nat.cast_add, Nat.cast_one]
          field_simp [hkne, hk1ne]
          ring
        refine hlim.congr' ?_
        filter_upwards [ht_pos] with t _
        simp only [xnext, WeierstrassCurve.Affine.addX, ER, bc_a₁, bc_a₂, eq_ratCast]
        ring
      have hty_next : Tendsto (fun t : ℝ ↦ t ^ 3 * ynext t) (𝓝[>] 0)
          (𝓝 (-((((k + 1 : ℕ) : ℝ)⁻¹ ^ 3)))) := by
        have hlim : Tendsto (fun t : ℝ ↦
            -((t * ℓ t) * (t ^ 2 * xnext t - t ^ 2 * realX t) + t ^ 3 * realY E t) -
              (E.a₁ : ℝ) * t * (t ^ 2 * xnext t) - (E.a₃ : ℝ) * t ^ 3)
            (𝓝[>] 0) (𝓝 (-((((k + 1 : ℕ) : ℝ)⁻¹ ^ 3)))) := by
          convert (((hℓ_lim.mul (htx_next.sub htx1)).add hty1).neg.sub
            ((ht_lim.const_mul (E.a₁ : ℝ)).mul htx_next)).sub
            ((ht_lim.pow 3).const_mul (E.a₃ : ℝ))
          have hkne : (k : ℝ) ≠ 0 := by positivity
          have hk1ne : (k : ℝ) + 1 ≠ 0 := by positivity
          simp only [L0, Nat.cast_add, Nat.cast_one]
          field_simp [hkne, hk1ne]
          ring
        refine hlim.congr' ?_
        filter_upwards [ht_pos] with t _
        simp only [ynext, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
          WeierstrassCurve.Affine.negY, ER, bc_a₁, bc_a₃, eq_ratCast]
        ring
      exact ⟨xnext, ynext, hev_next, htx_next, hty_next⟩

private lemma eventually_eval_ne_zero (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    {D : Coord E} (hD : D ≠ Coord.zero) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Coord.eval (realX t) (realY E t) D ≠ 0 := by
  obtain ⟨hns, _, _⟩ := eventually_real_base E
  have hnorm_ne : D.norm ≠ 0 := Coord.norm_ne_zero hD
  have hmap_ne : D.norm.map (algebraMap ℚ ℝ) ≠ 0 :=
    Polynomial.map_ne_zero hnorm_ne
  have hfin : {x : ℝ | aeval x D.norm = 0}.Finite := by
    have hsub : {x : ℝ | aeval x D.norm = 0} ⊆
        ((D.norm.map (algebraMap ℚ ℝ)).roots.toFinset : Set ℝ) := by
      intro x hx
      simp only [Set.mem_ofPred_eq, aeval_def, eval₂_eq_eval_map] at hx
      simp [Polynomial.mem_roots hmap_ne, hx]
    exact ((D.norm.map (algebraMap ℚ ℝ)).roots.toFinset.finite_toSet).subset hsub
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0, M < realX t := by
    have hsq : Tendsto realX (𝓝[>] 0) atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero
    exact hsq.eventually (Filter.eventually_gt_atTop M)
  filter_upwards [hns, hgt] with t ht hgtM hev0
  have hroot : aeval (realX t) D.norm = 0 :=
    Coord.eval_eq_zero_imp_norm_eq_zero ht.1 hev0
  have hle : realX t ≤ M := hM hroot
  linarith

private lemma nsmul_formula (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∀ m : ℕ, 1 ≤ m →
      ∃ D a b c d : Coord E,
        D ≠ Coord.zero ∧ b ≠ Coord.zero ∧ d ≠ Coord.zero ∧
        ∀ (K : Type) [Field K] [Algebra ℚ K] [DecidableEq K]
          (x y : K) (h : (E.baseChange K).Nonsingular x y),
          Coord.eval x y D ≠ 0 →
          Coord.eval x y b ≠ 0 ∧ Coord.eval x y d ≠ 0 ∧
          ∃ h' : (E.baseChange K).Nonsingular
              (Coord.eval x y a / Coord.eval x y b)
              (Coord.eval x y c / Coord.eval x y d),
            m • Point.some x y h = Point.some _ _ h' := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      refine ⟨Coord.one, Coord.XElem, Coord.one, Coord.YElem, Coord.one,
        by simp [Coord.one, Coord.zero, Coord.ext_iff],
        by simp [Coord.one, Coord.zero, Coord.ext_iff],
        by simp [Coord.one, Coord.zero, Coord.ext_iff], ?_⟩
      intro K _ _ _ x y h _
      refine ⟨by simp [Coord.eval_one], by simp [Coord.eval_one], ?_⟩
      have hx : Coord.eval x y (Coord.XElem (E := E)) / Coord.eval x y (Coord.one (E := E)) = x := by
        simp [Coord.eval_XElem, Coord.eval_one]
      have hy : Coord.eval x y (Coord.YElem (E := E)) / Coord.eval x y (Coord.one (E := E)) = y := by
        simp [Coord.eval_YElem, Coord.eval_one]
      refine ⟨by rwa [hx, hy], ?_⟩
      rw [one_nsmul]
      simp [hx, hy]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      obtain ⟨Dk, ak, bk, ck, dk, hDk, hbk, hdk, hspec⟩ := ih hk1
      by_cases hk_eq : k = 1
      · subst hk_eq
        let denom : Coord E := Coord.add (Coord.mul (Coord.ofRat 2) Coord.YElem) (Coord.ofPoly (LPoly E))
        have hdenom_ne : denom ≠ Coord.zero := by
          intro h
          have hq : denom.q = 0 := congrArg Coord.q h
          simp [denom, Coord.add, Coord.mul, Coord.ofRat, Coord.YElem, Coord.ofPoly] at hq
        let numℓ : Coord E := Coord.sub
          (Coord.ofPoly (C 3 * X ^ 2 + C (2 * E.a₂) * X + C E.a₄))
          (Coord.mul (Coord.ofRat E.a₁) Coord.YElem)
        let b2 : Coord E := Coord.sq denom
        let a2 : Coord E := Coord.sub
          (Coord.add (Coord.sq numℓ) (Coord.mul (Coord.ofRat E.a₁) (Coord.mul numℓ denom)))
          (Coord.mul (Coord.add (Coord.ofRat E.a₂) (Coord.mul (Coord.ofRat 2) Coord.XElem)) b2)
        let d2 : Coord E := Coord.mul denom b2
        let c2 : Coord E := Coord.sub
          (Coord.sub
            (Coord.neg (Coord.add
              (Coord.mul numℓ (Coord.sub a2 (Coord.mul Coord.XElem b2)))
              (Coord.mul Coord.YElem d2)))
            (Coord.mul (Coord.ofRat E.a₁) (Coord.mul a2 denom)))
          (Coord.mul (Coord.ofRat E.a₃) d2)
        have hb2_ne : b2 ≠ Coord.zero := Coord.mul_ne_zero' hdenom_ne hdenom_ne
        have hd2_ne : d2 ≠ Coord.zero := Coord.mul_ne_zero' hdenom_ne hb2_ne
        refine ⟨denom, a2, b2, c2, d2, hdenom_ne, hb2_ne, hd2_ne, ?_⟩
        intro K _ _ _ x y h hden0
        have heq := h.1
        have hden_val : Coord.eval x y denom =
            2 * y + algebraMap ℚ K E.a₁ * x + algebraMap ℚ K E.a₃ := by
          simp only [denom, Coord.eval_add, Coord.eval_mul heq, Coord.eval_ofRat,
            Coord.eval_YElem, Coord.eval_ofPoly, LPoly, map_add, map_mul, aeval_C, aeval_X,
            map_ofNat]
          ring
        have hb2_val : Coord.eval x y b2 = (Coord.eval x y denom) ^ 2 := Coord.eval_sq heq denom
        have hd2_val : Coord.eval x y d2 = (Coord.eval x y denom) ^ 3 := by
          simp only [d2, Coord.eval_mul heq, hb2_val]
          ring
        have hb20 : Coord.eval x y b2 ≠ 0 := by rw [hb2_val]; exact pow_ne_zero 2 hden0
        have hd20 : Coord.eval x y d2 ≠ 0 := by rw [hd2_val]; exact pow_ne_zero 3 hden0
        have hy_ne : y ≠ (E.baseChange K).negY x y := by
          intro hyn
          rw [WeierstrassCurve.Affine.negY] at hyn
          simp only [bc_a₁, bc_a₃] at hyn
          apply hden0
          rw [hden_val]
          linear_combination hyn
        have hnn : ¬ (x = x ∧ y = (E.baseChange K).negY x y) := fun hbad ↦ hy_ne hbad.2
        have hℓ_eq : (E.baseChange K).slope x x y y =
            Coord.eval x y numℓ / Coord.eval x y denom := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne, WeierstrassCurve.Affine.negY, hden_val]
          simp only [numℓ, Coord.eval_sub, Coord.eval_ofPoly, Coord.eval_mul heq,
            Coord.eval_ofRat, Coord.eval_YElem, map_add, map_mul, map_pow, aeval_C, aeval_X,
            map_ofNat, bc_a₁, bc_a₂, bc_a₃, bc_a₄]
          congr 1
          ring
        have hx_eq : (E.baseChange K).addX x x ((E.baseChange K).slope x x y y) =
            Coord.eval x y a2 / Coord.eval x y b2 := by
          rw [WeierstrassCurve.Affine.addX, hℓ_eq, hb2_val]
          simp only [a2, Coord.eval_sub, Coord.eval_add, Coord.eval_sq heq, Coord.eval_mul heq,
            Coord.eval_ofRat, Coord.eval_XElem, hb2_val, map_ofNat, bc_a₁, bc_a₂]
          field_simp [hden0]
          ring
        have hy_eq : (E.baseChange K).addY x x y ((E.baseChange K).slope x x y y) =
            Coord.eval x y c2 / Coord.eval x y d2 := by
          rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.negY, hx_eq, hℓ_eq]
          simp only [c2, Coord.eval_sub, Coord.eval_neg, Coord.eval_add, Coord.eval_mul heq,
            Coord.eval_ofRat, Coord.eval_XElem, Coord.eval_YElem, hb2_val, hd2_val, bc_a₁, bc_a₃]
          field_simp [hden0]
        refine ⟨hb20, hd20, ?_⟩
        have h2p : (1 + 1) • Point.some x y h = Point.some _ _ (nonsingular_add h h hnn) := by
          rw [add_nsmul, one_nsmul]
          exact Point.add_some hnn
        have hns' : (E.baseChange K).Nonsingular
            (Coord.eval x y a2 / Coord.eval x y b2)
            (Coord.eval x y c2 / Coord.eval x y d2) := by
          rw [← hx_eq, ← hy_eq]
          exact nonsingular_add h h hnn
        refine ⟨hns', ?_⟩
        rw [h2p]
        simp only [Point.some.injEq]
        exact ⟨hx_eq, hy_eq⟩
      · have hk2 : 2 ≤ k := by omega
        let u : Coord E := Coord.sub ak (Coord.mul Coord.XElem bk)
        have hu_ne : u ≠ Coord.zero := by
          intro hu0
          obtain ⟨xk, yk, hevk, htxk, _⟩ := real_nsmul_tendsto E k hk1
          have hevD := eventually_eval_ne_zero E hDk
          obtain ⟨_, htx1, _⟩ := eventually_real_base E
          have heq_x : ∀ᶠ t : ℝ in 𝓝[>] 0, t ^ 2 * xk t = t ^ 2 * realX t := by
            filter_upwards [hevk, hevD] with t ⟨h1, hkns, hkp⟩ hDt
            obtain ⟨hbk0, _, ⟨h', hkp'⟩⟩ := hspec ℝ (realX t) (realY E t) h1 hDt
            have hsame : xk t = Coord.eval (realX t) (realY E t) ak /
                Coord.eval (realX t) (realY E t) bk :=
              (Point.some.inj (hkp.symm.trans hkp')).1
            have huval : Coord.eval (realX t) (realY E t) ak -
                realX t * Coord.eval (realX t) (realY E t) bk = 0 := by
              have h0 : Coord.eval (realX t) (realY E t) u = 0 := by
                simp [hu0, Coord.zero, Coord.eval]
              simpa only [u, Coord.eval_sub, Coord.eval_mul h1.1, Coord.eval_XElem] using h0
            have hxk_eq : xk t = realX t := by
              rw [hsame, div_eq_iff hbk0]
              linarith
            rw [hxk_eq]
          have hlim_eq : ((k : ℝ)⁻¹ ^ 2) = 1 :=
            tendsto_nhds_unique (htxk.congr' heq_x) htx1
          have hkreal : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have hinv : (k : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]
            linarith
          have hsq : (k : ℝ)⁻¹ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ k)]
          linarith
        let numℓ : Coord E := Coord.mul (Coord.sub (Coord.mul Coord.YElem dk) ck) bk
        let denℓ : Coord E := Coord.mul (Coord.neg u) dk
        have hnegu_ne : Coord.neg u ≠ Coord.zero := by
          intro h
          apply hu_ne
          rw [Coord.ext_iff] at h ⊢
          exact ⟨neg_eq_zero.mp h.1, neg_eq_zero.mp h.2⟩
        have hdenℓ_ne : denℓ ≠ Coord.zero := Coord.mul_ne_zero' hnegu_ne hdk
        let bnext : Coord E := Coord.mul (Coord.sq denℓ) bk
        let anext : Coord E := Coord.sub
          (Coord.sub
            (Coord.add
              (Coord.mul (Coord.sq numℓ) bk)
              (Coord.mul (Coord.ofRat E.a₁) (Coord.mul (Coord.mul numℓ denℓ) bk)))
            (Coord.mul (Coord.add (Coord.mul (Coord.ofRat E.a₂) bk)
              (Coord.mul Coord.XElem bk)) (Coord.sq denℓ)))
          (Coord.mul ak (Coord.sq denℓ))
        let dnext : Coord E := Coord.mul denℓ bnext
        let cnext : Coord E := Coord.sub
          (Coord.sub
            (Coord.neg (Coord.add
              (Coord.mul numℓ (Coord.sub anext (Coord.mul Coord.XElem bnext)))
              (Coord.mul Coord.YElem dnext)))
            (Coord.mul (Coord.ofRat E.a₁) (Coord.mul anext denℓ)))
          (Coord.mul (Coord.ofRat E.a₃) dnext)
        let Dnext : Coord E := Coord.mul Dk u
        have hDnext_ne : Dnext ≠ Coord.zero := Coord.mul_ne_zero' hDk hu_ne
        have hbnext_ne : bnext ≠ Coord.zero :=
          Coord.mul_ne_zero' (Coord.mul_ne_zero' hdenℓ_ne hdenℓ_ne) hbk
        have hdnext_ne : dnext ≠ Coord.zero := Coord.mul_ne_zero' hdenℓ_ne hbnext_ne
        refine ⟨Dnext, anext, bnext, cnext, dnext, hDnext_ne, hbnext_ne, hdnext_ne, ?_⟩
        intro K _ _ _ x y h hDnext0
        have heq := h.1
        rw [Coord.eval_mul heq] at hDnext0
        have hDk0 : Coord.eval x y Dk ≠ 0 := left_ne_zero_of_mul hDnext0
        have hu0 : Coord.eval x y u ≠ 0 := right_ne_zero_of_mul hDnext0
        obtain ⟨hbk0, hdk0, ⟨hkns, hkp⟩⟩ := hspec K x y h hDk0
        set xk := Coord.eval x y ak / Coord.eval x y bk
        set yk := Coord.eval x y ck / Coord.eval x y dk
        have hnegu0 : Coord.eval x y (Coord.neg u) ≠ 0 := by
          rw [Coord.eval_neg]; exact neg_ne_zero.mpr hu0
        have hdenℓ0 : Coord.eval x y denℓ ≠ 0 := by
          rw [Coord.eval_mul heq]; exact mul_ne_zero hnegu0 hdk0
        have hbnext0 : Coord.eval x y bnext ≠ 0 := by
          rw [Coord.eval_mul heq, Coord.eval_sq heq]
          exact mul_ne_zero (pow_ne_zero 2 hdenℓ0) hbk0
        have hdnext0 : Coord.eval x y dnext ≠ 0 := by
          rw [Coord.eval_mul heq]; exact mul_ne_zero hdenℓ0 hbnext0
        have hu_eval : Coord.eval x y u = Coord.eval x y ak - x * Coord.eval x y bk := by
          simp only [u, Coord.eval_sub, Coord.eval_mul heq, Coord.eval_XElem]
        have hx_ne : x ≠ xk := by
          intro hxeq
          apply hu0
          rw [hu_eval]
          have hmul : x * Coord.eval x y bk = Coord.eval x y ak := by
            calc x * Coord.eval x y bk = xk * Coord.eval x y bk := by rw [hxeq]
              _ = Coord.eval x y ak := div_mul_cancel₀ _ hbk0
          rw [hmul, sub_self]
        have hnn : ¬ (x = xk ∧ y = (E.baseChange K).negY xk yk) := fun hbad ↦ hx_ne hbad.1
        have hℓ_eq : (E.baseChange K).slope x xk y yk =
            Coord.eval x y numℓ / Coord.eval x y denℓ := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
          have hsub_ne : x - xk ≠ 0 := sub_ne_zero.mpr hx_ne
          rw [div_eq_div_iff hsub_ne hdenℓ0]
          simp only [xk, yk, numℓ, denℓ, u, Coord.eval_mul heq, Coord.eval_neg,
            Coord.eval_sub, Coord.eval_XElem, Coord.eval_YElem]
          field_simp [hbk0, hdk0]
          ring
        have hx_eq : (E.baseChange K).addX x xk ((E.baseChange K).slope x xk y yk) =
            Coord.eval x y anext / Coord.eval x y bnext := by
          rw [WeierstrassCurve.Affine.addX, hℓ_eq]
          simp only [xk, anext, bnext, Coord.eval_sub, Coord.eval_add, Coord.eval_mul heq,
            Coord.eval_sq heq, Coord.eval_ofRat, Coord.eval_XElem, bc_a₁, bc_a₂]
          field_simp [hdenℓ0, hbk0]
          ring
        have hy_eq : (E.baseChange K).addY x xk y ((E.baseChange K).slope x xk y yk) =
            Coord.eval x y cnext / Coord.eval x y dnext := by
          rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.negY, hx_eq, hℓ_eq]
          simp only [cnext, dnext, Coord.eval_sub, Coord.eval_neg, Coord.eval_add,
            Coord.eval_mul heq, Coord.eval_ofRat, Coord.eval_XElem, Coord.eval_YElem,
            bc_a₁, bc_a₃]
          field_simp [hdenℓ0, hbnext0]
        refine ⟨hbnext0, hdnext0, ?_⟩
        have hns' : (E.baseChange K).Nonsingular
            (Coord.eval x y anext / Coord.eval x y bnext)
            (Coord.eval x y cnext / Coord.eval x y dnext) := by
          rw [← hx_eq, ← hy_eq]
          exact nonsingular_add h hkns hnn
        refine ⟨hns', ?_⟩
        rw [add_nsmul, one_nsmul, add_comm, hkp, Point.add_some hnn]
        simp only [Point.some.injEq]
        exact ⟨hx_eq, hy_eq⟩

private lemma finite_torsion (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (m : ℕ) (hm : 1 ≤ m) :
    Finite {P : (E.baseChange (AlgebraicClosure ℚ)).Point // m • P = 0} := by
  let K := AlgebraicClosure ℚ
  obtain ⟨D, a, b, c, d, hD, _, _, hspec⟩ := nsmul_formula E m hm
  have hnorm_ne : D.norm ≠ 0 := Coord.norm_ne_zero hD
  have hmap_ne : D.norm.map (algebraMap ℚ K) ≠ 0 := Polynomial.map_ne_zero hnorm_ne
  let Xset : Finset K := (D.norm.map (algebraMap ℚ K)).roots.toFinset
  let Ypoly (x : K) : K[X] :=
    X ^ 2 + C ((E.baseChange K).a₁ * x + (E.baseChange K).a₃) * X -
      C (x ^ 3 + (E.baseChange K).a₂ * x ^ 2 + (E.baseChange K).a₄ * x + (E.baseChange K).a₆)
  have hYpoly_ne (x : K) : Ypoly x ≠ 0 := by
    intro h0
    have hcoeff2 : (Ypoly x).coeff 2 = 1 := by
      simp only [Ypoly, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [h0, coeff_zero] at hcoeff2
    exact zero_ne_one hcoeff2
  let coordMap : {P : (E.baseChange K).Point // m • P = 0} →
      Option (Σ x : Xset, (Ypoly x.1).roots.toFinset) := fun ⟨P, hP⟩ ↦
    match P with
    | 0 => none
    | Point.some x y h =>
      have hD0 : Coord.eval x y D = 0 := by
        by_contra hne
        obtain ⟨_, _, ⟨h', hmp⟩⟩ := hspec K x y h hne
        rw [hP] at hmp
        exact nomatch hmp
      have hx : x ∈ Xset := by
        have hroot := Coord.eval_eq_zero_imp_norm_eq_zero h.1 hD0
        simp only [Xset, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne, IsRoot.def]
        rw [aeval_def, eval₂_eq_eval_map] at hroot
        exact hroot
      have hy : y ∈ (Ypoly x).roots.toFinset := by
        have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
        simp only [Multiset.mem_toFinset, Polynomial.mem_roots (hYpoly_ne x), IsRoot.def,
          Ypoly, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
        linear_combination heq
      some ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have hinj : Function.Injective coordMap := by
    rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ hEq
    apply Subtype.ext
    cases P₁ with
    | zero =>
      cases P₂ with
      | zero => rfl
      | some x₂ y₂ h₂ => simp [coordMap] at hEq
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero => simp [coordMap] at hEq
      | some x₂ y₂ h₂ =>
        simp only [coordMap, Option.some.injEq, Sigma.mk.injEq, Subtype.mk.injEq] at hEq
        obtain ⟨rfl, hy_heq⟩ := hEq
        have hy_eq : y₁ = y₂ := by
          have := eq_of_heq hy_heq
          exact congrArg Subtype.val this
        subst hy_eq
        rfl
  exact Finite.of_injective coordMap hinj

end OMA.EllipticTorsionFinite

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro E _ p hp
  exact OMA.EllipticTorsionFinite.finite_torsion E p hp.one_lt.le
