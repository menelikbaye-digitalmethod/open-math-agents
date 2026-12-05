import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.BigOperators
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Generalization of Deuring's theorem

Source: https://mathoverflow.net/questions/447863

The formula in the question uses the prime field, so the two fields here are
`ZMod 2` and `ZMod 3`. We count nonsingular general Weierstrass equations,
including their one point at infinity. Isomorphism classes are the orbits
under all admissible changes of Weierstrass coordinates over the same field.

The theorem gives both counts for every integer trace in the Hasse range.
The Deuring formula extends to the automorphism-weighted count multiplied
by `p - 1`, the normalization in the question. In characteristic greater
than 3, the changes between short Weierstrass equations are scalings, so a
class with automorphism group of order `m` has `(p - 1) / m` short equations.
The theorem also gives the unweighted isomorphism-class count and a case
where it differs from the displayed formula.

The Hurwitz class number uses reduced positive definite integral binary
quadratic forms, including imprimitive forms. The weights are 1/2 for
multiples of the square form, 1/3 for multiples of the hexagonal form,
and 1 otherwise.
-/

namespace OMA.S_mo_447863

open WeierstrassCurve

/-- Coefficients in order `a₁, a₂, a₃, a₄, a₆`. -/
abbrev coefficients (R : Type) := R × R × R × R × R

def modelEquiv (R : Type) : coefficients R ≃ WeierstrassCurve R where
  toFun c := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩
  invFun W := (W.a₁, W.a₂, W.a₃, W.a₄, W.a₆)
  left_inv := by rintro ⟨_, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨_, _, _, _, _⟩; rfl

instance (p : ℕ) [NeZero p] : Fintype (WeierstrassCurve (ZMod p)) :=
  Fintype.ofEquiv (coefficients (ZMod p)) (modelEquiv (ZMod p))

instance (p : ℕ) : DecidableEq (WeierstrassCurve (ZMod p)) :=
  fun W W' => decidable_of_iff
    ((modelEquiv (ZMod p)).symm W = (modelEquiv (ZMod p)).symm W')
    (modelEquiv (ZMod p)).symm.injective.eq_iff

/-- An admissible change has one nonzero scaling parameter and three field parameters. -/
def changeEquiv (p : ℕ) [Fact p.Prime] :
    ({u : ZMod p // u ≠ 0} × ZMod p × ZMod p × ZMod p) ≃ VariableChange (ZMod p) where
  toFun c := ⟨unitsEquivNeZero.symm c.1, c.2.1, c.2.2.1, c.2.2.2⟩
  invFun g := (unitsEquivNeZero g.u, g.r, g.s, g.t)
  left_inv := by
    rintro ⟨⟨u, hu⟩, r, s, t⟩
    rfl
  right_inv := by
    rintro ⟨u, r, s, t⟩
    simp

instance (p : ℕ) [Fact p.Prime] : Fintype (VariableChange (ZMod p)) :=
  Fintype.ofEquiv _ (changeEquiv p)

/-- Rational points include all affine solutions and the point at infinity. -/
def pointCount {p : ℕ} [NeZero p] (W : WeierstrassCurve (ZMod p)) : ℕ :=
  1 + (Finset.univ.filter fun P : ZMod p × ZMod p =>
    P.2 ^ 2 + W.a₁ * P.1 * P.2 + W.a₃ * P.2 =
      P.1 ^ 3 + W.a₂ * P.1 ^ 2 + W.a₄ * P.1 + W.a₆).card

/-- The nonsingular Weierstrass equations over the prime field with `N` points. -/
def models (p : ℕ) [NeZero p] (N : ℤ) : Finset (WeierstrassCurve (ZMod p)) :=
  Finset.univ.filter fun W => W.Δ ≠ 0 ∧ (pointCount W : ℤ) = N

/-- The action of admissible changes on nonsingular models with a fixed point count. -/
def modelAction (p : ℕ) [Fact p.Prime] (N : ℤ) :
    SubMulAction (VariableChange (ZMod p)) (WeierstrassCurve (ZMod p)) where
  carrier := ↑(models p N)
  smul_mem' g {W} hW := by
    change W ∈ models p N at hW
    change g • W ∈ models p N
    simp only [models, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
    refine ⟨?_, ?_⟩
    · rw [variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hW.1
    · suffices pointCount (g • W) = pointCount W by rw [this]; exact hW.2
      let translate (P : ZMod p × ZMod p) : VariableChange (ZMod p) := ⟨1, P.1, 0, P.2⟩
      let linear : VariableChange (ZMod p) := ⟨g.u, 0, g.s, 0⟩
      let f (P : ZMod p × ZMod p) :=
        ((g.u : ZMod p) ^ 2 * P.1 + g.r,
          (g.u : ZMod p) ^ 3 * P.2 + (g.u : ZMod p) ^ 2 * g.s * P.1 + g.t)
      have compose (P : ZMod p × ZMod p) : translate P * g = linear * translate (f P) := by
        ext <;> simp [translate, linear, f, VariableChange.mul_def] <;> ring
      have f_injective : Function.Injective f := by
        intro P Q h
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        simp only [f] at h₁ h₂
        have hx : P.1 = Q.1 :=
          mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero g.u)) (add_right_cancel h₁)
        rw [hx] at h₂
        exact Prod.ext hx (mul_left_cancel₀ (pow_ne_zero 3 (Units.ne_zero g.u))
          (add_right_cancel (add_right_cancel h₂)))
      have point_iff (P : ZMod p × ZMod p) :
          (g • W).toAffine.Equation P.1 P.2 ↔ W.toAffine.Equation (f P).1 (f P).2 := by
        rw [Affine.equation_iff_variableChange, Affine.equation_zero,
          Affine.equation_iff_variableChange, Affine.equation_zero]
        change (translate P • g • W).a₆ = 0 ↔ (translate (f P) • W).a₆ = 0
        rw [← mul_smul, compose, mul_smul, variableChange_a₆]
        simp only [linear, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
          zero_pow (by decide : (3 : ℕ) ≠ 0), add_zero, sub_zero, mul_eq_zero,
          pow_ne_zero 6 (Units.ne_zero g.u⁻¹), false_or]
      unfold pointCount
      congr 1
      apply Finset.card_bijective f (Finite.injective_iff_bijective.mp f_injective)
      intro P
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Affine.equation_iff] using point_iff P

instance (p : ℕ) [Fact p.Prime] (N : ℤ) : Fintype (modelAction p N) :=
  inferInstanceAs (Fintype {W // W ∈ models p N})

/-- Curves with the prescribed point count are identified by admissible changes. -/
abbrev curveClasses (p : ℕ) [Fact p.Prime] (N : ℤ) :=
  MulAction.orbitRel.Quotient (VariableChange (ZMod p)) (modelAction p N)

/-- Each class contributes the reciprocal of the order of its rational automorphism group. -/
noncomputable def ellipticMass (p : ℕ) [Fact p.Prime] (N : ℤ) : ℚ :=
  letI := Fintype.ofFinite (curveClasses p N)
  ∑ c : curveClasses p N,
    (Nat.card (MulAction.stabilizer (VariableChange (ZMod p)) c.out) : ℚ)⁻¹

/-- Hurwitz class number for negative discriminants, using the reduced form
convention `-A ≤ B ≤ A ≤ C` with `B ≥ 0` on the boundary.
The bound `C ≤ |D| / 3` follows from `3AC ≤ 4AC - B² = |D|` and `A ≥ 1`. -/
def hurwitz (D : ℤ) : ℚ :=
  ∑ A ∈ Finset.Icc (1 : ℤ) ((-D) / 3),
    ∑ C ∈ Finset.Icc A ((-D) / 3),
      ∑ B ∈ Finset.Icc (-A) A,
        if B ^ 2 - 4 * A * C = D ∧ (0 ≤ B ∨ (-A < B ∧ B < A ∧ A < C)) then
          if A = C then
            if B = 0 then (1 / 2 : ℚ) else if B = A then 1 / 3 else 1
          else 1
        else 0

theorem main :
    (∀ (p : ℕ) [Fact p.Prime], p = 2 ∨ p = 3 → ∀ (a : ℤ), a ^ 2 ≤ 4 * (p : ℤ) →
      ((p : ℚ) - 1) * ellipticMass p ((p : ℤ) + 1 - a) =
        ((p : ℚ) - 1) / 2 * hurwitz (a ^ 2 - 4 * (p : ℤ)) ∧
      Nat.card (curveClasses p ((p : ℤ) + 1 - a)) = (if p = 3 ∧ a = 0 then 2 else 1)) ∧
    (Nat.card (curveClasses 2 3) : ℚ) ≠ ((2 : ℚ) - 1) / 2 * hurwitz (-8) := by sorry

end OMA.S_mo_447863
