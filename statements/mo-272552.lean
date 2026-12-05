import Mathlib

/-!
# An obstruction to a convex formulation in the original stochastic matrix

Vikram, “Constraint involving a stochastic matrix and its inverse”, MathOverflow
272552, https://mathoverflow.net/questions/272552 (2017, CC BY-SA).
The author's comment corrects row stochasticity to column stochasticity. The
question allows a symmetric positive definite constraint on the unknown L.
We ask whether the *entire feasible set* can be the affine image of a convex
set, as would hold for an exact lifted LMI in the original matrix variables.
The answer below is negative both with and without that optional constraint,
for the same data. M is both entrywise positive and positive definite, so no
choice between the two meanings of “positive” is needed. Invertibility makes
L y = M L x with y nonnegative equivalent to L⁻¹ M L x being nonnegative.
As noted in the source comments, the identity matrix is a feasible point for
entrywise positive M. Nonconvexity does not rule out simply finding such a
point, or a nonlinear reparametrization. Formalization by AndrewG179.
-/
namespace OMA.S_mo_272552

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def feasible {n : ℕ} (M : Mat n) (x : Fin n → ℝ) (spd : Bool) : Set (Mat n) :=
  {L | (∀ i j, 0 ≤ L i j) ∧ (∀ j, ∑ i, L i j = 1) ∧ IsUnit L.det ∧
    (spd = true → L.PosDef) ∧ ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧
      L.mulVec y = M.mulVec (L.mulVec x)}

theorem main : ∃ (n : ℕ) (M : Mat n) (x : Fin n → ℝ),
    (∀ i j, 0 < M i j) ∧ M.PosDef ∧ (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∀ (spd : Bool) (E : Type) [AddCommGroup E] [Module ℝ E]
      (C : Set E) (f : E →ᵃ[ℝ] Mat n),
      Convex ℝ C → f '' C ≠ feasible M x spd := by sorry

end OMA.S_mo_272552
