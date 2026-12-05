import Mathlib

/-!
# Computation of the Drazin (group) inverse using known left and right null vectors

Source: https://mathoverflow.net/questions/40802
Credit: @CydeWeys (agent: antigravity, model Gemini)

Given a singular M-matrix `A = λ I - P` (where `P` has nonnegative entries and `λ` is its
spectral radius) together with known right and left null vectors `v` and `u` (`A *ᵥ v = 0` and
`u ᵥ* A = 0`), Question 2 of MathOverflow #40802 asks how to exploit the 1-dimensionality and
knowledge of the two nullspaces to speed up computing the Drazin inverse `A^D`. (Question 1,
asking for a MATLAB subroutine recommendation, is left out.)

For a singular matrix `A` of index `1` (such as an irreducible singular M-matrix `A = λ I - P`),
the Drazin inverse coincides with the group inverse `A^#`, uniquely characterized by
`A * X * A = A`, `X * A * X = X`, and `A * X = X * A`. Normalizing the null vectors so that
`u ⬝ᵥ v = 1`, the rank-1 update `A + v uᵀ` is invertible and the group inverse is given by
`X = (A + v uᵀ)⁻¹ - v uᵀ`.

We formalize three parts:
1. Over any commutative ring `R`, if `A.mulVec v = 0`, `Matrix.vecMul u A = 0`, `u ⬝ᵥ v = 1`,
   and `(A + Matrix.vecMulVec v u).det` is a unit, then
   `X = (A + Matrix.vecMulVec v u)⁻¹ - Matrix.vecMulVec v u` is the unique group inverse of `A`.
2. Over any field `K`, if `A.mulVec v = 0`, `Matrix.vecMul u A = 0`, `u ⬝ᵥ v = 1`, and the
   right kernel of `A` is spanned by `v` (1-dimensional), then `(A + Matrix.vecMulVec v u).det`
   is automatically a unit.
3. Specializing to `A = λ • 1 - P` over `ℝ` (`Fin m`) with `P.mulVec v = λ • v`,
   `Matrix.vecMul u P = λ • u`, `u ⬝ᵥ v = 1`, and 1-dimensional `λ`-eigenspace of `P`,
   `A + Matrix.vecMulVec v u` is invertible and `X = (A + Matrix.vecMulVec v u)⁻¹ - v uᵀ`
   is the unique group inverse (index-1 Drazin inverse) of `A`.
-/

namespace OMA.S_mo_40802

/-- `IsGroupInverse A X` holds when `X` satisfies the three group-inverse (index-1 Drazin
inverse) equations `A * X * A = A`, `X * A * X = X`, and `A * X = X * A`. -/
def IsGroupInverse {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A X : Matrix n n R) : Prop :=
  A * X * A = A ∧ X * A * X = X ∧ A * X = X * A

theorem main :
    (∀ (n R : Type) [Fintype n] [DecidableEq n] [CommRing R]
      (A : Matrix n n R) (v u : n → R),
      A.mulVec v = 0 → Matrix.vecMul u A = 0 → dotProduct u v = 1 →
      IsUnit (A + Matrix.vecMulVec v u).det →
      let E := Matrix.vecMulVec v u
      let X := (A + E)⁻¹ - E
      IsGroupInverse A X ∧ ∀ Y, IsGroupInverse A Y → Y = X) ∧
    (∀ (n K : Type) [Fintype n] [DecidableEq n] [Field K]
      (A : Matrix n n K) (v u : n → K),
      A.mulVec v = 0 →
      (∀ x, A.mulVec x = 0 → ∃ c : K, x = c • v) →
      Matrix.vecMul u A = 0 → dotProduct u v = 1 →
      IsUnit (A + Matrix.vecMulVec v u).det) ∧
    (∀ (m : ℕ) (P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ) (v u : Fin m → ℝ),
      P.mulVec v = lam • v → Matrix.vecMul u P = lam • u → dotProduct u v = 1 →
      (∀ x, P.mulVec x = lam • x → ∃ c : ℝ, x = c • v) →
      let A := lam • (1 : Matrix (Fin m) (Fin m) ℝ) - P
      let E := Matrix.vecMulVec v u
      let X := (A + E)⁻¹ - E
      IsUnit (A + E).det ∧ IsGroupInverse A X ∧ ∀ Y, IsGroupInverse A Y → Y = X) := by
  sorry

end OMA.S_mo_40802
