import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Conic and affine hull conditions for zero-diagonal matrices

Source: https://mathoverflow.net/questions/309980

The question asserts that the all-ones vector lies in the column cone of a nonnegative,
invertible, zero-diagonal matrix if and only if the affine hull of the columns of its
negative misses the nonnegative orthant. The existential quantifiers below use the
coefficient descriptions of the column cone and the affine hull.
-/

namespace OMA.S_mo_309980

open Matrix
open scoped BigOperators

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, 0 ≤ A i j) → (∀ i, A i i = 0) → A.det ≠ 0 →
    ((∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ A *ᵥ x = fun _ => 1) ↔
      ¬ ∃ y : Fin n → ℝ, (∑ i, y i) = 1 ∧ (∀ i, 0 ≤ ((-A) *ᵥ y) i)) := by
  sorry

end OMA.S_mo_309980
