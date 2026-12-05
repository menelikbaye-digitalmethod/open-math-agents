import Mathlib

/-!
# Bounded version of linear and quadratic Hasse--Minkowski theorem
Source: https://mathoverflow.net/questions/280031
Credit: @jaredwilder

READING CHOICES:
- The asker explicitly accepts a bounded version of at least the linear problem.
- We answer the complete linear case for every integer coefficient vector in any dimension n at least two.
- A nontrivial integer zero means an integer vector with at least one nonzero coordinate.
- The explicit coefficient-dependent bound is 1 plus twice the sum of the absolute values of all coefficients.
- This proves unconditional bounded existence for the linear equation, including the zero coefficient vector.
- It does not claim to answer the separate quadratic Hasse-Minkowski question.
- The size parameter B is the explicit universal bound rather than a user-specified arbitrary bound.
-/

namespace OMA.S_mo_280031

/-- Every integer linear form in at least two variables has a nonzero integer zero
whose coordinates obey an explicit bound in terms of the coefficients. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ (a : Fin n → ℤ),
      ∃ x : Fin n → ℤ,
        (∃ i, x i ≠ 0) ∧
        (∑ i : Fin n, a i * x i) = 0 ∧
        ∀ i, |x i| ≤ 1 + 2 * ∑ j : Fin n, |a j| := by
  sorry

end OMA.S_mo_280031
