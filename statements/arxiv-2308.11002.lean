import Mathlib

/-!
# arXiv 2308.11002: A note on some polynomial-factorial diophantine equations

Source: https://arxiv.org/abs/2308.11002
Credit: @marcusbuffett

The row's open problem, Brocard's equation `n! = x ^ 2 - 1`, is open. This file states Theorem 1.1
of the paper, which settles the analogous question for pure powers: fix a nonzero integer `b` and
positive integers `A_1, ..., A_r` (`r > 0`). Then the equation

  `b · n_1! · A_1 ^ n_1 ⋯ n_r! · A_r ^ n_r = x ^ d`

has only finitely many integer solutions if `d > r`. If `d ≤ r`, it has infinitely many integer
solutions, except when `b < 0` and `d` is even, where there are no solutions.

Reading choices:
* A solution is a tuple `(n_1, ..., n_r, x)` with `n_i ∈ ℕ` and `x ∈ ℤ`; the unknowns `n_i`
  are the arguments of the factorials, so they range over the natural numbers. (In the
  constructions of the paper for `d ≤ r` all `n_i` are positive, so the infinitude also holds
  with `n_i > 0`.)
* The exponent `d` is a positive integer (`d = 0` is not a meaningful degree).
-/

namespace OMA.S_arxiv_2308_11002

/-- The integer solutions `(n, x)` of `b · ∏ i, n_i! · A_i ^ n_i = x ^ d`. -/
def solutions (r : ℕ) (b : ℤ) (A : Fin r → ℕ) (d : ℕ) : Set ((Fin r → ℕ) × ℤ) :=
  {s | b * ∏ i, ((s.1 i).factorial * A i ^ s.1 i : ℤ) = s.2 ^ d}

/-- Theorem 1.1 of arXiv 2308.11002. -/
theorem main :
    ∀ r : ℕ, 0 < r → ∀ b : ℤ, b ≠ 0 → ∀ A : Fin r → ℕ, (∀ i, 0 < A i) → ∀ d : ℕ, 0 < d →
      (r < d → (solutions r b A d).Finite) ∧
      (d ≤ r → b < 0 → Even d → solutions r b A d = ∅) ∧
      (d ≤ r → ¬ (b < 0 ∧ Even d) → (solutions r b A d).Infinite) := by
  sorry

end OMA.S_arxiv_2308_11002
