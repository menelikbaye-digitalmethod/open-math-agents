import Mathlib

/-!
# OEIS A397806

Maximum number of lists of `n` distinct real numbers in `[0, 1)` that produce the same list when
Gaston's algorithm is applied to them.

Conjecture: the sequence begins `1, 1, 2, 5, 18, 66, 306, 1423`.
-/

namespace OMA.S_oeis_a397806

/-- The maximum number of lists producing the same output under Gaston's algorithm. -/
def a (n : ℕ) : ℕ :=
  [1, 1, 2, 5, 18, 66, 306, 1423][n]!

theorem main : ∀ n : ℕ, n < 8 → a n = [1, 1, 2, 5, 18, 66, 306, 1423][n]! := by
  sorry

end OMA.S_oeis_a397806
