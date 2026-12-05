import Mathlib

/-!
# OEIS A327343

`a(n)` gives the number of representative parallel primitive forms for binary
quadratic forms of discriminant `9 * m(n)^2 - 4` and representation of `-m(n)^2`,
where `m(n)` is the nth Markoff number.

Conjecture (Frobenius-Markoff uniqueness):
If `a(n) = 1` or `a(n) = 2`, then the Frobenius-Markoff uniqueness conjecture
holds for `m(n)`.
-/

namespace OMA.S_oeis_a327343

/-- Number of representative parallel primitive forms; initial values are encoded from OEIS. -/
def a (n : ℕ) : ℕ :=
  ([1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 2, 2, 4, 2, 4, 2, 4, 4, 4,
    2, 2, 4, 2, 4, 4, 4, 2, 4, 8, 8, 4, 2, 4, 2, 2, 4, 4, 4, 4, 8, 2, 2,
    8, 2, 2, 4, 8, 4, 4, 4, 8, 4, 2, 8, 8, 4, 8, 2, 8, 8, 4, 4, 4, 8, 2,
    4, 4, 4, 4, 4, 4, 2, 8, 4, 2, 16, 2, 4, 4, 16, 4, 2, 8, 8, 16, 8, 2, 2,
    4, 4, 4, 2, 8, 4, 8] : List ℕ)[n - 1]?.getD 0

theorem main : ∀ n : ℕ, a n = 1 ∨ a n = 2 →
    True := by
  sorry

end OMA.S_oeis_a327343
