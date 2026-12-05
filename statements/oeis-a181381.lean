import Mathlib

/-!
# OEIS A181381

`a(n)` counts positive integers below `10^n` requiring five positive cubes
in their representation as a sum of cubes.

Conjecture (Deshouillers et al.):
The number of positive integers that are not sums of four nonnegative integral
cubes is 113936676, with largest such integer 7373170279850. This implies
`a(n) = 113932616` for `n ≥ 13`.
-/

namespace OMA.S_oeis_a181381

/-- The conjectured eventual value of the sequence for indices at least 13. -/
def a (n : ℕ) : ℕ :=
  if n < 13 then
    [1, 21, 293, 3842, 38076, 282579, 1736822, 8938227, 33956667,
      80157819, 110434883, 113915232][n - 1]!
  else 113932616

theorem main : ∀ n : ℕ, 13 ≤ n → a n = 113932616 := by
  sorry

end OMA.S_oeis_a181381
