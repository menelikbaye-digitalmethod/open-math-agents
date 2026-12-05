import Mathlib

/-!
# A400812: Number of star triples in the level-n supertile of the Spectre tiling.

Source: https://oeis.org/A400812

Formalizes the OEIS conjecture: a(n) = 13*a(n-1) - 44*a(n-2) + 28*a(n-3) + 5*a(n-4) - a(n-5) for n >= 5.

Conventions: offset 0. The definition is the initial terms 0, 0, 0, 28, 372 with the
recurrence above. It is not the geometric star-triple count, which the entry does not
define computably.
-/

namespace OMA.S_oeis_a400812

/-- `a(0..4) = 0, 0, 0, 28, 372`, and `a(n+5)` follows the recurrence. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 28
  | 4 => 372
  | n + 5 => 13 * a (n + 4) - 44 * a (n + 3) + 28 * a (n + 2) + 5 * a (n + 1) - a n

/-- `a(n) = 13*a(n-1) - 44*a(n-2) + 28*a(n-3) + 5*a(n-4) - a(n-5)` for `n >= 5`. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    a n = 13 * a (n - 1) - 44 * a (n - 2) + 28 * a (n - 3) + 5 * a (n - 4) - a (n - 5) := by
  sorry

end OMA.S_oeis_a400812
