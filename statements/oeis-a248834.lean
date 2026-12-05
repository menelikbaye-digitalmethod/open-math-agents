import Mathlib

/-!
# OEIS A248834

Numerator of the curvature of touching circles inscribed in the smaller segment of a circle
of radius 1/6 cut by a chord of length sqrt(8/75).
Offset: 0. Terms: 15, 25, 245, 3025, 39605, 525625, ...

Conjecture (Colin Barker, Oct 15 2014):
`a(n) = 17*a(n-1) - 51*a(n-2) + 27*a(n-3)` for n > 3.
-/

namespace OMA.S_oeis_a248834

/-- Terms defined by their first four values and the recurrence for `n >= 4`. -/
def a : ℕ → ℤ
  | 0 => 15
  | 1 => 25
  | 2 => 245
  | 3 => 3025
  | (n + 4) => 17 * a (n + 3) - 51 * a (n + 2) + 27 * a (n + 1)

theorem main : ∀ n : ℕ, a (n + 4) = 17 * a (n + 3) - 51 * a (n + 2) + 27 * a (n + 1) := by
  sorry

end OMA.S_oeis_a248834
