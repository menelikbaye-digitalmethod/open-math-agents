import Mathlib

/-!
# A251418: Floor((n^2+7n-23)/14).

Source: https://oeis.org/A251418
Credit: OEIS entry A251418

Formalizes the closed form for all offset-0 terms. The OEIS conjecture (a(n) is the dominance number of the triangle grid graph for n >= 14, see A251419) is not formalized here.

Conventions: offset 0; values are integers; division is `Int.fdiv`, which equals floor for positive divisors.
-/

namespace OMA.S_oeis_a251418

/-- `a(n) = floor((n^2 + 7n - 23) / 14)` via `Int.fdiv`. -/
def a (n : ℕ) : ℤ := Int.fdiv ((n : ℤ) ^ 2 + 7 * (n : ℤ) - 23) 14

/-- `a(n) = floor((n^2 + 7n - 23)/14)` for every `n`. -/
theorem main : ∀ n : ℕ, a n = Int.fdiv ((n : ℤ) ^ 2 + 7 * (n : ℤ) - 23) 14 := by
  sorry

end OMA.S_oeis_a251418
