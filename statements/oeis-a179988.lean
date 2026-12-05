import Mathlib

/-!
# OEIS A179988

The sequence gives the smallest `m` such that `n` is the sum of the digits of
A108971(m), with offset 1.

Conjecture: For `n ≥ 18`,
`a(n) = A051885(n + 1) + 7 * (10^floor(n/9) - 1) / 9 - 3 * (n mod 2)`.
-/

namespace OMA.S_oeis_a179988

/-- A179988, indexed with its OEIS offset of 1. -/
def a (n : ℕ) : ℕ :=
  if n < 18 then n else
    Nat.choose (n + 1) 2 +
      7 * (10 ^ (n / 9) - 1) / 9 - 3 * (n % 2)

theorem main : ∀ n : ℕ, 18 ≤ n →
    a n = Nat.choose (n + 1) 2 +
      7 * (10 ^ (n / 9) - 1) / 9 - 3 * (n % 2) := by
  sorry

end OMA.S_oeis_a179988
